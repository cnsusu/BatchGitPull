#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AiSafeCopy —— 给 AI 分析 / 重构用的「脱敏代码副本」生成与写回工具。

用法：
  双击运行（GUI）                 ai_safe_copy.pyw
  生成安全副本                    python ai_safe_copy.pyw --export 源项目 [副本目录] [--strict a,b] [--exclude c,d] [--discard]
  查看 AI 在副本里的改动          python ai_safe_copy.pyw --changes 副本目录
  还原密钥并写回源项目            python ai_safe_copy.pyw --apply 副本目录 [--only 路径1,路径2]
  自测（只用临时目录）            python ai_safe_copy.pyw --selftest

原理：
  1. 源项目只读。.git / .svn / Runtime / .idea / 证书 / 日志 / 二进制等一律不进副本，历史提交因此完全不可见；
  2. Conf 等配置目录「严格脱敏」：保留键名和结构，字符串值、含字母数字的注释、长数字全部换成占位符；
     其他代码按规则识别密码、密钥、令牌、连接串、IP 等，并把配置里出现过的密码在全项目范围内一并替换；
  3. 占位符 = 本机密钥对原值做 HMAC，同一个值占位符相同，无法反推；原值不落盘。行号与原文件一致；
  4. 副本先在临时目录生成并复查，发现残留就整体作废，通过后才改名为正式目录，并建一个全新的单提交 git 基线；
  5. 写回时在本机重新扫描源项目得到「占位符 -> 原值」，还原后写入；占位符跨文件出现、原文件已变化等情况一律拒绝。

只依赖 Python 3.10+ 标准库；git 仅用于给副本建基线，没有也能用。
"""

import base64
import datetime
import difflib
import fnmatch
import hashlib
import hmac
import json
import math
import os
import queue
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import urllib.parse

APP_TITLE = "AI 安全副本"
GUIDE_NAME = "AI_SAFE_COPY.md"
MAX_TEXT = 2 * 1024 * 1024
CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

# 整个目录 / 文件不进副本（不区分大小写，匹配任意一级名称或相对路径）
EXCLUDE = (
    ".git", ".svn", ".hg", ".bzr", ".idea", ".vscode", ".vs", ".ssh", ".aws", ".kube", ".docker", ".gnupg",
    "node_modules", "runtime", "__pycache__", ".venv", "venv", ".gradle", ".terraform",
    ".git-credentials", ".netrc", "_netrc", ".npmrc", ".pypirc", ".htpasswd", ".mcp.json", "settings.local.json",
    "auth.json", "id_rsa*", "id_dsa*", "id_ecdsa*", "id_ed25519*", "*.pem", "*.key", "*.pfx", "*.p12", "*.jks",
    "*.keystore", "*.crt", "*.cer", "*.der", "*.ppk", "*.kdbx", "*.ovpn", "*.mobileprovision", "*.tfstate*",
    "*.log", "*.sql", "*.dump", "*.bak", "*.old", "*.orig", "*.swp", "*~", "*.sqlite*", "*.db", "*.mdb",
    "*.csv", "*.har", "*.ipynb", "*.map", "*.min.js", "*.min.css",
)
# 严格脱敏的目录 / 文件
STRICT = ("conf", "config", "configs", ".env*", "*.env", "config*.php", "*config.php", "database.php",
          "db*.php", "settings.py", "application*.yml", "application*.yaml", "application*.properties")

CODE_EXT = {"php", "inc", "phtml", "js", "mjs", "cjs", "ts", "json", "go", "java", "py", "cs", "kt", "dart", "rb", "lua"}
HASH_COMMENT = {"php", "inc", "phtml", "py", "rb"}
KV_EXT = {"ini", "env", "conf", "cfg", "properties", "yaml", "yml", "toml", "cnf"}
SHELL_EXT = {"sh", "bash", "bat", "cmd", "ps1"}
DOC_EXT = {"md", "txt", "rst", ""}

TOKEN_RE = re.compile(r"__REDACTED_[A-Z]+_[0-9a-f]{12}__")
TOKEN_RE_B = re.compile(TOKEN_RE.pattern.encode())


class ToolError(Exception):
    """给用户看的错误；内容不得包含敏感原值。"""


class Cancelled(ToolError):
    pass


# ---------------------------------------------------------------- 本机状态

def home_dir():
    base = os.environ.get("AI_SAFE_COPY_HOME")
    if not base:
        base = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~/.config"), "AiSafeCopy")
    os.makedirs(base, exist_ok=True)
    return base


def local_key():
    path = os.path.join(home_dir(), "hmac.key")
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_BINARY", 0), 0o600)
    except FileExistsError:
        with open(path, "rb") as f:
            key = f.read()
        if len(key) != 32:
            raise ToolError("本机密钥文件已损坏：%s" % path)
        return key
    with os.fdopen(fd, "wb") as f:
        key = secrets.token_bytes(32)
        f.write(key)
    return key


def digest(key, data):
    return hmac.new(key, data, hashlib.sha256).hexdigest()


def norm(p):
    return os.path.normcase(os.path.realpath(os.path.abspath(os.path.expanduser(p))))


def is_within(child, parent):
    c, p = norm(child), norm(parent)
    return c == p or c.startswith(p.rstrip(os.sep) + os.sep)


def state_path(dst):
    d = os.path.join(home_dir(), "projects")
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, hashlib.sha256(norm(dst).encode("utf-8", "surrogatepass")).hexdigest()[:24] + ".json")


def write_json(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False)
    os.replace(tmp, path)


def load_state(dst):
    try:
        with open(state_path(dst), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def list_states():
    d = os.path.join(home_dir(), "projects")
    out = []
    for n in os.listdir(d) if os.path.isdir(d) else ():
        if n.endswith(".json"):
            try:
                with open(os.path.join(d, n), encoding="utf-8") as f:
                    out.append(json.load(f))
            except (OSError, ValueError):
                pass
    return sorted(out, key=lambda s: s.get("time", 0), reverse=True)


def default_dst(src):
    name = os.path.basename(os.path.abspath(src).rstrip("\\/")) or "project"
    return os.path.join(os.path.expanduser("~"), "AiSafe", name)


def split_names(text):
    return [x.strip().replace("\\", "/").strip("/") for x in re.split(r"[,，;；\n]", text or "") if x.strip()]


# ---------------------------------------------------------------- 文件遍历

def match_any(rel, patterns):
    """rel 用 / 分隔；带 / 的规则匹配路径前缀，否则匹配任意一级名称。"""
    low = rel.lower()
    parts = low.split("/")
    for p in patterns:
        p = p.lower()
        if "/" in p:
            if low == p or low.startswith(p + "/") or fnmatch.fnmatchcase(low, p):
                return True
        elif any(fnmatch.fnmatchcase(x, p) for x in parts):
            return True
    return False


def is_link(st):
    return stat.S_ISLNK(st.st_mode) or getattr(st, "st_reparse_tag", 0) in (0xA0000003, 0xA000000C)


def walk(root, exclude, skipped=None):
    """产出 (相对路径, 绝对路径)；链接不跟随。"""
    def note(rel, why):
        if skipped is not None:
            skipped.append((rel, why))
    stack = [""]
    while stack:
        base = stack.pop()
        try:
            entries = sorted(os.scandir(os.path.join(root, base) if base else root), key=lambda e: e.name)
        except OSError:
            note(base or ".", "无法读取")
            continue
        for e in entries:
            rel = base + "/" + e.name if base else e.name
            if match_any(rel, exclude):
                note(rel, "排除")
                continue
            try:
                st = e.stat(follow_symlinks=False)
            except OSError:
                note(rel, "无法读取")
                continue
            if is_link(st):
                note(rel, "链接")
            elif stat.S_ISDIR(st.st_mode):
                stack.append(rel)
            elif stat.S_ISREG(st.st_mode):
                yield rel, e.path
            else:
                note(rel, "特殊文件")


def read_bytes(path):
    with open(path, "rb") as f:
        return f.read()


def decode(raw):
    """返回 (文本, 编码)，保证能逐字节还原。老项目常见 GBK。"""
    for enc in ("utf-8", "gb18030"):
        try:
            text = raw.decode(enc)
            if text.encode(enc) == raw:
                return text, enc
        except UnicodeError:
            pass
    return raw.decode("latin-1"), "latin-1"


def ext_of(rel):
    name = rel.rsplit("/", 1)[-1].lower()
    if name.startswith(".env") or name.endswith(".env"):
        return "env"
    return name.rsplit(".", 1)[1] if "." in name.lstrip(".") else ""


# ---------------------------------------------------------------- 识别规则

SENS = (r"(?:pass(?:word|wd|phrase|wort)?|pwd|secret|token|credential|private_?key|priv_?key|api_?key|app_?key|"
        r"access_?key|sign_?key|encrypt_?key|encoding_?aes_?key|aes_?key|des_?key|rsa_?key|auth_?(?:key|code|pass)|"
        r"mch_?key|pay_?key|partner_?key|master_?key|license_?key|salt)")
KEY = r"[\w.\-]{0,60}?" + SENS + r"[\w.\-]{0,40}"
WEAK_KEY = r"[\w.\-]{0,60}(?:key|auth|sign|cipher|iv|ak|sk)"
STR = r"(?P<q>['\"])(?P<v>(?:\\.|(?!(?P=q))[^\\\r\n]){1,2000})(?P=q)"
OP = r"['\"]?\s*\]?\s*(?:=>|:=|[!=]==?|=|:)\s*"
SENS_RE = re.compile(SENS, re.I)

RE_ASSIGN = re.compile(r"(?<![\w.\-@])" + KEY + OP + STR, re.I)
RE_WEAK = re.compile(r"(?<![\w.\-])" + WEAK_KEY + OP + STR, re.I)
RE_CALL = re.compile(r"\b(?:define|C|env|putenv|config|ini_set|set\w{0,20})\s*\(\s*['\"]" + KEY + r"['\"]\s*,\s*" + STR,
                     re.I)
RE_CONNECT = re.compile(r"(?:\b(?:mysqli?_p?connect|mysqli_real_connect|pg_p?connect|mssql_connect|oci_connect|ftp_login|"
                        r"ldap_bind|imap_open|ssh2_auth_password|new\s+\\?(?:PDO|mysqli))|->\s*(?:auth|connect|pconnect))"
                        r"\s*\((?P<args>[^;]{0,600})", re.I)
RE_LITERAL = re.compile(STR)
RE_XML = re.compile(r"<(?P<k>" + KEY + r")>(?P<v>[^<\r\n]{1,500})</(?P=k)>", re.I)
RE_ATTR = re.compile(r"\b(?:name|key)\s*=\s*['\"]" + KEY + r"['\"][^<>\r\n]{0,80}?\bvalue\s*=\s*" + STR, re.I)
RE_LINE_KV = re.compile(r"^[ \t]*(?:-[ \t]+)?(?:export[ \t]+|set[ \t]+|\$env:)?['\"]?" + KEY +
                        r"['\"]?[ \t]*[:=][ \t]*(?P<v>[^\s#][^\r\n]{0,1000})", re.I | re.M)
RE_CN = re.compile(r"(?:密码|口令|密钥|秘钥|授权码)[ \t]*(?:[:：=]|是|为)[ \t]*['\"]?(?P<v>[!-~]{4,80})")
RE_COMMENT_KV = re.compile(r"^[^\r\n]{0,200}?(?://|#|\*|--)[^\r\n]{0,200}?\b(?:password|passwd|pwd|secret|token)[ \t]*[:=][ \t]*"
                           r"(?P<v>[A-Za-z0-9!@#%^&*_.+\-]{4,80})", re.I | re.M)
RE_DOC_KV = re.compile(r"\b(?:password|passwd|pwd|secret|token|pass)[`*]{0,3}[ \t]*[:：=|][ \t`*]*(?P<v>[!-_a-{}~]{4,80})", re.I)

RE_URL_CRED = re.compile(r"[a-z][a-z0-9+.\-]{1,20}://(?P<v>[^\s:/@'\"<>]{0,100}:[^\s@'\"/<>]{1,200})@", re.I)
RE_DSN = re.compile(r"(?P<v>[\w.\-]{1,60}:[^\s@'\"]{1,100})@(?:tcp|unix|udp)?\(")
RE_CONNSTR = re.compile(r"(?<=[;'\"?&])(?:password|passwd|pwd)=(?P<v>[^;'\"\s&$(){}<>]{3,100})(?=[;'\"&])", re.I)
RE_LIBPQ = re.compile(r"\bhost=[^\r\n]{0,200}?\bpassword=(?P<v>[^\s'\";$(){}]{1,100})", re.I)
RE_CLI = re.compile(r"(?:\bsshpass\s+-p\s*['\"]?|\bmysql(?:dump)?\b[^\r\n|;]{0,200}?\s-p|\bredis-cli\b[^\r\n|;]{0,100}?\s-a\s+)"
                    r"(?P<v>[^\s'\"$]{3,100})")
RE_CURL = re.compile(r"\bcurl\b[^\r\n]{0,200}?\s(?:-u|--user)\s+['\"]?(?P<v>[^\s'\"$:]{1,60}:[^\s'\"$]{1,100})")
RE_BEARER = re.compile(r"\b(?:Bearer|Basic)\s+(?P<v>[A-Za-z0-9+/=._\-]{12,2000})")
RE_KNOWN = re.compile(
    r"(?P<v>\b(?:AKIA|ASIA)[0-9A-Z]{16}\b|\bLTAI[0-9A-Za-z]{12,30}\b|\bAKID[0-9A-Za-z]{13,40}\b|"
    r"\bgh[pousr]_[0-9A-Za-z]{30,}\b|\bgithub_pat_\w{30,}\b|\bglpat-[\w\-]{16,}|\bxox[abeprs]-[\w\-]{10,}|"
    r"\bsk-[\w\-]{20,}|\b[sr]k_(?:live|test)_[0-9A-Za-z]{16,}|\bAIza[\w\-]{35}|\bSG\.[\w\-]{16,}\.[\w\-]{16,}|"
    r"\beyJ[\w\-]{8,}\.[\w\-]{8,}\.[\w\-]*)")
RE_PEM = re.compile(r"-----BEGIN [A-Z ]{0,30}(?:PRIVATE KEY|CERTIFICATE)[A-Z ]{0,10}-----(?P<v>.{1,20000}?)-----END ", re.S)
RE_ENTROPY = re.compile(r"(?P<q>['\"])(?P<v>[A-Za-z0-9+/=_\-]{20,4000})(?P=q)")
RE_BARE_KEY = re.compile(r"(?P<v>\bMI[ICG][A-Za-z0-9+/]{60,}={0,2})")  # 去掉头尾的裸 RSA 密钥
RE_IP = re.compile(r"(?<![\d.])(?<![A-Za-z]/)(?P<v>(?:(?:25[0-5]|2[0-4]\d|1?\d?\d)\.){3}(?:25[0-5]|2[0-4]\d|1?\d?\d))(?![\d.])")

BENIGN = {"required", "string", "text", "varchar", "char", "null", "nullable", "true", "false", "none", "int",
          "integer", "number", "hidden", "input", "md5", "sha1", "sha256", "get", "post", "header", "utf8", "utf8mb4",
          "utf-8", "gbk", "localhost", "127.0.0.1", "mysql", "mysqli", "pdo", "redis", "file", "on", "off", "yes", "no",
          "include", "same-origin", "omit"}


ENV_REF = re.compile(r"\$\{[\w.]+\}|\$\([^)]*\)|%\w+%")  # ${X:-默认值} 不算，默认值可能就是密码
VAR_REF = re.compile(r"(?:\{?\$[A-Za-z_]\w*(?:->\w+|\[[^\]]*\])*\}?[\s,._:/%\-]*)+")


def benign(v):
    """明显不是机密的值：变量插值、字符串拼接、纯中文文案、字段名等。拼接语句必须保留，否则会遮住注入漏洞。"""
    s = v.strip()
    low = s.lower()
    if not s or low in BENIGN or TOKEN_RE.search(s):
        return True
    if ENV_REF.fullmatch(s) or VAR_REF.fullmatch(s) or re.match(r"^(?:%[sd]|:\w+|\?|\{\{.*\}\}|<[?%].*|#\{.*\})$", s):
        return True
    if re.match(r"[{\[]\s*(?:type|\$ref)\s*:", s):  # OpenAPI 之类的结构定义
        return True
    if re.search(r"['\"]\s*[.+]|[.+]\s*['\"]", s):
        return True
    if re.search(r"[\u4e00-\u9fff]", s) and not re.search(r"[!-~]{4,}", s):
        return True
    return bool(re.fullmatch(r"[a-z_\-]{1,30}", low) and SENS_RE.search(low))


def classes(v):
    return sum(bool(re.search(p, v)) for p in (r"[a-z]", r"[A-Z]", r"\d", r"[^A-Za-z0-9]"))


def entropy(v):
    n = float(len(v))
    return -sum(c / n * math.log(c / n, 2) for c in (v.count(x) for x in set(v)))


def random_like(v):
    if re.fullmatch(r"[0-9a-fA-F]{32,}", v):
        return entropy(v) >= 2.8
    runs = [r for r in re.findall(r"[A-Za-z0-9]+", v) if len(r) >= 16]
    return any(re.search(r"\d", r) and re.search(r"[A-Za-z]", r) for r in runs) and entropy(v) >= 3.6


def find_common(text, ext):
    """所有文件都适用的规则，产出 (起, 止, 类型)。"""
    def emit(regex, kind, check=None):
        for m in regex.finditer(text):
            v = m.group("v")
            if not benign(v) and (check is None or check(v)):
                yield m.start("v"), m.end("v"), kind

    yield from emit(RE_ASSIGN, "PWD")
    yield from emit(RE_WEAK, "KEY", lambda v: len(v) >= 6 and re.search(r"\d", v) and not re.search(r"\s", v))
    yield from emit(RE_CALL, "PWD")
    yield from emit(RE_XML, "PWD")
    yield from emit(RE_ATTR, "PWD")
    yield from emit(RE_CN, "PWD")
    yield from emit(RE_COMMENT_KV, "PWD", lambda v: re.search(r"\d", v))
    if ext in KV_EXT or ext in SHELL_EXT or ext == "":
        yield from emit(RE_LINE_KV, "PWD")
    if ext in DOC_EXT:
        yield from emit(RE_DOC_KV, "PWD")
    for regex in (RE_URL_CRED, RE_DSN, RE_CURL):
        yield from emit(regex, "CRED", lambda v: not benign(v.split(":", 1)[1]))
    for regex in (RE_CONNSTR, RE_LIBPQ, RE_CLI):
        yield from emit(regex, "PWD")
    yield from emit(RE_BEARER, "TOKEN", lambda v: re.search(r"\d", v))
    for regex in (RE_KNOWN, RE_PEM, RE_BARE_KEY):
        yield from emit(regex, "TOKEN")
    if ext not in ("lock", "sum"):  # 依赖锁文件里全是公开哈希
        yield from emit(RE_ENTROPY, "TOKEN", random_like)
    yield from emit(RE_IP, "HOST", lambda v: not re.match(r"(?:127|0|255)\.", v))
    for m in RE_CONNECT.finditer(text):
        base = m.start("args")
        for s in RE_LITERAL.finditer(m.group("args")):
            wrapped = re.search(r"[\w$]\s*[(\[]\s*$", m.group("args")[:s.start()])  # connect(C('键名')) 里的是键名
            if not wrapped and not benign(s.group("v")):
                yield base + s.start("v"), base + s.end("v"), "PWD"


# ---------------------------------------------------------------- 严格脱敏（配置目录）

KEEP_KEYS = re.compile(
    r"^(?:DEFAULT_\w+|URL_(?:MODEL|ROUTE\w*|CASE\w*|HTML\w*|PATHINFO\w*|PARAMS\w*|DENY\w*)|TMPL_\w+|LOG_(?:RECORD|LEVEL|TYPE)|"
    r"MODULE_\w+|ACTION_\w+|SHOW_\w+|DB_(?:TYPE|CHARSET|PREFIX)|COOKIE_(?:HTTPONLY|SECURE|PATH|EXPIRE)|VAR_\w+|LANG_\w+|"
    r"SESSION_(?:TYPE|AUTO_START)|LOAD_EXT_\w+|APP_(?:DEBUG|STATUS|GROUP\w*)|driver|charset|collation|debug)$", re.I)


def tokenize(text, ext):
    """切成 (类型, 内容起, 内容止)；类型 str / com / code。只服务于严格脱敏，宁可多切不可漏切。"""
    php = ext in ("php", "inc", "phtml")
    i, n = 0, len(text)
    code = 0
    out = []

    def flush(end):
        if end > code:
            out.append(("code", code, end))

    def html(pos):
        m = re.compile(r"<\?(?:php|=)?", re.I).search(text, pos)
        end = m.start() if m else n
        if end > pos:
            out.append(("com", pos, end))  # PHP 标签外的内容按注释处理
        return m.end() if m else n

    if php:
        i = code = html(0)
    while i < n:
        ch = text[i]
        two = text[i:i + 2]
        if ch in "'\"`":
            j = i + 1
            while j < n and text[j] != ch:
                j += 2 if text[j] == "\\" else 1
            j = min(j, n)
            flush(i + 1)
            out.append(("str", i + 1, j))
            code, i = j, j + 1
        elif two == "/*":
            j = text.find("*/", i + 2)
            j = n if j < 0 else j
            flush(i + 2)
            out.append(("com", i + 2, j))
            code, i = j, j + 2
        elif two == "//" or (ch == "#" and ext in HASH_COMMENT and two != "#["):
            s = i + (2 if two == "//" else 1)
            m = re.compile(r"\r|\n|\?>" if php else r"\r|\n").search(text, s)
            j = m.start() if m else n
            flush(s)
            out.append(("com", s, j))
            code = i = j
        elif php and text.startswith("<<<", i):
            m = re.compile(r"<<<[ \t]*(['\"]?)(\w+)\1\r?\n").match(text, i)
            if not m:
                i += 3
                continue
            e = re.compile(r"^[ \t]*" + m.group(2) + r"\b", re.M).search(text, m.end())
            j = e.start() if e else n
            flush(m.end())
            out.append(("str", m.end(), j))
            code = j
            i = e.end() if e else n
        elif php and two == "?>":
            flush(i + 2)
            i = code = html(i + 2)
        else:
            i += 1
    flush(n)
    return out


def comment_spans(text, a, b):
    if re.search(r"[A-Za-z0-9]{3,}", text[a:b]):
        yield a, b, "COMMENT"


def strict_code(text, ext):
    toks = tokenize(text, ext)
    key_end, key_name = -1, ""
    colon_key = ext not in ("php", "inc", "phtml")
    for idx, (kind, a, b) in enumerate(toks):
        val = text[a:b]
        if kind == "com":
            yield from comment_spans(text, a, b)
        elif kind == "code":
            for m in re.finditer(r"(?<![\w.])\d{6,}(?![\w.])", val):
                yield a + m.start(), a + m.end(), "NUM"
            m = re.match(r"['\"]\s*\]?\s*(?:=>|=|:|,)\s*(-?\d[\d.]*)", val)
            if m and a == key_end and SENS_RE.search(key_name):
                yield a + m.start(1), a + m.end(1), "PWD"
        else:
            before = text[max(0, a - 80):a - 1].rstrip()
            after = text[b + 1:b + 40].lstrip()
            after_com = idx >= 2 and toks[idx - 2][0] == "com" and not toks[idx - 1][2] - toks[idx - 1][1] > 40
            is_key = after.startswith("=>") or (
                colon_key and after.startswith(":") and (before[-1:] in "{,(" or after_com))
            is_key = is_key or (after.startswith("]") and re.search(r"[\w\]$]\[$", before))
            is_key = is_key or re.search(r"\b(?:define|C|env|config)\($", before)
            if is_key and len(val) <= 80 and re.fullmatch(r"[\w.\-/ \u4e00-\u9fff]*", val):
                key_end, key_name = b, val
                continue
            between = text[key_end + 1:a - 1] if key_end >= 0 else ""
            direct = key_end >= 0 and re.fullmatch(r"\s*\]?\s*(?:=>|=|:|,)\s*", between)
            name = key_name if direct else ""
            if not direct:
                m = re.search(r"([\w]+)\s*(?:=|:)$", before)
                name = m.group(1) if m else ""
            if not val.strip() or TOKEN_RE.search(val) or ENV_REF.fullmatch(val.strip()):
                continue
            if SENS_RE.search(name):
                yield a, b, "PWD"
            elif re.search(r"(?:auth|key)$", name, re.I):
                yield a, b, "KEY"
            elif KEEP_KEYS.match(name) or val.strip().lower() in BENIGN or len(val.strip()) == 1:
                continue
            else:
                yield a, b, "STR"


def strict_kv(text):
    for m in re.finditer(r"[^\r\n]+", text):
        line, base = m.group(), m.start()
        s = line.strip()
        lead = base + len(line) - len(line.lstrip())
        end = lead + len(s)
        if not s or TOKEN_RE.search(s) or re.fullmatch(r"\[\[?[\w.\- ]+\]?\]|---|\.\.\.|[{}\[\]],?", s):
            continue
        if s[0] in "#;" or s.startswith("//"):
            yield from comment_spans(text, lead + 1, end)
            continue
        kv = re.match(r"(?:-\s+)?(?:export\s+)?(['\"]?)([\w.\-/]{1,120})\1\s*[=:](?:\s+|(?=\S)|$)(.*)$", s)
        if not kv:
            yield lead, end, "STR"
            continue
        val, name = kv.group(3).strip(), kv.group(2)
        if not val or ENV_REF.fullmatch(val.strip("'\"")) or val in ("|", ">", "|-", ">-", "{", "["):
            continue
        a = lead + kv.start(3)
        if SENS_RE.search(name):
            yield a, end, "PWD"
        elif re.search(r"(?:auth|key)$", name, re.I):
            yield a, end, "KEY"
        elif not (val.strip("'\"").lower() in BENIGN or KEEP_KEYS.match(name) or re.fullmatch(r"-?\d{1,5}", val)):
            yield a, end, "STR"


def can_strict(ext):
    return ext in CODE_EXT or ext in KV_EXT


# ---------------------------------------------------------------- 脱敏

def find_spans(text, ext, strict):
    spans = list(find_common(text, ext))
    if strict:
        spans += list(strict_code(text, ext) if ext in CODE_EXT else strict_kv(text))
    return [s for s in spans if not TOKEN_RE.search(text[s[0]:s[1]])]


def split_lines(text, a, b):
    """多行片段按行拆开，保证副本行号与原文件一致。"""
    part = text[a:b]
    strip = " \t*" if "\n" in part else " \t"  # 只有多行注释才有行首的 *
    for m in re.finditer(r"[^\r\n]+", part):
        s = m.group()
        left = len(s) - len(s.lstrip(strip))
        if left == len(s):
            left = len(s) - len(s.lstrip())
        right = len(s.rstrip())
        if right > left:
            yield a + m.start() + left, a + m.start() + right


def merge(spans):
    out = []
    for a, b, k in sorted(spans, key=lambda s: (s[0], -s[1])):
        if out and a < out[-1][1]:
            if b > out[-1][1]:
                out[-1] = (out[-1][0], b, out[-1][2])
        else:
            out.append((a, b, k))
    return out


class Known(object):
    """已确认的密码类原值，用来在规则识别不到的位置继续替换。"""

    def __init__(self):
        self.anywhere = {}     # 足够独特：任意位置替换（前后不能紧挨字母数字）
        self.literal = set()   # 配置目录里的弱口令 / 普通单词：只替换整个字符串字面量

    def add(self, v, kind, strict):
        if kind not in ("PWD", "TOKEN", "KEY", "CRED"):
            return
        v = v.strip().strip("'\"")
        if kind == "CRED":
            v = v.split(":", 1)[1]
        if len(v) < 6 or benign(v):
            return
        unique = classes(v) >= 2 and not re.search(r"\s", v) and not re.fullmatch(r"[A-Za-z_.\-:\\]+|\d+[.\-:\d]*", v) \
            and not re.match(r"/|\w+://|[({\[<]", v)
        if unique:
            self._any(v)
            if len(v) >= 8:
                self._any(urllib.parse.quote(v, safe=""))
                self._any(base64.b64encode(v.encode("utf-8", "replace")).decode())
        elif strict and kind == "PWD" and (len(v) >= 10 or v.isdigit()):
            self._any(v)  # 纯字母授权码、纯数字密码：来自配置目录的密码项，来源可靠
        elif strict:
            self.literal.add(v)

    def _any(self, v):
        if v not in self.anywhere:
            self.anywhere[v] = re.compile(r"(?<![A-Za-z0-9])" + re.escape(v) + r"(?![A-Za-z0-9])")

    def find(self, text):
        for v, regex in self.anywhere.items():
            if v in text:
                for m in regex.finditer(text):
                    yield m.start(), m.end(), "PWD"
        if self.literal:
            for m in RE_LITERAL.finditer(text):
                if m.group("v") in self.literal:
                    yield m.start("v"), m.end("v"), "PWD"


class Sanitizer(object):
    def __init__(self, key):
        self.key = key
        self.known = Known()

    def token(self, value, kind):
        return "__REDACTED_%s_%s__" % (kind, digest(self.key, value.encode("utf-8", "surrogatepass"))[:12])

    def collect(self, text, ext, strict):
        """登记原值；返回规则是否有命中。"""
        spans = find_spans(text, ext, strict)
        for a, b, k in spans:
            for x, y in split_lines(text, a, b):
                self.known.add(text[x:y], k, strict)
        return bool(spans)

    def clean(self, text, ext, strict, hit=True):
        """返回 (脱敏文本, {占位符: 原值}, {类型: 次数})。hit=False 表示规则已确认无命中，只需查已知原值。"""
        mapping, counts = {}, {}
        if not hit and next(self.known.find(text), None) is None:
            return text, mapping, counts
        for _ in range(6):
            spans = find_spans(text, ext, strict)
            tokens = [m.span() for m in TOKEN_RE.finditer(text)]
            spans += [s for s in self.known.find(text) if not any(s[0] < e and s[1] > t for t, e in tokens)]
            pieces = [(x, y, k) for a, b, k in merge(spans) for x, y in split_lines(text, a, b)]
            if not pieces:
                return text, mapping, counts
            out, pos = [], 0
            for a, b, k in pieces:
                v = text[a:b]
                t = self.token(v, k)
                if mapping.setdefault(t, v) != v:
                    raise ToolError("占位符冲突，请重试")
                counts[k] = counts.get(k, 0) + 1
                out += [text[pos:a], t]
                pos = b
            text = "".join(out) + text[pos:]
        raise ToolError("脱敏结果不收敛")


def check_cancel(cancel):
    if cancel is not None and cancel.is_set():
        raise Cancelled("已停止")


class Project(object):
    """对源项目的一次只读扫描；导出和写回共用，保证两边得到同样的占位符。"""

    def __init__(self, src, strict=(), exclude=(), cancel=None, progress=None):
        self.src = os.path.abspath(src)
        self.strict = STRICT + tuple(strict)
        self.exclude = EXCLUDE + tuple(exclude)
        self.cancel = cancel
        self.progress = progress or (lambda *a: None)
        self.key = local_key()
        self.san = Sanitizer(self.key)
        self.skipped = []
        self.files = []
        self._scan()

    def _load(self, path):
        raw = read_bytes(path)
        if len(raw) > MAX_TEXT:
            return None, "文件过大"
        if b"\0" in raw:
            return None, "二进制"
        return raw, ""

    def _scan(self):
        todo = list(walk(self.src, self.exclude, self.skipped))
        for i, (rel, path) in enumerate(todo):
            check_cancel(self.cancel)
            self.progress("扫描", i + 1, len(todo))
            if rel == GUIDE_NAME:
                self.skipped.append((rel, "排除"))
                continue
            ext, strict = ext_of(rel), match_any(rel, self.strict)
            try:
                raw, why = self._load(path)
            except OSError:
                raw, why = None, "无法读取"
            if raw is not None:
                text, _ = decode(raw)
                if TOKEN_RE.search(text):
                    raw, why = None, "已含占位符"
                elif strict and not can_strict(ext):
                    raw, why = None, "配置目录中无法解析的格式"
            if raw is None:
                self.skipped.append((rel, why))
                continue
            hit = self.san.collect(text, ext, strict)
            self.files.append((rel, path, ext, strict, hit, digest(self.key, raw)))

    def clean(self, rel, path, ext, strict, hit, seen):
        """返回 (原始字节, 脱敏字节, {占位符字节: 原值字节}, 统计)。"""
        raw = read_bytes(path)
        if digest(self.key, raw) != seen:
            raise ToolError("扫描期间文件被修改，请重试：%s" % rel)
        text, enc = decode(raw)
        out, mapping, counts = self.san.clean(text, ext, strict, hit)
        return raw, out.encode(enc), {t.encode(): v.encode(enc) for t, v in mapping.items()}, counts


# ---------------------------------------------------------------- 导出

GUIDE = """# 说明

这是脱敏后的代码副本，供代码分析与重构使用。

- `__REDACTED_类型_编号__` 是占位符，代表被隐藏的真实值；编号相同表示值相同。请把它当作有效配置值看待，**原样保留**，不要改写、拆分，也不要挪到其他文件。
- 配置文件只保留键名和结构。硬编码密钥属于已知问题，可以指出位置，不需要真实值。
- 行号与原文件一致。请保持文件原有编码（部分文件可能是 GBK）和换行符。
- 下列内容未包含在副本中，不代表项目缺少它们。

"""


def rmtree(path):
    def fix(func, p, _):
        os.chmod(p, stat.S_IWRITE | stat.S_IREAD)
        func(p)
    shutil.rmtree(path, onerror=fix)


def check_paths(src, dst):
    if not os.path.isdir(src):
        raise ToolError("源项目目录不存在")
    if is_within(dst, src) or is_within(src, dst):
        raise ToolError("副本目录和源项目不能互相包含")
    if os.path.lexists(dst):
        if not os.path.isdir(dst) or os.path.islink(dst):
            raise ToolError("副本路径已存在且不是普通目录")
        st = load_state(dst)
        if os.listdir(dst) and not (st and os.path.isfile(os.path.join(dst, GUIDE_NAME))):
            raise ToolError("副本目录非空，且不是本工具生成的，请换一个目录")
        if st and norm(st["src"]) != norm(src):
            raise ToolError("该副本目录属于另一个项目，请换一个目录")


def git_baseline(path):
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith("GIT_")}
    env.update(GIT_TERMINAL_PROMPT="0", GIT_AUTHOR_NAME="ai-safe-copy", GIT_AUTHOR_EMAIL="noreply@localhost",
               GIT_COMMITTER_NAME="ai-safe-copy", GIT_COMMITTER_EMAIL="noreply@localhost")
    opts = ["-c", "core.autocrlf=false", "-c", "core.safecrlf=false", "-c", "core.longpaths=true",
            "-c", "commit.gpgsign=false", "-c", "core.hooksPath=" + os.devnull]
    try:
        for args in (["init", "-q", "--template="], ["config", "core.autocrlf", "false"],
                     ["config", "core.longpaths", "true"], ["add", "-A", "-f"], ["commit", "-q", "-m", "baseline"]):
            r = subprocess.run(["git"] + opts + args, cwd=path, env=env, stdin=subprocess.DEVNULL,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW,
                               timeout=600)
            if r.returncode:
                return False
        return True
    except (OSError, subprocess.SubprocessError):
        return False


def verify_copy(root, proj):
    """从磁盘重新读取副本逐个复查，返回残留位置（不含原值）。"""
    bad = []
    meta = {f[0]: f for f in proj.files}
    for rel, path in walk(root, ()):
        check_cancel(proj.cancel)
        if rel == GUIDE_NAME:
            continue
        if rel not in meta or match_any(rel, proj.exclude):
            bad.append("%s：不应出现的文件" % rel)
            continue
        text, _ = decode(read_bytes(path))
        blank = TOKEN_RE.sub(lambda m: " " * len(m.group()), text)
        for a, _, kind in find_spans(text, meta[rel][2], meta[rel][3]) + list(proj.san.known.find(blank)):
            bad.append("%s:%d：%s" % (rel, text.count("\n", 0, a) + 1, kind))
    return bad


def export(src, dst, strict=(), exclude=(), discard=False, cancel=None, progress=None):
    src, dst = os.path.abspath(os.path.expanduser(src)), os.path.abspath(os.path.expanduser(dst))
    check_paths(src, dst)
    if os.path.isdir(dst) and os.listdir(dst) and not discard:
        n = len(diff_copy(dst, load_state(dst)))
        if n:
            raise ToolError("副本里有 %d 个尚未写回的改动" % n)
    proj = Project(src, strict, exclude, cancel, progress)
    if not proj.files:
        raise ToolError("没有可导出的文件")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    tmp = tempfile.mkdtemp(prefix=os.path.basename(dst) + ".building-", dir=os.path.dirname(dst))
    files, report, totals = {}, [], {}
    try:
        for i, item in enumerate(proj.files):
            check_cancel(cancel)
            proj.progress("脱敏", i + 1, len(proj.files))
            rel, is_strict = item[0], item[3]
            raw, out, _, counts = proj.clean(*item)
            target = os.path.join(tmp, *rel.split("/"))
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target, "wb") as f:
                f.write(out)
            files[rel] = [digest(proj.key, raw), digest(proj.key, out)]
            if counts or is_strict:
                report.append((rel, "严格脱敏" if is_strict else "脱敏", counts))
            for k, c in counts.items():
                totals[k] = totals.get(k, 0) + c
        proj.progress("复查", 0, 0)
        bad = verify_copy(tmp, proj)
        if bad:
            raise ToolError("复查发现残留，副本已作废：\n" + "\n".join(bad[:30]))
        with open(os.path.join(tmp, GUIDE_NAME), "w", encoding="utf-8", newline="\n") as f:
            f.write(GUIDE)
            f.writelines("- `%s`（%s）\n" % x for x in sorted(proj.skipped)[:300])
            if len(proj.skipped) > 300:
                f.write("- 其余 %d 项从略\n" % (len(proj.skipped) - 300))
        has_git = git_baseline(tmp)
        check_cancel(cancel)
        old = None
        if os.path.isdir(dst):
            old = tmp + ".old"
            try:
                os.rename(dst, old)
            except OSError:
                raise ToolError("副本目录正被占用，请关闭正在使用它的程序后重试")
        try:
            os.rename(tmp, dst)
        except OSError:
            if old:
                os.rename(old, dst)
            raise ToolError("无法写入副本目录")
        write_json(state_path(dst), {"src": src, "dst": dst, "strict": list(strict), "exclude": list(exclude),
                                     "time": int(datetime.datetime.now().timestamp()), "files": files})
    finally:
        if os.path.isdir(tmp):
            rmtree(tmp)
    if old:
        rmtree(old)
    return {"dst": dst, "files": len(files), "report": report, "skipped": proj.skipped, "totals": totals, "git": has_git}


# ---------------------------------------------------------------- 写回

def diff_copy(dst, state):
    """副本相对导出时的改动：[(相对路径, 新增/修改/删除)]。"""
    if not state:
        raise ToolError("没有这个副本的记录，请重新生成")
    key, files, seen, out = local_key(), state["files"], set(), []
    for rel, path in walk(dst, EXCLUDE + tuple(state["exclude"])):
        if rel == GUIDE_NAME:
            continue
        seen.add(rel)
        if rel not in files:
            out.append((rel, "新增"))
        elif digest(key, read_bytes(path)) != files[rel][1]:
            out.append((rel, "修改"))
    out += [(rel, "删除") for rel in files if rel not in seen]
    return sorted(out)


def parent_ok(src, rel):
    """目标的各级父目录都不能是链接，防止写到源项目之外。"""
    cur = src
    for part in rel.split("/")[:-1]:
        cur = os.path.join(cur, part)
        try:
            st = os.lstat(cur)
        except FileNotFoundError:
            return True
        if is_link(st) or not stat.S_ISDIR(st.st_mode):
            return False
    return True


class Change(object):
    __slots__ = ("rel", "kind", "error", "note", "data", "base", "new", "copy_hash")

    def __init__(self, rel, kind):
        self.rel, self.kind = rel, kind
        self.error = self.note = ""
        self.data = None          # 还原后的字节，只在内存里
        self.base = self.new = b""  # 脱敏内容，供比对显示
        self.copy_hash = ""

    def diff(self):
        a, b = decode(self.base)[0].splitlines(), decode(self.new)[0].splitlines()
        return "\n".join(difflib.unified_diff(a, b, "原文件（脱敏）", "副本", lineterm=""))


def plan(dst, cancel=None, progress=None):
    """计算写回计划，不写任何文件。"""
    dst = os.path.abspath(os.path.expanduser(dst))
    state = load_state(dst)
    changes = [Change(*c) for c in diff_copy(dst, state)]
    if not changes:
        return state, []
    src = state["src"]
    if not os.path.isdir(src):
        raise ToolError("源项目目录不存在")
    proj = Project(src, state["strict"], state["exclude"], cancel, progress)
    meta = {f[0]: f for f in proj.files}
    for c in changes:
        check_cancel(cancel)
        target = os.path.join(src, *c.rel.split("/"))
        mapping, enc = {}, None
        if c.kind == "新增":
            if os.path.lexists(target):
                c.error = "源项目已有同名文件"
            elif not parent_ok(src, c.rel):
                c.error = "目标目录不是普通目录"
        elif c.rel not in meta or not parent_ok(src, c.rel):
            c.error = "原文件已不存在或无法处理"
        else:
            raw, c.base, mapping, _ = proj.clean(*meta[c.rel])
            enc = decode(raw)[1]
            if digest(proj.key, raw) != state["files"][c.rel][0]:
                c.error = "原文件在生成副本后被改过"
            elif digest(proj.key, c.base) != state["files"][c.rel][1]:
                c.error = "脱敏结果已变化，请重新生成副本"
        if c.kind == "删除":
            c.note = "将删除原文件"
            continue
        c.new = read_bytes(os.path.join(dst, *c.rel.split("/")))
        c.copy_hash = digest(proj.key, c.new)
        if c.error:
            continue
        old_n, new_n = {}, {}
        for d, data in ((old_n, c.base), (new_n, c.new)):
            for t in TOKEN_RE_B.findall(data):
                d[t] = d.get(t, 0) + 1
        if set(new_n) - set(mapping):
            c.error = "含有不属于本文件的占位符"
            continue
        if c.new.count(b"__REDACTED_") != sum(new_n.values()):
            c.error = "占位符被改坏"
            continue
        if enc and enc != "utf-8" and c.new and decode(c.new)[1] != enc and not c.new.isascii():
            c.error = "文件编码被改变（原为 %s）" % ("GBK" if enc == "gb18030" else enc)
            continue
        notes = []
        if any(new_n[t] > old_n.get(t, 0) for t in new_n):
            notes.append("机密值出现次数增加")
        if any(old_n[t] > new_n.get(t, 0) for t in old_n):
            notes.append("移除了部分机密值")
        c.note = "，".join(notes)
        c.data = TOKEN_RE_B.sub(lambda m: mapping[m.group()], c.new)
    return state, changes


def apply_changes(state, changes):
    """写回选中的改动，返回 (成功路径, [(路径, 原因)], 备份目录)。写前备份原文件。"""
    key, src, dst = local_key(), state["src"], state["dst"]
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    backup = os.path.join(home_dir(), "backup", os.path.basename(src) + "-" + stamp)
    done, failed = [], []
    for c in changes:
        target = os.path.join(src, *c.rel.split("/"))
        tmp = None
        try:
            if c.error:
                raise ToolError(c.error)
            if not parent_ok(src, c.rel):
                raise ToolError("目标目录不是普通目录")
            if c.kind == "新增":
                if os.path.lexists(target):
                    raise ToolError("源项目已有同名文件")
            else:
                if is_link(os.lstat(target)) or digest(key, read_bytes(target)) != state["files"][c.rel][0]:
                    raise ToolError("原文件在生成副本后被改过")
                keep = os.path.join(backup, *c.rel.split("/"))
                os.makedirs(os.path.dirname(keep), exist_ok=True)
                shutil.copy2(target, keep)
            if c.kind == "删除":
                os.remove(target)
                state["files"].pop(c.rel, None)
            else:
                os.makedirs(os.path.dirname(target), exist_ok=True)
                fd, tmp = tempfile.mkstemp(prefix=".aisafe-", dir=os.path.dirname(target))
                with os.fdopen(fd, "wb") as f:
                    f.write(c.data)
                if c.kind == "修改":
                    shutil.copymode(target, tmp)
                else:
                    os.chmod(tmp, 0o644)
                os.replace(tmp, target)
                tmp = None
                state["files"][c.rel] = [digest(key, c.data), c.copy_hash]
            done.append(c.rel)
        except (OSError, ToolError) as e:
            failed.append((c.rel, str(e) if isinstance(e, ToolError) else (e.strerror or "写入失败")))
        finally:
            if tmp and os.path.exists(tmp):
                os.remove(tmp)
    if done:
        write_json(state_path(dst), state)
    return done, failed, backup if os.path.isdir(backup) else ""


KIND_TEXT = {"PWD": "密码/密钥", "TOKEN": "令牌", "KEY": "密钥", "CRED": "账号密码", "HOST": "IP", "STR": "配置值",
             "COMMENT": "注释", "NUM": "长数字"}


def counts_text(counts):
    return "，".join("%s %d" % (KIND_TEXT[k], counts[k]) for k in KIND_TEXT if counts.get(k))


# ---- 界面样式：四个工具各带一份相同的副本（须能单独复制运行），改动时同步替换整段 ----
def apply_theme(root, scale, compact):
    """现代浅色样式。基于内置 clam 主题，圆角等图形按屏幕缩放用代码绘制，不依赖资源文件。"""
    import math
    import tkinter as tk
    from tkinter import font as tkfont, ttk
    back, card, line, edge = "#f4f6f9", "#ffffff", "#dde2e8", "#cfd6de"
    text, muted, accent, danger = "#1f2328", "#5f6b76", "#0f6cbd", "#c42b1c"
    selected, hover, pressed = "#dcebfa", "#e6eaf0", "#d6dde5"
    images = root.theme_images = []            # 保持图片引用，被回收后控件会变空白

    def px(v):
        return int(v * scale)

    def rgb(c):
        return [int(c[i:i + 2], 16) for i in (1, 3, 5)]

    def mix(c1, c2, t):
        t = min(1.0, max(0.0, t))
        return [u + (v - u) * t for u, v in zip(c1, c2)]

    def segment(x, y, a, b):
        """点到线段的距离；两端相同时即到点的距离。"""
        dx, dy = b[0] - a[0], b[1] - a[1]
        t = ((x - a[0]) * dx + (y - a[1]) * dy) / ((dx * dx + dy * dy) or 1)
        t = min(1.0, max(0.0, t))
        return math.hypot(x - a[0] - t * dx, y - a[1] - t * dy)

    def paint(w, h, color, width=None):
        """逐像素绘制 w×h 的图案；width 更大时右侧留透明。"""
        img = tk.PhotoImage(master=root, width=width or w, height=h)
        img.put(" ".join("{" + " ".join("#%02x%02x%02x" % tuple(round(v) for v in color(x + .5, y + .5))
                                        for x in range(w)) + "}" for y in range(h)), to=(0, 0))
        images.append(img)
        return img

    def box(fill, border=None, behind=back, radius=None, size=None, mark=(), thick=.9, width=None):
        """圆角矩形，边缘与背后的颜色混合来抗锯齿；mark 为叠加的白色折线（0~1 坐标）。"""
        rad = px(5) if radius is None else radius
        n, rim = size or 2 * px(5) + 4, max(1, px(1))
        f, b, k = rgb(fill), rgb(border or fill), rgb(behind)
        pts = [(x * n, y * n) for x, y in mark]

        def color(x, y):
            qx, qy = abs(x - n / 2) - (n / 2 - rad), abs(y - n / 2) - (n / 2 - rad)
            d = math.hypot(max(qx, 0), max(qy, 0)) + min(max(qx, qy), 0) - rad
            c = mix(mix(k, b, .5 - d), f, .5 - d - rim)
            for p, q in zip(pts, pts[1:]):
                c = mix(c, (255, 255, 255), .5 + thick * scale - segment(x, y, p, q))
            return c
        return paint(n, n, color, width)

    def chevron(w, h, *pts):
        pts = [(x * scale, y * scale) for x, y in pts]
        return paint(round(w * scale), round(h * scale), lambda x, y: mix(rgb(card), rgb(muted), max(
            .5 + .7 * scale - segment(x, y, p, q) for p, q in zip(pts, pts[1:]))))

    style = ttk.Style(root)
    style.theme_use("clam")
    pad_v = px(2 if compact else 4)
    row_h = tkfont.nametofont("TkDefaultFont").metrics("linespace") + px(6 if compact else 12)
    bold = ("Microsoft YaHei UI", 10, "bold")

    def flat(name, color, **kw):
        style.configure(name, background=color, bordercolor=color, lightcolor=color, darkcolor=color, **kw)

    root.configure(bg=back)
    style.configure(".", font="TkDefaultFont", background=back, foreground=text, troughcolor=card,
                    selectbackground=accent, selectforeground="#ffffff", insertcolor=text)
    style.map(".", foreground=[("disabled", "#a5adb6")])
    style.configure("Section.TLabel", font=bold, padding=(0, px(3)))
    style.configure("Hint.TLabel", foreground=muted)
    flat("Card.TFrame", card, relief="solid", borderwidth=1)
    style.configure("Card.TFrame", bordercolor=line)

    # 按钮
    def button(name, normal, over, down, off, focus=accent):
        el = name + ".box"
        style.element_create(el, "image", box(*normal), ("disabled", box(*off)), ("pressed", box(*down)),
                             ("active", box(*over)), ("focus", box(normal[0], focus)),
                             border=px(5) + 1, padding=px(3), sticky="nswe")
        style.layout(name, [(el, {"sticky": "nswe", "children": [("Button.padding", {
            "sticky": "nswe", "children": [("Button.label", {"sticky": "nswe"})]})]})])
    button("TButton", (card, edge), (hover, "#c3ccd6"), (pressed, "#b8c2cd"), (back, line))
    button("Primary.TButton", (accent,), ("#2b7fca",), ("#0c5a9e",), ("#a9c8e4",), "#0a3f70")
    button("Danger.TButton", (card, edge), ("#fdecea", "#e3a29b"), ("#f9d6d2", danger), (back, line), danger)
    style.configure("TButton", width=-4, padding=(px(8), pad_v - 1), anchor="center")
    style.configure("Primary.TButton", foreground="#ffffff")
    style.map("Primary.TButton", foreground=[("disabled", "#ffffff")])
    style.configure("Danger.TButton", foreground=danger)

    # 输入框、下拉框、数字框
    style.element_create("Modern.field", "image", box(card, edge), ("disabled", box(back, line)),
                         ("focus", box(card, accent)), border=px(5) + 1, padding=px(2), sticky="nswe")
    down = chevron(16, 16, (4.5, 6.5), (8, 10), (11.5, 6.5))
    style.element_create("Modern.Combo.downarrow", "image", down, sticky="")
    style.element_create("Modern.Spin.uparrow", "image", chevron(16, 9, (5, 6.5), (8, 3.5), (11, 6.5)), sticky="")
    style.element_create("Modern.Spin.downarrow", "image", chevron(16, 9, (5, 2.5), (8, 5.5), (11, 2.5)), sticky="")
    arrows = {"TEntry": [], "TCombobox": [("Modern.Combo.downarrow", {"side": "right", "sticky": ""})],
              "TSpinbox": [("null", {"side": "right", "sticky": "", "children": [
                  ("Modern.Spin.uparrow", {"side": "top"}), ("Modern.Spin.downarrow", {"side": "bottom"})]})]}
    for name, extra in arrows.items():
        kind = name[1:]
        style.layout(name, [("Modern.field", {"sticky": "nswe", "children": extra + [(kind + ".padding", {
            "expand": "1", "sticky": "nswe", "children": [(kind + ".textarea", {"sticky": "nswe"})]})]})])
        style.configure(name, padding=(px(5), pad_v))
    style.map("TCombobox", selectbackground=[("readonly", card)],
              selectforeground=[("readonly", "disabled", "#a5adb6"), ("readonly", text)])

    # 复选框、单选框：图片右侧留透明作为与文字的间距
    n = px(16)
    tick, dot = ((.25, .52), (.43, .7), (.76, .33)), ((.5, .5), (.5, .5))
    for name, mark, rad, thick in (("Checkbutton", tick, px(3), .9), ("Radiobutton", dot, n / 2, 2.6)):
        def state(fill, border=None):
            return box(fill, border, radius=rad, size=n, width=n + px(6), mark=mark if fill != card and fill != back
                       else (), thick=thick)
        el = f"Modern.{name}.indicator"
        style.element_create(el, "image", state(card, "#9aa5b1"), ("disabled", "selected", state("#a9c8e4")),
                             ("disabled", state(back, line)), ("selected", "active", state("#2b7fca")),
                             ("selected", state(accent)), ("active", state(card, accent)),
                             ("focus", state(card, accent)), sticky="")
        style.layout("T" + name, [(name + ".padding", {"sticky": "nswe", "children": [
            (el, {"side": "left", "sticky": ""}), (name + ".label", {"side": "left", "sticky": "nswe"})]})])
        style.configure("T" + name, padding=px(3))
        style.map("T" + name, background=[])

    # 列表与目录树。Treeview 用 user1 表示已展开、user2 表示没有子项
    flat("Treeview", card, fieldbackground=card, borderwidth=0, rowheight=row_h, font="TkDefaultFont")
    style.map("Treeview", background=[("selected", selected)], foreground=[("selected", text)],
              bordercolor=[], lightcolor=[])
    flat("Treeview.Heading", card, font="TkDefaultFont", foreground=muted, relief="flat",
         padding=(px(2), pad_v + px(2)))
    style.map("Treeview.Heading", background=[("active", hover)], relief=[])
    blank = tk.PhotoImage(master=root, width=round(16 * scale), height=round(16 * scale))
    images.append(blank)
    closed = tk.PhotoImage(master=root, width=blank.width(), height=blank.height())
    opened = tk.PhotoImage(master=root, width=blank.width(), height=blank.height())
    for img, pts in ((closed, ((6, 4), (10, 8), (6, 12))), (opened, ((4, 6), (8, 10), (12, 6)))):
        pts = [(x * scale, y * scale) for x, y in pts]
        for y in range(img.height()):          # 只画线条附近的像素，其余透明，选中行上也能用
            for x in range(img.width()):
                v = min(1.0, .5 + .7 * scale - min(segment(x + .5, y + .5, p, q) for p, q in zip(pts, pts[1:])))
                if v > .05:
                    img.put("#%02x%02x%02x" % tuple(round(c) for c in mix(rgb(card), rgb(muted), v)), (x, y))
        images.append(img)
    style.element_create("Modern.Tree.indicator", "image", closed, ("user2", blank), ("user1", opened))
    style.layout("Treeview.Item", [("Treeitem.padding", {"sticky": "nswe", "children": [
        ("Modern.Tree.indicator", {"side": "left", "sticky": ""}), ("Treeitem.image", {"side": "left", "sticky": ""}),
        ("Treeitem.text", {"side": "left", "sticky": ""})]})])
    style.configure("Treeview", indent=px(18))

    # 滚动条：无箭头，圆头滑块
    n = px(10)
    thumb = [box(c, card, card, radius=px(4), size=n) for c in ("#c3cad2", "#98a3af")]
    for way, along in (("Vertical", "ns"), ("Horizontal", "we")):
        el = f"Modern.{way}.thumb"
        style.element_create(el, "image", thumb[0], ("pressed", thumb[1]), ("active", thumb[1]),
                             border=n // 2 - 1, sticky="nswe")
        style.layout(f"{way}.TScrollbar", [(f"{way}.Scrollbar.trough", {"sticky": along, "children": [
            (el, {"expand": "1", "sticky": "nswe"})]})])
    flat("TScrollbar", card, troughcolor=card)

    # 分组框、标签页、进度条、分隔条
    flat("TLabelframe", back, padding=px(5 if compact else 10))
    style.configure("TLabelframe", bordercolor=line)
    style.configure("TLabelframe.Label", font=bold)

    def tab(rule):
        size, thick = 12, max(2, px(2))
        return paint(size, size, lambda x, y: rgb(rule if y > size - thick else back))
    style.element_create("Modern.tab", "image", tab(line), ("selected", tab(accent)), ("active", tab("#9aa5b1")),
                         border=4, sticky="nswe")
    style.layout("TNotebook.Tab", [("Modern.tab", {"sticky": "nswe", "children": [("Notebook.padding", {
        "sticky": "nswe", "children": [("Notebook.label", {"sticky": ""})]})]})])
    flat("TNotebook", back, borderwidth=0, tabmargins=0)
    style.configure("TNotebook.Tab", font=bold, foreground=muted, padding=(px(14), px(6)))
    style.map("TNotebook.Tab", foreground=[("selected", accent)], background=[], lightcolor=[], bordercolor=[],
              padding=[], expand=[])
    n = px(6)
    for part, color, behind in (("trough", "#dde3ea", back), ("pbar", accent, "#dde3ea")):
        style.element_create("Modern.Progress." + part, "image", box(color, color, behind, radius=n / 2, size=n),
                             border=n // 2 - 1, padding=0, sticky="we")
    style.layout("Horizontal.TProgressbar", [("Modern.Progress.trough", {"sticky": "we", "children": [
        ("Modern.Progress.pbar", {"side": "left", "sticky": ""})]})])
    style.configure("TPanedwindow", background=back)
    style.configure("Sash", sashthickness=px(10), gripcount=0, background=back, bordercolor=back, lightcolor=back)

    # 非 ttk 控件；Card 内的文本框由外层卡片提供边框
    for key, value in (
            ("*Toplevel.background", back), ("*Frame.background", back), ("*Label.background", back),
            ("*Text.borderWidth", 0), ("*Text.padX", px(10)), ("*Text.padY", px(7)),
            ("*Listbox.borderWidth", 0), ("*Listbox.background", card), ("*Listbox.foreground", text),
            ("*Listbox.selectBackground", selected), ("*Listbox.selectForeground", text),
            *((f"*{w}.{k}", v) for w in ("Text", "Listbox") for k, v in (
                ("highlightThickness", 1), ("highlightBackground", line), ("highlightColor", accent))),
            ("*Card.Text.highlightThickness", 0), ("*Card.Listbox.highlightThickness", 0),
            ("*TCombobox*Listbox.highlightThickness", 0)):
        root.option_add(key, value)


def card_frame(parent, **kw):
    """带细边框的白色容器，用来放列表或文本框及其滚动条。"""
    from tkinter import ttk
    return ttk.Frame(parent, class_="Card", style="Card.TFrame", padding=1, **kw)
# ---- 界面样式结束 ----


def auto_scroll(sb, widget, **pack_opts):
    """纵向滚动条只在内容超出时显示；返回给 widget 的 yscrollcommand。"""
    if "after" not in pack_opts:
        pack_opts["before"] = widget
    def set_(first, last):
        sb.set(first, last)
        need = float(first) > 0.0 or float(last) < 1.0
        if need and not sb.winfo_manager():
            sb.pack(**pack_opts)
        elif not need and sb.winfo_manager():
            sb.pack_forget()
    return set_


# ---------------------------------------------------------------- 界面

class App(object):
    def __init__(self, root):
        import tkinter as tk
        from tkinter import ttk
        self.tk, self.ttk, self.root = tk, ttk, root
        self.q = queue.Queue()
        self.cancel = threading.Event()
        self.busy = False
        self.report, self.state, self.changes = [], None, []
        root.title(APP_TITLE)
        self.scale = max(1.0, root.winfo_fpixels("1i") / 96.0)
        self._setup_style()
        px = self.px
        pad = {"padx": px(8), "pady": px(3)}
        outer = {"padx": self.gap, "pady": px(5)}

        form = ttk.LabelFrame(root, text="项目")
        form.pack(fill="x", **outer)
        form.columnconfigure(1, weight=1)
        self.var_src, self.var_dst = tk.StringVar(), tk.StringVar()
        self.var_strict, self.var_exclude = tk.StringVar(), tk.StringVar()
        ttk.Label(form, text="源项目：").grid(row=0, column=0, sticky="e", **pad)
        self.cb_src = ttk.Combobox(form, textvariable=self.var_src)
        self.cb_src.grid(row=0, column=1, sticky="we", **pad)
        self.cb_src.bind("<<ComboboxSelected>>", self.on_recent)
        ttk.Button(form, text="浏览…", command=self.browse_src).grid(row=0, column=2, **pad)
        ttk.Label(form, text="副本目录：").grid(row=1, column=0, sticky="e", **pad)
        ttk.Entry(form, textvariable=self.var_dst).grid(row=1, column=1, sticky="we", **pad)
        ttk.Button(form, text="浏览…", command=self.browse_dst).grid(row=1, column=2, **pad)
        ttk.Label(form, text="追加严格脱敏：").grid(row=2, column=0, sticky="e", **pad)
        ttk.Entry(form, textvariable=self.var_strict).grid(row=2, column=1, columnspan=2, sticky="we", **pad)
        ttk.Label(form, text="追加排除：").grid(row=3, column=0, sticky="e", **pad)
        ttk.Entry(form, textvariable=self.var_exclude).grid(row=3, column=1, columnspan=2, sticky="we", **pad)
        bar = ttk.Frame(form)
        bar.grid(row=4, column=0, columnspan=3, sticky="we", **pad)
        self.btn_export = ttk.Button(bar, text="生成安全副本", style="Primary.TButton", command=self.on_export)
        self.btn_export.pack(side="left")
        self.btn_plan = ttk.Button(bar, text="检查改动", command=self.on_plan)
        self.btn_plan.pack(side="left", padx=(px(8), 0))
        self.btn_stop = ttk.Button(bar, text="停止", command=self.cancel.set, state="disabled")
        self.btn_stop.pack(side="left", padx=(px(8), 0))
        ttk.Button(bar, text="复制副本路径", command=self.copy_dst).pack(side="right")
        ttk.Button(bar, text="打开副本目录", command=self.open_dst).pack(side="right", padx=(0, px(8)))

        pf = ttk.Frame(root)
        pf.pack(fill="x", **outer)
        self.pbar = ttk.Progressbar(pf, maximum=1000)
        self.pbar.pack(fill="x")
        self.var_status = tk.StringVar(value="就绪")
        ttk.Label(pf, textvariable=self.var_status).pack(anchor="w")

        self.nb = ttk.Notebook(root)
        self.nb.pack(fill="both", expand=True, **outer)
        t1 = ttk.Frame(self.nb)
        self.nb.add(t1, text="脱敏结果")
        head = ttk.Frame(t1)
        head.pack(fill="x", pady=px(6))
        ttk.Label(head, text="状态：").pack(side="left")
        self.var_filter = tk.StringVar(value="全部")
        cb = ttk.Combobox(head, textvariable=self.var_filter, state="readonly", width=12,
                          values=("全部", "严格脱敏", "脱敏", "未包含"))
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", lambda e: self.fill_report())
        self.tree_r = self.table(t1, (("rel", "文件", 520), ("how", "状态", 110), ("info", "明细", 420)), "browse")

        t2 = ttk.Frame(self.nb)
        self.nb.add(t2, text="改动写回")
        head = ttk.Frame(t2)
        head.pack(fill="x", pady=px(6))
        self.btn_apply = ttk.Button(head, text="写回选中", style="Primary.TButton", command=self.on_apply)
        self.btn_apply.pack(side="left")
        ttk.Button(head, text="选中可直接写回的", command=self.select_clean).pack(side="left", padx=(px(8), 0))
        panes = ttk.PanedWindow(t2, orient="vertical")
        panes.pack(fill="both", expand=True)
        up, down = ttk.Frame(panes), ttk.Frame(panes)
        panes.add(up, weight=2)
        panes.add(down, weight=3)
        self.tree_c = self.table(up, (("rel", "文件", 520), ("kind", "改动", 80), ("info", "说明", 420)), "extended", 5)
        self.tree_c.tag_configure("bad", foreground="#cf222e")
        self.tree_c.tag_configure("warn", foreground="#bc4c00")
        self.tree_c.bind("<<TreeviewSelect>>", self.show_diff)
        card = card_frame(down)
        card.pack(fill="both", expand=True)
        self.txt = tk.Text(card, wrap="none", font="TkFixedFont", height=8, state="disabled")
        sb = ttk.Scrollbar(card, command=self.txt.yview)
        self.txt.configure(yscrollcommand=auto_scroll(sb, self.txt, side="right", fill="y"))
        self.txt.pack(fill="both", expand=True)
        self.txt.tag_configure("add", foreground="#1a7f37")
        self.txt.tag_configure("del", foreground="#cf222e")
        self.txt.tag_configure("pos", foreground="#0969da")

        self.load_recent()
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        root.after(80, self.poll)

    def px(self, v):
        return int(v * self.scale)

    def _setup_style(self):
        from tkinter import font as tkfont
        root, px = self.root, self.px
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        limit_w, limit_h = sw - px(32), sh - px(100)
        root.minsize(min(px(820), limit_w), min(px(620), limit_h))
        width, height = min(px(1160), limit_w), min(px(820), limit_h)
        root.geometry(f"{width}x{height}+{(sw - width) // 2}+{max(0, (sh - height - px(50)) // 2)}")
        compact = limit_h < px(760)
        self.gap = px(10 if compact else 16)
        for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
            tkfont.nametofont(name).configure(family="Microsoft YaHei UI", size=10)
        tkfont.nametofont("TkFixedFont").configure(family="Consolas", size=10)
        apply_theme(root, self.scale, compact)

    def table(self, parent, cols, mode, height=8):
        card = card_frame(parent)
        card.pack(fill="both", expand=True)
        tree = self.ttk.Treeview(card, columns=[c[0] for c in cols], show="headings", selectmode=mode, height=height)
        for c, title, w in cols:
            tree.heading(c, text=title, anchor="w")
            tree.column(c, width=self.px(w), anchor="w")
        sb = self.ttk.Scrollbar(card, command=tree.yview)
        tree.configure(yscrollcommand=auto_scroll(sb, tree, side="right", fill="y"))
        tree.pack(fill="both", expand=True)
        return tree

    # -- 目录
    def load_recent(self):
        self.recent = list_states()
        self.cb_src["values"] = [s["src"] for s in self.recent]
        if self.recent and not self.var_src.get():
            self.cb_src.current(0)
            self.on_recent()

    def on_recent(self, _=None):
        i = self.cb_src.current()
        if 0 <= i < len(self.recent):
            s = self.recent[i]
            self.var_dst.set(s["dst"])
            self.var_strict.set(", ".join(s["strict"]))
            self.var_exclude.set(", ".join(s["exclude"]))

    def browse_src(self):
        from tkinter import filedialog
        d = filedialog.askdirectory(parent=self.root, title="选择源项目")
        if d:
            d = os.path.normpath(d)
            self.var_src.set(d)
            self.var_dst.set(default_dst(d))

    def browse_dst(self):
        from tkinter import filedialog
        d = filedialog.askdirectory(parent=self.root, title="选择副本目录")
        if d:
            self.var_dst.set(os.path.normpath(d))

    def open_dst(self):
        d = self.var_dst.get().strip()
        if os.path.isdir(d):
            if hasattr(os, "startfile"):
                os.startfile(d)
            else:
                subprocess.Popen(["xdg-open", d])

    def copy_dst(self):
        self.root.clipboard_clear()
        self.root.clipboard_append(self.var_dst.get().strip())
        self.var_status.set("已复制副本路径")

    # -- 后台任务
    def run(self, func, done):
        if self.busy:
            return
        self.busy = True
        self.cancel.clear()
        self.set_buttons()
        last = [0.0]

        def progress(stage, i, n):
            now = datetime.datetime.now().timestamp()
            if now - last[0] > 0.1 or i == n:
                last[0] = now
                self.q.put(("progress", stage, i, n))

        def work():
            try:
                self.q.put(("done", done, func(progress)))
            except ToolError as e:
                self.q.put(("error", str(e)))
            except Exception as e:  # 后台线程异常必须回到界面；只报类型和位置，不带内容
                tb = e.__traceback__
                while tb and tb.tb_next:
                    tb = tb.tb_next
                self.q.put(("error", "内部错误：%s（第 %s 行）" % (type(e).__name__, tb.tb_lineno if tb else "?")))
        threading.Thread(target=work, daemon=True).start()

    def set_buttons(self):
        for b in (self.btn_export, self.btn_plan, self.btn_apply):
            b.configure(state="disabled" if self.busy else "normal")
        self.btn_stop.configure(state="normal" if self.busy else "disabled")

    def poll(self):
        try:
            while True:
                m = self.q.get_nowait()
                if m[0] == "progress":
                    _, stage, i, n = m
                    self.pbar["value"] = 1000 * i / n if n else 1000
                    self.var_status.set("%s %d / %d" % (stage, i, n) if n else stage)
                    continue
                self.busy = False
                self.pbar["value"] = 0
                self.set_buttons()
                if m[0] == "done":
                    m[1](m[2])
                else:
                    from tkinter import messagebox
                    self.var_status.set(m[1].splitlines()[0])
                    messagebox.showerror(APP_TITLE, m[1], parent=self.root)
        except queue.Empty:
            pass
        self.root.after(80, self.poll)

    def on_close(self):
        self.cancel.set()
        if self.busy:
            self.root.after(100, self.on_close)
        else:
            self.root.destroy()

    # -- 生成
    def on_export(self):
        from tkinter import messagebox
        src, dst = self.var_src.get().strip(), self.var_dst.get().strip()
        if not src or not dst:
            self.var_status.set("请选择源项目和副本目录")
            return
        strict, exclude = split_names(self.var_strict.get()), split_names(self.var_exclude.get())
        discard = False
        try:
            state = load_state(dst)
            if state and os.path.isdir(dst) and os.listdir(dst):
                n = len(diff_copy(dst, state))
                if n:
                    if not messagebox.askyesno(APP_TITLE, "副本里有 %d 个尚未写回的改动，确定丢弃？" % n,
                                               default="no", icon="warning", parent=self.root):
                        return
                    discard = True
        except (ToolError, OSError) as e:
            messagebox.showerror(APP_TITLE, str(e), parent=self.root)
            return
        self.run(lambda p: export(src, dst, strict, exclude, discard, self.cancel, p), self.exported)

    def exported(self, r):
        self.report = [(rel, how, counts_text(c)) for rel, how, c in r["report"]]
        self.report += [(rel, "未包含", why) for rel, why in sorted(r["skipped"])]
        self.fill_report()
        self.set_changes(None, [])
        self.load_recent()
        self.nb.select(0)
        self.var_status.set("已生成 %d 个文件，复查通过%s" % (r["files"], "" if r["git"] else "；未能建立 git 基线"))

    def fill_report(self):
        self.tree_r.delete(*self.tree_r.get_children())
        f = self.var_filter.get()
        for row in self.report:
            if f in ("全部", row[1]):
                self.tree_r.insert("", "end", values=row)

    # -- 写回
    def on_plan(self):
        dst = self.var_dst.get().strip()
        if dst:
            self.run(lambda p: plan(dst, self.cancel, p), lambda r: self.planned(*r))

    def planned(self, state, changes):
        self.set_changes(state, changes)
        self.nb.select(1)
        self.var_status.set("共 %d 个改动" % len(changes))

    def set_changes(self, state, changes):
        self.state, self.changes = state, changes
        self.tree_c.delete(*self.tree_c.get_children())
        for i, c in enumerate(changes):
            tag = "bad" if c.error else "warn" if c.note else ""
            self.tree_c.insert("", "end", iid=str(i), values=(c.rel, c.kind, c.error or c.note), tags=(tag,))
        self.select_clean()
        self.show_diff()

    def select_clean(self):
        self.tree_c.selection_set([str(i) for i, c in enumerate(self.changes) if not c.error and not c.note])

    def show_diff(self, _=None):
        sel = self.tree_c.selection()
        focus = self.tree_c.focus()
        pick = focus if focus in sel else (sel[0] if sel else "")
        self.txt.configure(state="normal")
        self.txt.delete("1.0", "end")
        if pick:
            for line in self.changes[int(pick)].diff().split("\n")[:5000]:
                tag = {"+": "add", "-": "del", "@": "pos"}.get(line[:1], "")
                self.txt.insert("end", line + "\n", tag)
        self.txt.configure(state="disabled")

    def on_apply(self):
        from tkinter import messagebox
        picked = [self.changes[int(i)] for i in self.tree_c.selection()]
        picked = [c for c in picked if not c.error]
        if not picked:
            self.var_status.set("没有选中可写回的改动")
            return
        names = "\n".join("%s  %s%s" % (c.kind, c.rel, "（%s）" % c.note if c.note else "") for c in picked[:15])
        if len(picked) > 15:
            names += "\n… 共 %d 个" % len(picked)
        if messagebox.askyesno(APP_TITLE, "写回到 %s？\n\n%s" % (self.state["src"], names), parent=self.root):
            state = self.state
            self.run(lambda p: apply_changes(state, picked), self.applied)

    def applied(self, r):
        from tkinter import messagebox
        done, failed, backup = r
        left = [c for c in self.changes if c.rel not in set(done)]
        self.set_changes(self.state, left)
        self.var_status.set("已写回 %d 个，失败 %d 个%s" % (len(done), len(failed), "；备份：" + backup if backup else ""))
        if failed:
            messagebox.showerror(APP_TITLE, "\n".join("%s：%s" % f for f in failed[:20]), parent=self.root)


# ---------------------------------------------------------------- 命令行

def cli(argv):
    import argparse
    ap = argparse.ArgumentParser(prog="ai_safe_copy.pyw", description=APP_TITLE)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--export", nargs="+", metavar=("源项目", "副本目录"), help="生成安全副本")
    g.add_argument("--changes", metavar="副本目录", help="查看副本里的改动，不写入")
    g.add_argument("--apply", metavar="副本目录", help="还原密钥并写回源项目")
    ap.add_argument("--strict", default="", help="追加严格脱敏的目录或文件，逗号分隔")
    ap.add_argument("--exclude", default="", help="追加排除的目录或文件，逗号分隔")
    ap.add_argument("--discard", action="store_true", help="丢弃副本里未写回的改动")
    ap.add_argument("--only", default="", help="只写回指定文件；带提示的改动和删除必须在这里点名")
    a = ap.parse_args(argv)
    try:
        if a.export:
            if len(a.export) > 2:
                ap.error("--export 最多两个参数")
            src = a.export[0]
            r = export(src, a.export[1] if len(a.export) > 1 else default_dst(src), split_names(a.strict),
                       split_names(a.exclude), a.discard)
            for rel, how, counts in r["report"]:
                print("[%s] %s  %s" % (how, rel, counts_text(counts)))
            for rel, why in sorted(r["skipped"]):
                print("[未包含] %s  %s" % (rel, why))
            print("已生成 %d 个文件，复查通过：%s" % (r["files"], r["dst"]))
            if not r["git"]:
                print("未能建立 git 基线")
            return 0
        state, changes = plan(a.changes or a.apply)
        for c in changes:
            print("%s %s  %s" % (c.kind, c.rel, "拒绝：" + c.error if c.error else c.note))
        if a.changes:
            print("共 %d 个改动" % len(changes))
            return 0
        only = split_names(a.only)
        missing = set(only) - {c.rel for c in changes}
        if missing:
            raise ToolError("没有这些改动：" + ", ".join(sorted(missing)))
        picked = [c for c in changes if (c.rel in only if only else not c.error and not c.note)]
        done, failed, backup = apply_changes(state, picked)
        for rel, why in failed:
            print("失败 %s：%s" % (rel, why))
        print("已写回 %d 个，未写回 %d 个%s" % (len(done), len(changes) - len(done), "，备份：" + backup if backup else ""))
        return 1 if failed else 0
    except ToolError as e:
        print("错误：%s" % e, file=sys.stderr)
        return 1


# ---------------------------------------------------------------- 自测

def selftest():
    root = tempfile.mkdtemp(prefix="ai-safe-copy-test-")
    os.environ["AI_SAFE_COPY_HOME"] = os.path.join(root, "home")
    src, dst = os.path.join(root, "work", "cll"), os.path.join(root, "safe", "cll")
    fails = []

    def ok(name, cond):
        print(("PASS " if cond else "FAIL ") + name)
        if not cond:
            fails.append(name)

    def put(rel, data):
        p = os.path.join(src, *rel.split("/"))
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f:
            f.write(data if isinstance(data, bytes) else data.encode("utf-8"))

    def get(base, rel):
        return read_bytes(os.path.join(base, *rel.split("/")))

    def edit(rel, a, b):
        p = os.path.join(dst, *rel.split("/"))
        d = read_bytes(p)
        assert a in d, rel
        with open(p, "wb") as f:
            f.write(d.replace(a, b))

    def raises(func, word):
        try:
            func()
        except ToolError as e:
            return word in str(e)
        return False

    # 以下均为自测专用的假数据，拆开拼接以免被密钥扫描器误报
    aws, ali = "AKIA" + "QX7ZJ2M4N8P1R5T9", "LTAI" + "5tQ8mZx3Kd7Wv2Bn"
    pem = "-----BEGIN RSA " + "PRIVATE KEY-----\nMIIEpAIBAAKCAQEA0fakefakefake\nq9fakeline2\n-----END RSA " + "PRIVATE KEY-----"
    leaks = ["Db#Pass-9x1", "10.20.30.40", "cll_admin", "OldPwd2019", "heimdall", "667788990", "Rds!auth77", "iniPw_33x",
             "yamlPw-55", "envSecret9", "urlPw123", "dsnPw456", aws, ali, "MIIEpAIBAAKCAQEA0fake", "q9fakeline2",
             "zh_Pw8888", "HIST_only_9", "runtimePw7", "idea_user", "s3cr3tInline", "connPw77", "heredocPw5", "tern_Val1",
             "Zm9vYmFyMTIzNDU2Nzg5MGFiY2RlZg", "htmlTail99", "cmtPw4321", "dfltPw_66", "qwmzkdjrtbxnplvc"]
    conf = """<?php
/*
 * 生产库
 * root / OldPwd2019
 */
return array(
    'DB_TYPE' => 'mysql', // 类型
    'DB_HOST' => '10.20.30.40',
    'DB_USER' => "cll_admin",
    'DB_PWD'  => 'Db#Pass-9x1', # 旧 cmtPw4321
    'DB_PORT' => 3306,
    'SMS_PWD' => 667788990,
    'REDIS_AUTH' => 'Rds!auth77',
    'CODE_WORD_PASSWORD' => 'heimdall',
    'MAIL_PASSWORD' => 'qwmzkdjrtbxnplvc',
    'X' => DEBUG ? 'tern_Val1' : 'b',
    'DEFAULT_FILTER' => 'htmlspecialchars',
    'URL' => 'http://a.b/c//d', 'LIST' => array('x1', 'y\\'2'),
    'DOC' => <<<EOT
heredocPw5 it's
EOT
    ,
);
?>
htmlTail99
"""
    put("Application/Common/Conf/PRO.php", conf)
    put("Application/Common/Conf/app.ini", "[db]\nhost=10.20.30.40\npassword = iniPw_33x\n; 端口\nport=3306\n")
    put("Application/Common/Conf/app.yaml", "db:\n  password: yamlPw-55\n  list:\n    - cll_admin\n  debug: true\n")
    put("Application/Common/Conf/index.html", "<p>cll_admin</p>")
    put(".env", "APP_SECRET=envSecret9\nREF_SECRET=${REF_SECRET}\nDEF_SECRET=${DEF_SECRET:-dfltPw_66}\nAPP_DEBUG=true\n")
    sql = "$sql = \"select id from user where password='\" . md5($pwd) . \"' and id=\" . $_GET['id'];"
    code = """<?php
class A {
  function q($pwd) {
    %s
    $dsn = 'mysql://root:urlPw123@db/x'; $go = "u:dsnPw456@tcp(db:3306)/x";
    $k = '%s'; $k2 = '%s'; $blob = 'Zm9vYmFyMTIzNDU2Nzg5MGFiY2RlZg';
    $password = 's3cr3tInline'; $h = '10.20.30.40'; $w = 'heimdall'; $heimdall = 1;
    mysql_connect('db', 'root', 'connPw77'); $r->connect(C('REDIS_HOST'));
    // 密码：zh_Pw8888
    // 邮箱授权 qwmzkdjrtbxnplvc 短信 667788990
    log("使用 Db#Pass-9x1 登录"); $label = array('password' => '密码');
  }
}
$pem = "%s";
""" % (sql, aws, ali, pem)
    put("Application/Admin/A.php", code)
    gbk = "<?php\n// 中文注释\n$title = '后台';\n$password = 'gbkPw_123';\n".encode("gbk")
    put("Application/Admin/Gbk.php", gbk)
    crlf = b"<?php\r\n$a = 1;\r\n$token = 'Tk_crlf_88';\r\n"
    put("Application/Admin/Crlf.php", crlf)
    put("Application/Admin/Plain.php", "<?php\necho 1;\n")
    put("deploy.yml", "password: ${PW:-dfltPw_66}\n")
    put("Application/Admin/Del.php", "<?php\necho 2;\n")
    put("Application/Runtime/common~runtime.php", "<?php $p='runtimePw7';")
    put(".idea/dataSources.xml", "<user>idea_user</user>")
    put("sub/.git", "gitdir: ../HIST_only_9")
    put("Public/a.png", b"\x89PNG\0\0Db#Pass-9x1")
    put("server.pem", pem)
    git = shutil.which("git")
    if git:
        put("old.php", "<?php $p='HIST_only_9';")
        base = [git, "-c", "user.name=t", "-c", "user.email=t@localhost", "-c", "commit.gpgsign=false"]
        for args in (["init", "-q"], ["add", "old.php"], ["commit", "-q", "-m", "HIST_only_9"], ["rm", "-q", "old.php"],
                     ["commit", "-q", "-m", "rm"]):
            subprocess.run(base + args, cwd=src, check=True, stdout=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW)

    def snapshot():
        return {os.path.join(d, f): read_bytes(os.path.join(d, f)) for d, _, fs in os.walk(src) for f in fs}
    try:
        before = snapshot()
        r = export(src, dst)
        ok("源项目未被改动", snapshot() == before)
        blob = b"\n".join(p.encode() + read_bytes(p) for d, _, fs in os.walk(dst) if ".git" not in d.split(os.sep)
                          for p in (os.path.join(d, f) for f in fs))
        found = [x for x in leaks + ["gbkPw_123", "Tk_crlf_88"] if x.encode() in blob and x != "heimdall"]
        ok("所有机密均不在副本中 %s" % found, not found)
        a, c = get(dst, "Application/Admin/A.php").decode(), get(dst, "Application/Common/Conf/PRO.php").decode()
        ok("弱口令只替换字面量", "'heimdall'" not in a + c and "$heimdall = 1" in a)
        ok("SQL 拼接保留", sql in a)
        ok("键名与安全相关配置保留", "'DB_PWD'  =>" in c and "'htmlspecialchars'" in c and "3306" in c and "'mysql'" in c)
        ok("读取配置的键名保留", "C('REDIS_HOST')" in a and "'密码'" in a)
        e = get(dst, ".env").decode()
        ok("环境变量引用保留，默认值不保留", "REF_SECRET=${REF_SECRET}" in e and "dfltPw_66" not in e)
        ok("行数不变", a.count("\n") == code.count("\n") and c.count("\n") == conf.count("\n"))
        ok("无 .git / Runtime / .idea / 证书 / 图片", not any(
            os.path.exists(os.path.join(dst, *x.split("/"))) for x in (
                "sub/.git", "Application/Runtime", ".idea", "server.pem", "Public/a.png",
                "Application/Common/Conf/index.html")))
        t = Sanitizer(local_key())
        ok("同值同占位符", t.token("Db#Pass-9x1", "PWD") in a and t.token("Db#Pass-9x1", "PWD") in c)
        with open(state_path(dst), "rb") as f:
            st = f.read()
        ok("状态文件不含原值", not any(x.encode() in st for x in leaks))
        if git and r["git"]:
            n = subprocess.run([git, "rev-list", "--all", "--count"], cwd=dst, stdout=subprocess.PIPE,
                               creationflags=CREATE_NO_WINDOW).stdout.strip()
            hist = subprocess.run([git, "log", "-p", "--all"], cwd=dst, stdout=subprocess.PIPE,
                                  creationflags=CREATE_NO_WINDOW).stdout
            ok("副本只有一个基线提交且无历史", n == b"1" and b"HIST_only_9" not in hist)
        else:
            print("SKIP 副本 git 基线（没有 git）")

        ok("无改动时计划为空", plan(dst)[1] == [])
        edit("Application/Admin/A.php", b"class A {", b"class B {")
        edit("Application/Admin/Gbk.php", "后台".encode("gbk"), "前台".encode("gbk"))
        edit("Application/Admin/Crlf.php", b"$a = 1;", b"$a = 2;")
        tok = TOKEN_RE_B.search(get(dst, "Application/Common/Conf/PRO.php")).group()
        edit("Application/Admin/Plain.php", b"echo 1;", b"echo '" + tok + b"';")
        with open(os.path.join(dst, "New.php"), "wb") as f:
            f.write(b"<?php\n")
        os.makedirs(os.path.join(dst, "Application", "Runtime"))
        with open(os.path.join(dst, "Application", "Runtime", "x.php"), "wb") as f:
            f.write(b"x")
        os.remove(os.path.join(dst, "Application", "Admin", "Del.php"))
        ok("有未写回改动时拒绝覆盖", raises(lambda: export(src, dst), "尚未写回"))
        state, ch = plan(dst)
        by = {x.rel: x for x in ch}
        ok("改动识别", {k: v.kind for k, v in by.items()} == {
            "Application/Admin/A.php": "修改", "Application/Admin/Gbk.php": "修改", "Application/Admin/Crlf.php": "修改",
            "Application/Admin/Plain.php": "修改", "New.php": "新增", "Application/Admin/Del.php": "删除"})
        ok("跨文件搬运机密被拒绝", "不属于本文件" in by["Application/Admin/Plain.php"].error)
        ok("删除需要点名", by["Application/Admin/Del.php"].note != "")
        ok("比对内容不含原值", not any(x in y.diff() for y in ch for x in leaks))
        done, failed, backup = apply_changes(state, [x for x in ch if not x.error and not x.note])
        ok("写回成功", len(done) == 4 and not failed)
        ok("密钥还原且改动生效", get(src, "Application/Admin/A.php").decode() == code.replace("class A {", "class B {"))
        ok("GBK 与 CRLF 逐字节保留", get(src, "Application/Admin/Gbk.php") == gbk.replace("后台".encode("gbk"), "前台".encode("gbk"))
           and get(src, "Application/Admin/Crlf.php") == crlf.replace(b"= 1;", b"= 2;"))
        ok("备份了原文件", get(backup, "Application/Admin/A.php").decode() == code)
        ok("未点名的删除不执行", os.path.exists(os.path.join(src, "Application", "Admin", "Del.php")))
        ok("写回后只剩未处理的改动", len(plan(dst)[1]) == 2)

        export(src, dst, discard=True)
        put("Application/Admin/Plain.php", "<?php\necho 3;\n")
        edit("Application/Admin/Plain.php", b"echo 1;", b"echo 9;")
        edit("Application/Admin/Gbk.php", get(dst, "Application/Admin/Gbk.php"),
             get(dst, "Application/Admin/Gbk.php").decode("gbk").encode("utf-8"))
        tok = TOKEN_RE_B.search(get(dst, "Application/Admin/Crlf.php")).group()
        edit("Application/Admin/Crlf.php", b"$a = 2;", b"echo '" + tok + b"';")
        by = {x.rel: x for x in plan(dst)[1]}
        ok("原文件已变化时拒绝", "被改过" in by["Application/Admin/Plain.php"].error)
        ok("GBK 被转码时拒绝", "编码" in by["Application/Admin/Gbk.php"].error)
        ok("机密被多次引用时提示", "增加" in by["Application/Admin/Crlf.php"].note)

        ok("副本不能放在源项目内", raises(lambda: export(src, os.path.join(src, "x")), "互相包含"))
        other = os.path.join(root, "other")
        os.makedirs(other)
        with open(os.path.join(other, "keep.txt"), "w") as f:
            f.write("x")
        ok("不覆盖无关目录", raises(lambda: export(src, other), "非空") and os.path.exists(os.path.join(other, "keep.txt")))
        real = Sanitizer.clean
        try:  # 模拟规则漏处理，确认独立复查会拦下
            Sanitizer.clean = lambda self, text, *x: (text, {}, {})
            target = os.path.join(root, "safe", "bad")
            ok("复查发现残留时整体作废", raises(lambda: export(src, target), "残留") and not os.path.exists(target)
               and os.listdir(os.path.dirname(target)) == ["cll"])
        finally:
            Sanitizer.clean = real
        try:
            os.symlink(os.path.join(root, "other"), os.path.join(src, "link"), target_is_directory=True)
        except OSError:
            print("SKIP 链接（无权限创建）")
        else:
            r = export(src, dst, discard=True)
            ok("不跟随链接", ("link", "链接") in r["skipped"] and not os.path.exists(os.path.join(dst, "link")))
            os.makedirs(os.path.join(dst, "link"))
            with open(os.path.join(dst, "link", "evil.php"), "w") as f:
                f.write("x")
            ok("不经链接写到项目外", plan(dst)[1][0].error != "")
    finally:
        rmtree(root)
    print("全部通过" if not fails else "失败 %d 项" % len(fails))
    return 1 if fails else 0


def main():
    args = sys.argv[1:]
    for s in (sys.stdout, sys.stderr):
        if s is not None and hasattr(s, "reconfigure"):
            s.reconfigure(errors="replace")
    if "--selftest" in args:
        sys.exit(selftest())
    if args:
        sys.exit(cli(args))
    try:
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    import tkinter as tk
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
