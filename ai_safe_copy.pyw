#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AiSafeCopy —— 给 AI 分析 / 重构用的「脱敏代码副本」生成与写回工具。

用法：
  双击运行（GUI）                 ai_safe_copy.pyw
  生成安全副本                    python ai_safe_copy.pyw --export 源项目 [副本目录] [--strict a,b] [--exclude c,d] [--discard]
  查看 AI 在副本里的改动          python ai_safe_copy.pyw --changes 副本目录
  还原密钥并写回源项目            python ai_safe_copy.pyw --apply 副本目录 [--only 路径1,路径2]
  设置敏感词（每行一个，- 为标准输入） python ai_safe_copy.pyw --set-words 清单.txt
  自测（只用临时目录）            python ai_safe_copy.pyw --selftest
  目录可以是服务器位置：ssh://账号@IP:端口/目录（~ 开头表示家目录），源项目和副本须在同一台服务器

原理：
  1. 源项目只读。.git / .svn / Runtime / .idea / 证书 / 日志 / 二进制等一律不进副本，历史提交因此完全不可见；
  2. Conf 等配置目录「严格脱敏」：保留键名和结构，字符串值、含字母数字的注释、长数字全部换成占位符；
     其他代码按规则识别密码、密钥、令牌、连接串、IP 等，并把配置里出现过的密码在全项目范围内一并替换；
  3. 占位符 = 本机密钥对原值做 HMAC，同一个值占位符相同，无法反推；原值不落盘。行号与原文件一致；
  4. 副本先在临时目录生成并复查，发现残留就整体作废，通过后才改名为正式目录，并建一个全新的单提交 git 基线；
  5. 写回时在本机重新扫描源项目得到「占位符 -> 原值」，还原后写入；占位符跨文件出现、原文件已变化等情况一律拒绝。
  6. 自定义敏感词只存本机，出现在任何位置都强制替换；
  7. 服务器目录：把本脚本经 ssh 标准输入交给服务器的 python3（3.6+）在内存中运行，不安装任何文件。
     脱敏、还原、写回都在服务器上完成，传回本机的只有统计和脱敏后的比对，原值不离开服务器；
  8. 界面走完整流程，源码和脱敏目录都在服务器上：按其仓库和分支克隆源码 → 脱敏 → 写回并提交、合并、推送 → 更新本地。
     不强推、不切换分支、不丢弃修改；冲突停在合并状态，由人处理。

本机只依赖 Python 3.10+ 标准库；在服务器上运行的部分须兼容 3.6。只做脱敏时没有 git 也能用。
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
import posixpath
import queue
import re
import secrets
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

APP_TITLE = "AI 安全副本"
DEFAULT_ORIGIN, DEFAULT_SAFE = "/srv/code-origin", "/srv/code-safe"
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

# 第三方库：只查固定格式的密钥和已知密码
THIRD = ("vendor", "vendors", "bower_components", "third_party", "third-party", "thirdparty", "3rdparty", "site-packages",
         "thinkphp", "smarty", "phpexcel", "phpqrcode", "phpmailer", "*libs/swoole/*", "ueditor", "kindeditor", "ckeditor",
         "tinymce", "layui", "jquery*", "bootstrap*", "echarts*", "highcharts*", "*pdf/web/*", "*pdf/build/*",
         "pdf.js", "pdf.worker.js", "composer.lock", "installed.json", "installed.php", "package-lock.json",
         "npm-shrinkwrap.json", "yarn.lock", "pnpm-lock.yaml", "go.sum", "poetry.lock", "gemfile.lock", "cargo.lock")
SCOPES = (("all", "全项目（第三方库除外）"), ("conf", "仅 Conf 目录"))
# 全项目脱敏时可选的文件类型；没列出的扩展名都归「其他」
TYPES = (("php", ".php", ("php", "inc", "phtml")), ("go", ".go", ("go",)), ("java", ".java", ("java",)), ("py", ".py", ("py",)),
         ("js", ".js", ("js", "mjs", "cjs", "jsx")), ("ts", ".ts", ("ts", "tsx")), ("vue", ".vue", ("vue",)),
         ("html", ".html", ("html", "htm")), ("json", ".json", ("json",)), ("other", "其他", ()))
ALL_TYPES = tuple(t[0] for t in TYPES)
TYPE_OF = {e: t[0] for t in TYPES for e in t[2]}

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
    if not os.path.isdir(base):
        os.makedirs(base, exist_ok=True)
        os.chmod(base, 0o700)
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
        json.dump(obj, f)  # 保持 ASCII 转义：服务器上可能有非 UTF-8 文件名
    os.replace(tmp, path)


def load_state(dst):
    try:
        with open(state_path(dst), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


FLOW_KEYS = ("local", "url", "branch", "src", "dst", "strict", "exclude")


def flows_path():
    return os.path.join(home_dir(), "flows.json")


def load_flows():
    """项目流程记录：本地目录 → 源码目录 → 脱敏目录。不含任何凭证。"""
    try:
        with open(flows_path(), encoding="utf-8") as f:
            return [x for x in json.load(f) if isinstance(x, dict) and set(FLOW_KEYS) <= set(x)]
    except (OSError, ValueError, TypeError):
        return []


def save_flow(rec):
    rec = dict(rec, time=int(datetime.datetime.now().timestamp()))
    write_json(flows_path(), [rec] + [x for x in load_flows() if norm(x["local"]) != norm(rec["local"])])


def remove_record(rec):
    """只移除本机记录，不动任何项目文件。"""
    write_json(flows_path(), [x for x in load_flows() if norm(x["local"]) != norm(rec["local"])])


def list_records():
    """[(显示名, 记录)]，最近使用的在前；源码和脱敏目录都须在服务器上。"""
    recs = [x for x in load_flows() if x["local"] and is_remote(x["src"]) and is_remote(x["dst"])]
    recs.sort(key=lambda x: x.get("time", 0), reverse=True)
    names = [base_name(x["local"]) for x in recs]
    return [(n if names.count(n) == 1 else "%s（%s）" % (n, x["local"]), x) for n, x in zip(names, recs)]


def settings_path():
    return os.path.join(home_dir(), "settings.json")


def load_settings():
    """全局目录：{"server": (账号, IP, 端口), "origin": 原始代码目录, "safe": 安全副本目录}；未设置返回 None。"""
    try:
        with open(settings_path(), encoding="utf-8") as f:
            x = json.load(f)
        (server, origin), (other, safe) = parse_loc(x["origin"]), parse_loc(x["safe"])
        return {"server": server, "origin": origin, "safe": safe} if server == other else None
    except (OSError, ValueError, TypeError, KeyError, AttributeError, ToolError):
        return None


def save_settings(server, origin, safe):
    dirs = []
    for name, path in (("原始代码目录", origin), ("安全副本目录", safe)):
        path = "/" + posixpath.normpath(path.strip()).strip("/") if path.strip()[:1] == "/" else ""
        if path in ("", "/"):
            raise ToolError("%s须是以 / 开头的服务器目录，且不能是根目录" % name)
        dirs.append(format_loc(server, path))
        parse_loc(dirs[-1])
    if overlap(*dirs):
        raise ToolError("两个目录不能相同或互相包含")
    write_json(settings_path(), {"origin": dirs[0], "safe": dirs[1]})


def overlap(a, b):
    """两个服务器目录相同或互相包含。"""
    (sa, pa), (sb, pb) = parse_loc(a), parse_loc(b)
    pa, pb = pa.rstrip("/") + "/", pb.rstrip("/") + "/"
    return sa[1] == sb[1] and (pa.startswith(pb) or pb.startswith(pa))


def project_dir(settings, key, name):
    """全局目录下的项目目录，只允许一级名称。"""
    name = name.strip()
    if name in ("", ".", "..") or re.search(r"[/\\\0-\x1f]", name):
        raise ToolError("目录名称不能为空，也不能包含斜杠")
    return format_loc(settings["server"], settings[key].rstrip("/") + "/" + name)


def create_project(settings, info, src_name, dst_name):
    """按全局目录建立项目记录；不连接服务器。"""
    rec = {"local": info["local"], "url": info["url"], "branch": info["branch"], "strict": [], "exclude": [],
           "src": project_dir(settings, "origin", src_name), "dst": project_dir(settings, "safe", dst_name)}
    for name, x in list_records():
        if norm(x["local"]) == norm(rec["local"]):
            raise ToolError("该本地目录已有项目「%s」" % name)
        for new in (rec["src"], rec["dst"]):
            if overlap(new, x["src"]) or overlap(new, x["dst"]):
                raise ToolError("目录 %s 已用于项目「%s」" % (parse_loc(new)[1], name))
    save_flow(rec)
    return rec


def base_name(path):
    return re.split(r"[/\\]", path.rstrip("/\\"))[-1].strip("~") or "project"


# ---------------------------------------------------------------- 自定义敏感词

def dpapi(data, protect):
    """Windows DPAPI：密文只有当前 Windows 用户能解开。"""
    import ctypes
    from ctypes import wintypes

    class Blob(ctypes.Structure):
        _fields_ = [("size", wintypes.DWORD), ("ptr", ctypes.POINTER(ctypes.c_char))]
    buf = ctypes.create_string_buffer(data, len(data))
    src, out = Blob(len(data), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char))), Blob()
    dll = ctypes.windll.crypt32
    func = dll.CryptProtectData if protect else dll.CryptUnprotectData
    func.argtypes = [ctypes.POINTER(Blob), ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
                     wintypes.DWORD, ctypes.POINTER(Blob)]
    func.restype = wintypes.BOOL
    if not func(ctypes.byref(src), None, None, None, None, 1, ctypes.byref(out)):  # 1 = 不弹界面
        raise ToolError("敏感词清单%s失败" % ("加密" if protect else "解密"))
    try:
        return ctypes.string_at(out.ptr, out.size)
    finally:
        free = ctypes.windll.kernel32.LocalFree
        free.argtypes, free.restype = [ctypes.c_void_p], ctypes.c_void_p
        free(ctypes.cast(out.ptr, ctypes.c_void_p))


def words_path():
    return os.path.join(home_dir(), "words.dat")


def check_words(lines):
    """去空去重；太短的词会把代码换得面目全非，直接拒绝。报错只给行号。"""
    out = []
    for i, w in enumerate(lines, 1):
        w = w.strip()
        if not w or w in out:
            continue
        if len(w) < (3 if all(c < "\x80" for c in w) else 2) or len(w) > 500:
            raise ToolError("第 %d 行长度不合适（英文数字至少 3 个字符，中文至少 2 个）" % i)
        out.append(w)
    if len(out) > 500:
        raise ToolError("敏感词最多 500 个")
    return out


def load_words():
    try:
        data = read_bytes(words_path())
    except FileNotFoundError:
        return []
    except OSError:
        raise ToolError("无法读取敏感词清单")
    try:
        return check_words(json.loads((dpapi(data, False) if os.name == "nt" else data).decode("utf-8")))
    except ValueError:
        raise ToolError("敏感词清单已损坏：%s" % words_path())


def save_words(lines):
    words = check_words(lines)
    data = json.dumps(words).encode("utf-8")
    tmp = words_path() + ".tmp"
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_BINARY", 0), 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(dpapi(data, True) if os.name == "nt" else data)
    os.replace(tmp, words_path())
    return words


def word_hash(key, w):
    return digest(key, b"word:" + w.encode("utf-8", "surrogatepass"))[:24]


def default_dst(src):
    name = os.path.basename(os.path.abspath(src).rstrip("\\/")) or "project"
    return os.path.join(os.path.expanduser("~"), "AiSafe", name)


def split_names(text):
    return [x.strip().replace("\\", "/").strip("/") for x in re.split(r"[,，;；\n]", text or "") if x.strip()]


# ---------------------------------------------------------------- 文件遍历

def split_skipped(skipped):
    """按规则排除的和图片等二进制只计数；文件过大、无法读取、代码文件读成二进制等异常才列出。返回 (要列出的, 只计数的个数)。"""
    shown = sorted((rel, why) for rel, why in skipped
                   if why != "排除" and (why != "二进制" or ext_of(rel) in TYPE_OF))
    return shown, len(skipped) - len(shown)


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
RE_PUBLIC_KEY = re.compile(r"MI(?:GfMA0GCSq|IBI[jD]ANBg|ICI[jD]ANBg)")
RE_IDNO = re.compile(r"(?<![0-9A-Za-z_.])(?P<v>[1-9]\d{5}(?:19|20)\d\d(?:0[1-9]|1[0-2])(?:0[1-9]|[12]\d|3[01])\d{3}[\dXx])(?![0-9A-Za-z_])")
RE_CARD = re.compile(r"(?<![0-9A-Za-z_.])"
                     r"(?P<v>(?:6[02]|4\d|5[1-5]|3[57]|9[58])(?:\d{14,17}|\d\d(?: \d{4}){3}(?: \d{1,3})?))(?![0-9A-Za-z_])")
RE_PHONE = re.compile(r"(?<![0-9A-Za-z_.])(?:\+?86[ \-]?)?(?P<v>1[3-9]\d(?:\d{8}|[ \-]\d{4}[ \-]\d{4}))(?!\.?\d|[A-Za-z_])")
# 密码所在行的行尾注释，常留有旧密码
RE_TAIL = re.compile(r"[ \t;,)\]}]*(?://|#|/\*)(?P<c>[^\r\n]{1,300})")
RE_TAIL_WORD = re.compile(r"(?<![!-~])(?=[^\s]*\d)(?=[^\s]*[A-Za-z])(?P<v>[A-Za-z0-9!@#$%^&*_+.\-]{6,60})(?![!-~])")
RE_IP = re.compile(r"(?<![\d.])(?<![A-Za-z]/)(?P<v>(?:(?:25[0-5]|2[0-4]\d|1?\d?\d)\.){3}(?:25[0-5]|2[0-4]\d|1?\d?\d))(?![\d.])")

BENIGN = {"required", "string", "text", "varchar", "char", "null", "nullable", "true", "false", "none", "int",
          "integer", "number", "hidden", "input", "md5", "sha1", "sha256", "get", "post", "header", "utf8", "utf8mb4",
          "utf-8", "gbk", "localhost", "127.0.0.1", "mysql", "mysqli", "pdo", "redis", "file", "on", "off", "yes", "no",
          "include", "same-origin", "omit"}


COMMON = {"master", "slave", "default", "public", "private", "common", "system", "server", "client", "account", "username",
          "access", "refresh", "session", "cookie", "production", "development", "testing", "release", "online"}

ENV_REF = re.compile(r"\$\{[\w.]+\}|\$\([^)]*\)|%\w+%")  # ${X:-默认值} 不算，默认值可能就是密码
# 引号从上一个字符串的结尾算起时，取到的是中间的拼接代码：' . $token . '、' .$row['、' + token + '
GLUE = re.compile(
    r"\s*[.+]\s*\$[A-Za-z_]\w*(?:(?:->|::)\$?\w+|\[[^\]]*\]?|\([^)]*\)?)*\s*(?:[.+,;)?].*)?|"
    r"\s+[.+]\s+[A-Za-z_\\(].*|"
    r"\s*[.+]\s*[A-Za-z_\\][\w.\\]*(?:\([^)]*\)?|\[[^\]]*\]?)*\s*(?:[.+]\s*|(?<=[(\[]))")
DUMMY = re.compile(r"[*xX.#?\-]{3,}|</?[A-Za-z][^>]*>?|-----BEGIN [A-Z ]+-----(?:\\[rn])*")  # 打码示例、「密码：」后面的 HTML 标签、单独的密钥头
TIME_NAME = re.compile(r"(?:expires?|expiry|expiration|time_?out|ttl|life_?time|interval|duration|seconds?)(?:_?(?:time|in|at))?$", re.I)
CLASS_NAME = re.compile(r"(?:class(?:_?name)?|engine|handler|driver|adapter|provider|controller|module|"
                        r"(?:^|_)(?:type|mode|method|index))$", re.I)
CLASS_VALUE = re.compile(r"\\{0,2}[A-Za-z_]\w{0,60}(?:\\{1,2}\w{1,60}){0,8}")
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
    if re.search(r"['\"]\s*[.+]|[.+]\s*['\"]", s) or GLUE.fullmatch(v) or DUMMY.fullmatch(s):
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


def is_time(name, v):
    """过期时间之类的数字，不是密码。"""
    return bool(re.fullmatch(r"\d{1,9}(?:\.\d+)?\s*(?:ms|[smhd])?", v.strip().strip("'\"")) and TIME_NAME.search(name))


def is_class(name, v):
    v = v.strip().strip("'\"")
    return bool(CLASS_NAME.search(name) and CLASS_VALUE.fullmatch(v) and not random_like(v))


def luhn(v):
    n = [int(c) for c in re.sub(r"\D", "", v)][::-1]
    return len(set(n)) > 2 and sum(n[::2] + [x * 2 - 9 * (x > 4) for x in n[1::2]]) % 10 == 0


def idno_ok(v):
    n = sum(int(c) * (2 ** (17 - i) % 11) for i, c in enumerate(v[:17])) % 11
    return "10X98765432"[n] == v[17].upper()


def emitter(text):
    def emit(regex, kind, check=None):
        for m in regex.finditer(text):
            v = m.group("v")
            if not benign(v) and (check is None or check(v)) and \
                    not is_time(re.sub(r"\W+$", "", text[m.start():m.start("v")]), v):
                yield m.start("v"), m.end("v"), kind
    return emit


def find_fixed(text):
    """格式固定、几乎不会误报的密钥；第三方库只用这一组。"""
    emit = emitter(text)
    yield from emit(RE_KNOWN, "TOKEN")
    yield from emit(RE_PEM, "TOKEN", lambda v: re.search(r"[A-Za-z0-9+/]{24,}", v))  # 只有头尾、中间是拼接代码的不算
    yield from emit(RE_BARE_KEY, "TOKEN", lambda v: not RE_PUBLIC_KEY.match(v))


def find_tail(text):
    for regex in (RE_ASSIGN, RE_CALL):
        for m in regex.finditer(text):
            if benign(m.group("v")) and not TOKEN_RE.search(m.group("v")):
                continue
            t = RE_TAIL.match(text, m.end())
            if not t:
                continue
            for r in (RE_LITERAL, RE_TAIL_WORD):
                for x in r.finditer(t.group("c")):
                    v = x.group("v")
                    if len(v) >= 4 and not benign(v) and not re.search(r"\s|[\u4e00-\u9fff]", v):
                        yield t.start("c") + x.start("v"), t.start("c") + x.end("v"), "PWD"


def find_common(text, ext):
    """业务代码都适用的规则，产出 (起, 止, 类型)。"""
    emit = emitter(text)
    yield from emit(RE_IDNO, "IDNO", idno_ok)
    yield from emit(RE_CARD, "CARD", luhn)
    yield from emit(RE_PHONE, "PHONE")
    yield from find_tail(text)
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
    yield from find_fixed(text)
    for m in RE_ENTROPY.finditer(text):
        v = m.group("v")
        # 公钥、base64 字符表、网页资源校验值都是公开内容
        if random_like(v) and not benign(v) and not RE_PUBLIC_KEY.match(v) and not re.search(r"abcdefgh|0123456789", v, re.I) \
                and not re.search(r"\bintegrity\s*[=:]\s*$", text[max(0, m.start() - 20):m.start()], re.I):
            yield m.start("v"), m.end("v"), "TOKEN"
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


CRED_WORDS = re.compile(r"密码|口令|密钥|秘钥|授权码|账号|帐号|账户|帐户|用户名|旧|原来|以前|之前|改为|\b(?:old|user|account|root|admin|"
                        r"host|key)|" + SENS, re.I)
COMMENT_RISK = re.compile(
    r"['\"`=@\\<>|&$]|://|[A-Za-z0-9\-]\.[A-Za-z0-9]|/[A-Za-z]|[A-Za-z_]\w*[ \t]*[:：][ \t]*[!-~]|"
    r"[A-Za-z]\w*\d|\d[0-9_\-]*[A-Za-z]|\d{6}|[A-Za-z]{12}", re.A)


class Comments(object):
    """只保留纯说明文字；带取值、地址、代码或提到账号密码的注释整条替换。"""

    def __init__(self, text):
        self.text, self.end, self.hot = text, -1, False

    def spans(self, a, b, force=False):
        s = self.text[a:b]
        near = self.end >= 0 and re.fullmatch(r"[\s/#;*]*", self.text[self.end:a])
        self.hot = bool(CRED_WORDS.search(s) or (near and self.hot))  # 「密码」单独一行、取值在下一行
        self.end = b
        if re.search(r"[A-Za-z0-9]{3,}", s) and (force or self.hot or COMMENT_RISK.search(s)):
            yield a, b, "COMMENT"


def strict_code(text, ext):
    toks = tokenize(text, ext)
    key_end, key_name = -1, ""
    colon_key = ext not in ("php", "inc", "phtml")
    comments = Comments(text)
    for idx, (kind, a, b) in enumerate(toks):
        val = text[a:b]
        if kind == "com":
            line = text[max(text.rfind("\n", 0, a), text.rfind("\r", 0, a)) + 1:a]
            yield from comments.spans(a, b, bool(SENS_RE.search(line)))  # 密码项的行尾注释一律替换
        elif kind == "code":
            own = re.match(r"['\"]\s*\]?\s*(?:=>|=|:|,)\s*(-?\d[\d.]*)", val) if a == key_end else None
            timed = own and is_time(key_name, own.group(1))
            for m in re.finditer(r"(?<![\w.])\d{6,}(?![\w.])", val):
                if not (timed and m.start() == own.start(1)):
                    yield a + m.start(), a + m.end(), "NUM"
            if own and not timed and SENS_RE.search(key_name):
                yield a + own.start(1), a + own.end(1), "PWD"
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
            if not val.strip() or TOKEN_RE.search(val) or ENV_REF.fullmatch(val.strip()) or is_time(name, val):
                continue
            if SENS_RE.search(name) or re.search(r"auth$", name, re.I):  # REDIS_AUTH 也是密码
                yield a, b, "PWD"
            elif re.search(r"key$", name, re.I):
                yield a, b, "KEY"
            elif KEEP_KEYS.match(name) or val.strip().lower() in BENIGN or len(val.strip()) == 1 or is_class(name, val):
                continue
            else:
                yield a, b, "STR"


def strict_kv(text):
    comments = Comments(text)
    for m in re.finditer(r"[^\r\n]+", text):
        line, base = m.group(), m.start()
        s = line.strip()
        lead = base + len(line) - len(line.lstrip())
        end = lead + len(s)
        if not s or TOKEN_RE.search(s) or re.fullmatch(r"\[\[?[\w.\- ]+\]?\]|---|\.\.\.|[{}\[\]],?", s):
            continue
        if s[0] in "#;" or s.startswith("//"):
            yield from comments.spans(lead + 1, end)
            continue
        kv = re.match(r"(?:-\s+)?(?:export\s+)?(['\"]?)([\w.\-/]{1,120})\1\s*[=:](?:\s+|(?=\S)|$)(.*)$", s)
        if not kv:
            yield lead, end, "STR"
            continue
        val, name = kv.group(3).strip(), kv.group(2)
        if not val or ENV_REF.fullmatch(val.strip("'\"")) or val in ("|", ">", "|-", ">-", "{", "[") \
                or is_time(name, val):
            continue
        a = lead + kv.start(3)
        if SENS_RE.search(name) or re.search(r"auth$", name, re.I):  # REDIS_AUTH 也是密码
            yield a, end, "PWD"
        elif re.search(r"key$", name, re.I):
            yield a, end, "KEY"
        elif not (val.strip("'\"").lower() in BENIGN or KEEP_KEYS.match(name) or re.fullmatch(r"-?\d{1,5}", val)
                  or is_class(name, val)):
            yield a, end, "STR"


def can_strict(ext):
    return ext in CODE_EXT or ext in KV_EXT


# ---------------------------------------------------------------- 脱敏

def find_spans(text, ext, mode):
    """mode：strict 配置文件 / code 业务代码 / third 第三方库 / skip 不在脱敏范围内。"""
    if mode == "skip":
        return []
    spans = list(find_fixed(text) if mode == "third" else find_common(text, ext))
    if mode == "strict":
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

    def __init__(self, words=()):
        self.forms = []        # 自定义敏感词：[(写法, 所属词)]，任意位置强制替换
        self.hits = set()
        for w in words:
            forms = {w, json.dumps(w)[1:-1], json.dumps(w, ensure_ascii=False)[1:-1], w.replace("/", "\\/"),
                     w.replace("\\", "\\\\").replace("'", "\\'")}
            if len(w) >= 6:
                forms |= {urllib.parse.quote(w, safe=""), base64.b64encode(w.encode("utf-8", "replace")).decode()}
            for enc in ("utf-8", "gb18030"):  # 编码混乱、只能按 latin-1 读的文件
                forms.add(w.encode(enc, "replace").decode("latin-1"))
            self.forms += [(f, w) for f in sorted(forms)]
        self.anywhere = {}     # 足够独特：任意位置替换（前后不能紧挨字母数字）
        self.literal = set()   # 配置目录里的弱口令：只替换整个字符串字面量，数组键名除外

    def add(self, v, kind, mode):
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
        elif mode != "strict" or kind != "PWD" or v.lower() in COMMON:
            return
        elif re.fullmatch(r"[a-z]{10,}|[A-Z]{10,}|\d{8,}", v):
            self._any(v)  # 纯字母授权码、较长的纯数字密码：来自配置目录的密码项，来源可靠
        else:
            self.literal.add(v)

    def _any(self, v):
        if v not in self.anywhere:
            self.anywhere[v] = re.compile(r"(?<![A-Za-z0-9])" + re.escape(v) + r"(?![A-Za-z0-9])")

    def find_words(self, text):
        for form, w in self.forms:
            i = text.find(form)
            while i >= 0:
                self.hits.add(w)
                yield i, i + len(form), "WORD"
                i = text.find(form, i + len(form))

    def find(self, text, mode):
        yield from self.find_words(text)
        if mode == "skip":
            return
        for v, regex in self.anywhere.items():
            if v in text:
                for m in regex.finditer(text):
                    yield m.start(), m.end(), "PWD"
        if self.literal and mode != "third":
            for m in RE_LITERAL.finditer(text):
                if m.group("v") in self.literal and not re.match(r"\s*(?:\]|=>)", text[m.end():m.end() + 8]):
                    yield m.start("v"), m.end("v"), "PWD"


class Sanitizer(object):
    def __init__(self, key, words=()):
        self.key = key
        self.known = Known(words)

    def token(self, value, kind):
        return "__REDACTED_%s_%s__" % (kind, digest(self.key, value.encode("utf-8", "surrogatepass"))[:12])

    def mask(self, text):
        """遮住文件名里的敏感词。"""
        for a, b, _ in reversed(merge(self.known.find_words(text))):
            text = text[:a] + "***" + text[b:]
        return text

    def collect(self, text, ext, mode):
        """登记原值；返回规则是否有命中。"""
        spans = find_spans(text, ext, mode)
        for a, b, k in spans:
            for x, y in split_lines(text, a, b):
                self.known.add(text[x:y], k, mode)
        return bool(spans)

    def clean(self, text, ext, mode, hit=True):
        """返回 (脱敏文本, {占位符: 原值}, {类型: 次数})。hit=False 表示规则已确认无命中，只需查已知原值。"""
        mapping, counts = {}, {}
        if not hit and next(self.known.find(text, mode), None) is None:
            return text, mapping, counts
        for _ in range(6):
            spans = find_spans(text, ext, mode)
            tokens = [m.span() for m in TOKEN_RE.finditer(text)]
            spans += [s for s in self.known.find(text, mode) if not any(s[0] < e and s[1] > t for t, e in tokens)]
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

    def __init__(self, src, strict=(), exclude=(), cancel=None, progress=None, words=(), scope="all", types=ALL_TYPES):
        self.src = os.path.abspath(src)
        self.strict = tuple(strict)
        self.scope = scope
        self.types = set(types)
        self.exclude = EXCLUDE + tuple(exclude)
        self.cancel = cancel
        self.progress = progress or (lambda *a: None)
        self.key = local_key()
        self.words = list(words)
        self.san = Sanitizer(self.key, self.words)
        self.skipped = []
        self.files = []
        self._scan()

    def mode(self, rel):
        if match_any(rel, self.strict):  # 用户点名的优先，第三方库里的也算
            return "strict"
        third = match_any(rel, THIRD)
        if not third and match_any(rel, STRICT):
            return "strict"
        if self.scope == "conf" or TYPE_OF.get(ext_of(rel), "other") not in self.types:
            return "skip"
        return "third" if third else "code"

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
            if next(self.san.known.find_words(rel), None):
                self.skipped.append((rel, "路径含敏感词"))
                continue
            ext, mode = ext_of(rel), self.mode(rel)
            try:
                raw, why = self._load(path)
            except OSError:
                raw, why = None, "无法读取"
            if raw is not None:
                text, _ = decode(raw)
                if TOKEN_RE.search(text):
                    raw, why = None, "已含占位符"
                elif mode == "strict" and not can_strict(ext):
                    raw, why = None, "配置目录中无法解析的格式"
            if raw is None:
                self.skipped.append((rel, why))
                continue
            hit = self.san.collect(text, ext, mode)
            self.files.append((rel, path, ext, mode, hit, digest(self.key, raw)))

    def clean(self, rel, path, ext, mode, hit, seen):
        """返回 (原始字节, 脱敏字节, {占位符字节: 原值字节}, 统计)。"""
        raw = read_bytes(path)
        if digest(self.key, raw) != seen:
            raise ToolError("扫描期间文件被修改，请重试：%s" % rel)
        text, enc = decode(raw)
        out, mapping, counts = self.san.clean(text, ext, mode, hit)
        return raw, out.encode(enc), {t.encode(): v.encode(enc) for t, v in mapping.items()}, counts


# ---------------------------------------------------------------- 导出

GUIDE = """# 说明

这是脱敏后的代码副本，供代码分析与重构使用。

- `__REDACTED_类型_编号__` 是占位符，代表被隐藏的真实值；编号相同表示值相同。请把它当作有效配置值看待，**原样保留**，不要改写、拆分，也不要挪到其他文件。
- 已脱敏的配置文件只保留键名和结构。硬编码密钥属于已知问题，可以指出位置，不需要真实值。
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
        if rel not in meta or match_any(rel, proj.exclude) or next(proj.san.known.find_words(rel), None):
            bad.append("%s：不应出现的文件" % rel)
            continue
        text, _ = decode(read_bytes(path))
        blank = TOKEN_RE.sub(lambda m: " " * len(m.group()), text)
        for a, _, kind in find_spans(text, meta[rel][2], meta[rel][3]) + list(proj.san.known.find(blank, meta[rel][3])):
            bad.append("%s:%d：%s" % (rel, text.count("\n", 0, a) + 1, kind))
    return bad


def export(src, dst, strict=(), exclude=(), discard=False, cancel=None, progress=None, words=(), scope="all",
           types=ALL_TYPES):
    if scope not in dict(SCOPES):
        raise ToolError("脱敏范围不正确")
    if not types or set(types) - set(ALL_TYPES):
        raise ToolError("文件类型不正确")
    src, dst = os.path.abspath(os.path.expanduser(src)), os.path.abspath(os.path.expanduser(dst))
    check_paths(src, dst)
    if os.path.isdir(dst) and os.listdir(dst) and not discard:
        n = len(diff_copy(dst, load_state(dst)))
        if n:
            raise ToolError("副本里有 %d 个尚未写回的改动" % n)
    proj = Project(src, strict, exclude, cancel, progress, words, scope, types)
    if not proj.files:
        raise ToolError("没有可导出的文件")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    tmp = tempfile.mkdtemp(prefix=os.path.basename(dst) + ".building-", dir=os.path.dirname(dst))
    files, report, totals, prev = {}, [], {}, load_state(dst) or {}
    try:
        for i, item in enumerate(proj.files):
            check_cancel(cancel)
            proj.progress("脱敏", i + 1, len(proj.files))
            rel, is_strict = item[0], item[3] == "strict"
            raw, out, _, counts = proj.clean(*item)
            target = os.path.join(tmp, *rel.split("/"))
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target, "wb") as f:
                f.write(out)
            if os.name == "posix":
                shutil.copymode(item[1], target)
            files[rel] = [digest(proj.key, raw), digest(proj.key, out)]
            if counts or is_strict:
                report.append((rel, "严格脱敏" if is_strict else "脱敏", counts))
            for k, c in counts.items():
                totals[k] = totals.get(k, 0) + c
        proj.progress("复查", 0, 0)
        bad = verify_copy(tmp, proj)
        if bad:
            raise ToolError("复查发现残留，副本已作废：\n" + "\n".join(bad[:30]))
        with open(os.path.join(tmp, GUIDE_NAME), "w", encoding="utf-8", errors="replace", newline="\n") as f:
            f.write(GUIDE)
            f.writelines("- `%s`（%s）\n" % (proj.san.mask(rel), why) for rel, why in sorted(proj.skipped)[:300])
            if len(proj.skipped) > 300:
                f.write("- 其余 %d 项从略\n" % (len(proj.skipped) - 300))
        has_git = git_baseline(tmp)
        if os.name == "posix":
            shutil.copymode(src, tmp)  # mkdtemp 默认 0700，改为与源项目一致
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
                                     "scope": scope, "types": list(types),
                                     "time": int(datetime.datetime.now().timestamp()), "files": files,
                                     "words": [word_hash(proj.key, w) for w in proj.words],
                                     "written": prev.get("written", []) if prev.get("src") == src else []})
    finally:
        if os.path.isdir(tmp):
            rmtree(tmp)
    if old:
        rmtree(old)
    return {"dst": dst, "files": len(files), "report": report, "skipped": proj.skipped, "totals": totals, "git": has_git,
            "words": [len(proj.words), len(proj.san.known.hits)]}


# ---------------------------------------------------------------- 写回

def diff_copy(dst, state):
    """副本相对导出时的改动：[(相对路径, 新增/修改/删除)]。"""
    if not state:
        raise ToolError("没有这个副本的记录，请重新生成")
    if not os.path.isdir(dst):
        return []  # 副本已删除，不能当成删除了全部文件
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


def plan(dst, cancel=None, progress=None, words=()):
    """计算写回计划，不写任何文件。"""
    dst = os.path.abspath(os.path.expanduser(dst))
    state = load_state(dst)
    changes = [Change(*c) for c in diff_copy(dst, state)]
    if not changes:
        return state, []
    src = state["src"]
    if not os.path.isdir(src):
        raise ToolError("源项目目录不存在")
    key, used = local_key(), set(state.get("words", ()))
    # 只用生成副本时的那些词，之后新增的词不影响已有副本写回
    words = [w for w in words if word_hash(key, w) in used]
    lost = len(used) - len(words)
    proj = Project(src, state["strict"], state["exclude"], cancel, progress, words, state.get("scope", "all"),
                   state.get("types", ALL_TYPES))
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
                c.error = "生成副本时的敏感词有 %d 个不在当前清单中，请加回后重试" % lost if lost else \
                    "脱敏结果已变化，请重新生成副本"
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
        if enc and enc != "utf-8" and c.new and decode(c.new)[1] != enc and any(x > 127 for x in c.new):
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
                owner = os.stat(target if c.kind == "修改" else os.path.dirname(target))
                fd, tmp = tempfile.mkstemp(prefix=".aisafe-", dir=os.path.dirname(target))
                with os.fdopen(fd, "wb") as f:
                    f.write(c.data)
                if c.kind == "修改":
                    shutil.copymode(target, tmp)
                else:
                    os.chmod(tmp, 0o644)
                if os.name == "posix" and (owner.st_uid, owner.st_gid) != (os.stat(tmp).st_uid, os.stat(tmp).st_gid):
                    try:  # 服务器上常以 root 写回，保持文件原来的属主
                        os.chown(tmp, owner.st_uid, owner.st_gid)
                    except OSError:
                        raise ToolError("无法保持文件属主，请换用该文件的属主账号")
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
        state["written"] = sorted(set(state.get("written", ())) | set(done))  # 已写回、还没提交的文件
        write_json(state_path(dst), state)
    return done, failed, backup if os.path.isdir(backup) else ""


KIND_TEXT = {"PWD": "密码/密钥", "TOKEN": "令牌", "KEY": "密钥", "CRED": "账号密码", "HOST": "IP", "STR": "配置值",
             "COMMENT": "注释", "NUM": "长数字", "PHONE": "手机号", "CARD": "银行卡号", "IDNO": "身份证号", "WORD": "敏感词"}


def counts_text(counts):
    return "，".join("%s %d" % (KIND_TEXT[k], counts[k]) for k in KIND_TEXT if counts.get(k))


def words_text(r):
    return "；敏感词 %d 个，命中 %d 个" % tuple(r["words"]) if r["words"][0] else ""


def pending(dst):
    """副本里尚未写回的改动数。"""
    dst = os.path.abspath(os.path.expanduser(dst))
    state = load_state(dst)
    return len(diff_copy(dst, state)) if state and os.path.isdir(dst) and os.listdir(dst) else 0


def delete_copy(dst, seen):
    """删除副本目录。seen 是用户确认时看到的未写回改动数，之后又有变化就不删。副本记录保留，已写回未提交的文件仍可提交。"""
    dst = os.path.abspath(os.path.expanduser(dst))
    if not os.path.lexists(dst):
        raise ToolError("副本不存在")
    state = load_state(dst)
    if not state or os.path.islink(dst) or not os.path.isfile(os.path.join(dst, GUIDE_NAME)):
        raise ToolError("该目录不是本工具生成的副本，未删除")
    if len(diff_copy(dst, state)) != seen:
        raise ToolError("副本里的改动有变化，未删除，请重试")
    tmp = tempfile.mkdtemp(prefix=os.path.basename(dst) + ".deleting-", dir=os.path.dirname(dst))
    try:
        os.rename(dst, os.path.join(tmp, "copy"))  # 先整体移走，占用时不会只删掉一半
    except OSError:
        os.rmdir(tmp)
        raise ToolError("副本目录正被占用或没有权限，未删除")
    try:
        rmtree(tmp)
    except OSError:
        raise ToolError("副本已移走，但有文件无法删除，请手动删除：" + tmp)


def internal_error(e):
    """未预料的异常：只报类型和位置，不带可能含原值的内容。"""
    tb = e.__traceback__
    while tb and tb.tb_next:
        tb = tb.tb_next
    return "内部错误：%s（第 %s 行）" % (type(e).__name__, tb.tb_lineno if tb else "?")


# ---------------------------------------------------------------- git（源码目录和本地目录）

GIT_ERRORS = (
    (("would be overwritten by merge", "commit your changes or stash them"), "有未提交的修改与远端改动冲突，请先提交"),
    (("untracked working tree files would be overwritten",), "未跟踪的文件会被远端文件覆盖，请先移走"),
    (("Not possible to fast-forward", "Diverging branches"), "与远端已分叉（有未推送的提交），请先合并并推送"),
    (("not concluded your merge", "unmerged files"), "上次合并未完成，请先解决冲突并提交"),
    (("Authentication failed", "could not read Username", "could not read Password", "terminal prompts disabled",
      "error: 401"), "认证失败：这台机器上没有该仓库的 git 凭证，请先在上面手动拉取一次并保存凭证"),
    (("error: 403", "Permission denied"), "没有权限访问该仓库（或目录不可写）"),
    (("Repository not found", "does not appear to be a git repository"), "远端仓库不存在或地址错误"),
    (("Host key verification failed",), "git 服务器的主机指纹未确认，请先在这台机器上手动连接一次"),
    (("Could not resolve host",), "网络错误：无法解析 git 服务器域名"),
    (("[remote rejected]", "pre-receive hook declined", "protected branch"), "远端拒绝了推送（受保护分支或服务端钩子）"),
    (("[rejected]", "non-fast-forward", "fetch first"), "推送被拒绝：远端又有了新提交，请重试"),
    (("Failed to connect", "timed out", "Connection refused", "unable to access", "RPC failed", "early EOF"),
     "网络错误：无法连接 git 服务器或传输中断"),
    (("not found in upstream", "couldn't find remote ref"), "远端不存在该分支"),
    (("index.lock",), "仓库被其他 git 进程占用（或残留 index.lock）"),
    (("dubious ownership",), "仓库目录的属主不是当前账号（需配置 safe.directory）"),
    (("tell me who you are", "unable to auto-detect email", "empty ident"), "未配置提交者身份（git config user.name / user.email）"),
)
RE_GIT_URL = re.compile(r"^(?:(?:https?|ssh|git|file)://[^\s]+|[A-Za-z0-9_.\-]+@[A-Za-z0-9.\-]+:[^\s]+)$", re.I)
RE_BAD_REF = re.compile(r"[\x00-\x20\x7f~^:?*\[\\]|\.\.|@\{|//|^/|/$|\.$|\.lock$|^-")


def stop_tree(p):
    try:
        if os.name == "nt":
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW)
        else:
            os.killpg(p.pid, signal.SIGTERM)  # git clone 收到后会自行清理半成品目录
            try:
                p.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
    except OSError:
        pass


class Git(object):
    """在一个仓库里执行 git。只用 clone / fetch / merge / add / commit / push，不改写历史，不丢弃任何修改。"""

    def __init__(self, path, cancel=None, author=None):
        self.path, self.cancel = path, cancel
        self.env = {k: v for k, v in os.environ.items() if k not in (
            "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_PREFIX", "GIT_OBJECT_DIRECTORY")}
        self.env.update(GIT_TERMINAL_PROMPT="0", GCM_INTERACTIVE="never", LC_ALL="C", LANG="C", LANGUAGE="C",
                        GIT_EDITOR="true", GIT_PAGER="cat")
        for i, k in enumerate(("NAME", "EMAIL")):
            if author and author[i]:
                self.env["GIT_AUTHOR_" + k] = self.env["GIT_COMMITTER_" + k] = author[i]

    def run(self, *args, **kw):
        """返回 (退出码, 标准输出, 全部输出)。net=True 的网络操作可被停止。"""
        data, net = kw.get("data"), kw.get("net")
        if net:
            check_cancel(self.cancel)
        try:
            p = subprocess.Popen(("git", "-c", "core.quotepath=false") + args, cwd=self.path, env=self.env,
                                 stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=CREATE_NO_WINDOW,
                                 start_new_session=os.name == "posix")
        except FileNotFoundError:
            raise ToolError("没有安装 git（或目录不存在）")
        except OSError:
            raise ToolError("无法启动 git")
        end = time.monotonic() + (3600 if net else 600)
        while True:
            try:
                out, err = p.communicate(data, timeout=0.2)
                break
            except subprocess.TimeoutExpired:
                data = None
                late = time.monotonic() > end
                if late or (net and self.cancel is not None and self.cancel.is_set()):
                    stop_tree(p)
                    if late:
                        raise ToolError("git 执行超时，已终止")
                    raise Cancelled("已停止")
        out = out.decode("utf-8", "surrogateescape")
        return p.returncode, out, out + "\n" + err.decode("utf-8", "replace")

    def ask(self, *args):
        rc, out, _ = self.run(*args)
        return out.strip() if rc == 0 else ""

    def names(self, *args):
        rc, out, text = self.run(*args)
        if rc:
            raise ToolError(git_error(rc, text))
        return [x for x in out.split("\0") if x]

    def must(self, what, *args, **kw):
        rc, out, text = self.run(*args, **kw)
        if rc:
            raise ToolError("%s：%s" % (what, git_error(rc, text)))
        return out

    def count(self, spec):
        return int(self.ask("rev-list", "--count", spec) or 0)


def git_error(rc, text):
    for keys, msg in GIT_ERRORS:
        if any(k.lower() in text.lower() for k in keys):
            return msg
    return "git 退出码 %s" % rc


def clean_url(url):
    """去掉地址里的凭证：https 的用户名也可能就是令牌，一并去掉。"""
    return re.sub(r"^(https?://)[^/@\s]*@", r"\1", url.strip(), flags=re.I)


def same_url(a, b):
    def f(u):
        u = clean_url(u).rstrip("/")
        return u[:-4] if u.lower().endswith(".git") else u
    return f(a) == f(b)


def local_info(path):
    """读取本地项目的仓库地址、分支和提交者。"""
    if not os.path.isdir(path):
        raise ToolError("本地目录不存在")
    top = Git(path).ask("rev-parse", "--show-toplevel")
    if not top:
        raise ToolError("本地目录不是 git 仓库")
    g = Git(os.path.normpath(top))
    head = g.ask("symbolic-ref", "--short", "-q", "HEAD")
    if not head:
        raise ToolError("本地仓库不在任何分支上")
    remote, ref = g.ask("config", "branch.%s.remote" % head), g.ask("config", "branch.%s.merge" % head)
    if not remote or remote == "." or not ref.startswith("refs/heads/"):
        raise ToolError("本地分支 %s 没有对应的远端分支，请先推送一次" % head)
    url, branch = clean_url(g.ask("config", "remote.%s.url" % remote)), ref[len("refs/heads/"):]
    return {"local": g.path, "url": url, "branch": branch, "author": [g.ask("config", "user.name"), g.ask("config", "user.email")],
            "dirty": len(g.names("status", "--porcelain", "-z", "--untracked-files=no")), "ahead": g.count("@{u}..HEAD")}


def pull_local(path, cancel=None, progress=None):
    """本地目录拉取，只快进：不产生合并，也不动未提交的修改。"""
    g = Git(local_info(path)["local"], cancel)
    if progress:
        progress("拉取到本地", 0, 0)
    g.must("获取远端失败", "fetch", net=True)
    n = g.count("HEAD..@{u}")
    if n:
        g.must("更新本地失败", "merge", "--ff-only", "@{u}")
    return n


def open_source(path, url, branch, cancel=None, author=None):
    """确认源码目录就是该项目该分支的仓库；不会自动切换分支。"""
    g = Git(path, cancel, author)
    if not os.path.isdir(os.path.join(path, ".git")):
        raise ToolError("源码目录不是 git 仓库，请先拉取源码")
    head = g.ask("symbolic-ref", "--short", "-q", "HEAD")
    if not g.ask("rev-parse", "--git-dir"):
        rc, _, text = g.run("status", "--porcelain")
        raise ToolError("无法读取源码目录：" + git_error(rc, text))
    remote, ref = g.ask("config", "branch.%s.remote" % head), g.ask("config", "branch.%s.merge" % head)
    if not same_url(g.ask("config", "remote.%s.url" % (remote or "origin")), url):
        raise ToolError("源码目录是另一个仓库，请换一个目录")
    if ref != "refs/heads/" + branch:
        raise ToolError("源码目录的分支是 %s，本地是 %s，请换一个目录" % (head or "（无）", branch))
    return g


def sync_source(path, url, branch, cancel=None, progress=None):
    """没有源码就克隆，已有就快进到远端最新。"""
    progress = progress or (lambda *a: None)
    path = os.path.abspath(os.path.expanduser(path))
    if not RE_GIT_URL.match(url) or not branch or RE_BAD_REF.search(branch):
        raise ToolError("仓库地址或分支名不受支持")
    if not os.path.isdir(path) or not os.listdir(path):
        parent = os.path.dirname(path)
        try:
            os.makedirs(parent, exist_ok=True)
        except OSError as e:
            raise ToolError("无法创建目录：%s" % (e.strerror or "未知错误"))
        progress("克隆源码", 0, 0)
        g = Git(parent, cancel)
        g.must("克隆失败", "clone", "-q", "--branch", branch, "--", url, path, net=True)
        return {"src": path, "text": "已克隆"}
    g = open_source(path, url, branch, cancel)
    progress("更新源码", 0, 0)
    g.must("获取远端失败", "fetch", net=True)
    n = g.count("HEAD..@{u}")
    if n:
        g.must("更新源码失败", "merge", "--ff-only", "@{u}")
    return {"src": path, "text": "已更新 %d 个提交" % n if n else "已是最新"}


def apply_wanted(dst, want, words=(), cancel=None, progress=None, strict=False):
    """重新计算计划，只写用户看过的那一版。strict=True 时有一个不能写就全部不写。"""
    state, changes = plan(dst, cancel, progress, words)
    want = {x[0]: list(x[1:]) for x in want}
    picked = [c for c in changes if c.rel in want]
    for c in picked:
        if [c.kind, c.note, c.copy_hash] != want[c.rel] and not c.error:
            c.error = "副本在检查后又有变化，请重新检查"
    lost = [(rel, "改动已不存在，请重新检查") for rel in want if rel not in {c.rel for c in changes}]
    if strict:
        bad = [(c.rel, c.error) for c in picked if c.error] + lost
        if bad:
            raise ToolError("以下改动不能写回，未做任何修改：\n" + "\n".join("%s：%s" % x for x in bad[:20]))
    done, failed, backup = apply_changes(state, picked)
    return state, done, failed + lost, backup


def commit_push(dst, want, message, url, branch, author, words=(), cancel=None, progress=None):
    """写回选中的改动 → 提交 → 合并远端 → 推送。冲突时停在合并状态，等人处理后再次执行即可继续。"""
    step = progress or (lambda *a: None)
    dst = os.path.abspath(os.path.expanduser(dst))
    state = load_state(dst)
    if not state:
        raise ToolError("没有这个副本的记录，请重新生成")
    g = open_source(state["src"], url, branch, cancel, author)

    def conflicts():
        return sorted({x.split("\t", 1)[-1] for x in g.names("ls-files", "-u", "-z")})

    def result(text, files=()):
        return {"src": state["src"], "text": text, "conflicts": list(files)[:200], "done": done, "backup": backup}
    done, backup, notes = [], "", []
    if g.ask("rev-parse", "-q", "--verify", "MERGE_HEAD"):
        left = conflicts()
        if left:
            return result("合并冲突尚未解决", left)
        if "leftover conflict marker" in g.run("diff", "--cached", "--check")[1]:
            raise ToolError("合并结果里还有冲突标记，请处理后再试")
        g.must("完成合并失败", "commit", "--no-edit")
        notes.append("已完成合并")
    written = set(state.get("written", ()))
    if (want or written) and not message.strip():
        raise ToolError("请填写提交说明")
    other = set(g.names("diff", "--cached", "--name-only", "--no-renames", "-z")) - written
    if other:
        raise ToolError("源码目录里有其他已暂存的改动，请先处理")
    step("获取远端", 0, 0)
    g.must("获取远端失败，未做任何修改", "fetch", net=True)  # 先确认凭证和网络可用，再写源码
    if want:
        state, done, failed, backup = apply_wanted(dst, want, words, cancel, progress, True)
        if failed:
            raise ToolError("部分文件写入失败，未提交：\n" + "\n".join("%s：%s" % x for x in failed[:20]))
        written = set(state["written"])
    if written:
        step("提交", 0, 0)
        ignored = set()
        rc, out, _ = g.run("check-ignore", "-z", "--stdin", data="\0".join(sorted(written)).encode("utf-8", "surrogateescape"))
        if rc == 0:
            ignored = {x for x in out.split("\0") if x}
        tracked = set(g.names("ls-files", "-z"))
        paths = [x for x in sorted(written - ignored) if x in tracked or os.path.lexists(os.path.join(g.path, *x.split("/")))]
        for i in range(0, len(paths), 100):
            g.must("暂存失败", "--literal-pathspecs", "add", "-A", "--", *paths[i:i + 100])
        if g.names("diff", "--cached", "--name-only", "-z"):
            g.must("提交失败", "commit", "-q", "-F", "-", data=(message.strip() + "\n").encode("utf-8"))
            notes.append("已提交 %d 个文件" % len(paths))
        if ignored:
            notes.append("%d 个文件被 .gitignore 忽略，未提交" % len(ignored))
        state["written"] = []
        write_json(state_path(dst), state)
    head = "，".join(notes) + "；" if notes else ""
    merged = False
    for attempt in range(3):
        try:
            if attempt:
                g.must("获取远端失败", "fetch", net=True)
            if g.count("HEAD..@{u}"):
                step("合并远端", 0, 0)
                rc, _, text = g.run("merge", "--no-edit", "@{u}")
                if rc:
                    left = conflicts()
                    if left:
                        return result(head + "与远端改动冲突，尚未推送", left)
                    raise ToolError("合并远端失败：" + git_error(rc, text))
                merged = True
            n = g.count("@{u}..HEAD")
            if not n:
                return result(head + "没有需要推送的提交")
            step("推送", 0, 0)
            rc, _, text = g.run("push", g.ask("config", "branch.%s.remote" % g.ask("symbolic-ref", "--short", "HEAD")),
                                "HEAD:refs/heads/" + branch, net=True)
        except ToolError as e:
            raise type(e)(head + str(e))
        if rc == 0:
            return result(head + ("已合并远端更新，" if merged else "") + "已推送 %d 个提交" % n)
        if not any(k in text for k in ("fetch first", "non-fast-forward")):
            break
    raise ToolError(head + "推送失败：" + git_error(rc, text))


# ---------------------------------------------------------------- 服务器端（经 ssh 在远端内存中运行）

MARK = "\x1eASC "
MAX_DIFF = 400000


def clip(text):
    return text if len(text) <= MAX_DIFF else text[:MAX_DIFF] + "\n… 内容过长，其余未显示"


def list_dirs(path):
    path = os.path.abspath(os.path.expanduser(path))
    try:
        names = sorted(e.name for e in os.scandir(path) if e.is_dir())
    except OSError as e:
        raise ToolError("无法打开目录：%s" % (e.strerror or "未知错误"))
    return {"path": path, "dirs": names[:2000]}


def serve():
    """读一个请求，执行，逐行回报进度和结果。标准输入关闭 = 本机要求停止。"""
    req = json.loads(sys.stdin.buffer.readline().decode("ascii"))
    cancel, last = threading.Event(), [0.0]

    def send(obj):
        sys.stdout.write(MARK + json.dumps(obj) + "\n")
        sys.stdout.flush()

    def progress(stage, i, n):
        now = datetime.datetime.now().timestamp()
        if now - last[0] > 0.2 or i == n:
            last[0] = now
            send({"progress": [stage, i, n]})

    def watch():
        sys.stdin.buffer.read()
        cancel.set()
    threading.Thread(target=watch, daemon=True).start()
    try:
        op, words = req["op"], req.get("words", [])
        if op == "dirs":
            out = list_dirs(req["path"])
        elif op == "pending":
            out = pending(req["dst"])
        elif op == "delete":
            out = delete_copy(req["dst"], req["seen"])
        elif op == "export":
            out = export(req["src"], req["dst"], req["strict"], req["exclude"], req["discard"], cancel, progress, words, req["scope"],
                         req["types"])
        elif op == "sync":
            out = sync_source(req["src"], req["url"], req["branch"], cancel, progress)
        elif op == "commit":
            out = commit_push(req["dst"], req["changes"], req["message"], req["url"], req["branch"], req["author"],
                              words, cancel, progress)
        elif op == "plan":
            state, changes = plan(req["dst"], cancel, progress, words)
            out = {"src": state["src"], "dst": state["dst"], "changes": [
                [c.rel, c.kind, c.error, c.note, c.copy_hash, clip(c.diff())] for c in changes]}
        else:
            out = apply_wanted(req["dst"], req["changes"], words, cancel, progress)[1:]
        send({"ok": out})
    except BrokenPipeError:
        pass
    except ToolError as e:
        send({"error": str(e)})
    except Exception as e:
        send({"error": internal_error(e)})
    os._exit(0)  # watch 线程可能仍阻塞在读标准输入


# ---------------------------------------------------------------- 本机端：ssh

RE_HOST = re.compile(r"^[A-Za-z0-9.:][A-Za-z0-9.:\-]{0,252}$")
RE_USER = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\-]{0,31}\$?$")
RE_LOC = re.compile(r"^ssh://([^@/\s]+)@(\[[^\]/\s]+\]|[^/:\s]+)(?::(\d+))?(/.*)?$", re.I)
LEGACY_OPTS = ("-o", "HostKeyAlgorithms=+ssh-rsa", "-o", "PubkeyAcceptedKeyTypes=+ssh-rsa")
SSH_ERRORS = (
    (("REMOTE HOST IDENTIFICATION HAS CHANGED", "Host key verification failed"),
     "服务器主机指纹与本机记录不一致，请确认后在「SSH 免密登录管理」中清除旧指纹"),
    (("UNPROTECTED PRIVATE KEY FILE", "bad permissions", "Bad owner or permissions"),
     "本机 ~/.ssh 下的文件权限过宽，请在「SSH 免密登录管理」中检测该服务器以自动修复"),
    (("Permission denied",), "密钥登录被拒绝，请先在「SSH 免密登录管理」中配置免密"),
    (("no matching host key type",), "服务器 SSH 版本过旧，请在「SSH 免密登录管理」里勾选「兼容旧服务器」并配置免密"),
    (("Connection refused",), "连接被拒绝：端口不对，或服务器 sshd 没有运行"),
    (("timed out",), "连接超时：IP/端口不通，或被防火墙拦截"),
    (("Could not resolve hostname",), "无法解析主机名"),
    (("No route to host", "Network is unreachable"), "网络不可达"),
)
# 先校验版本再执行正文；-I 避免导入服务器当前目录里的同名模块
BOOT = ("import sys\nif sys.version_info<(3,6): sys.exit(97)\nb=sys.stdin.buffer\n"
        "exec(compile(b.read(int(b.readline())).decode(\"utf-8\"),\"ai_safe_copy\",\"exec\"),{\"__name__\":\"__asc_remote__\"})")
REMOTE_CMD = ("L=$(locale -a 2>/dev/null | grep -i -m1 'utf-*8'); [ -n \"$L\" ] && export LC_ALL=\"$L\"; "
              "for p in python3 python3.12 python3.11 python3.10 python3.9 python3.8 python3.7 python3.6; do "
              "if command -v $p >/dev/null 2>&1 && $p -c 'import sys; sys.exit(sys.version_info<(3,6))'; then "
              "exec $p -I -X utf8 -c '" + BOOT + "'; fi; done; exit 97")


def is_remote(loc):
    return (loc or "").strip().lower().startswith("ssh://")


def parse_loc(loc):
    """ssh://账号@IP:端口/目录 -> ((账号, IP, 端口), 服务器路径)"""
    m = RE_LOC.match(loc.strip())
    if not m:
        raise ToolError("服务器地址格式应为 ssh://账号@IP:端口/目录")
    user, ip, port, path = m.group(1), m.group(2).strip("[]"), int(m.group(3) or 22), m.group(4) or "/~"
    if not RE_USER.match(user) or not RE_HOST.match(ip) or not 1 <= port <= 65535 or re.search(r"[\0\r\n]", path):
        raise ToolError("服务器地址不合法")
    if path == "/~" or path.startswith("/~/"):
        path = path[1:]
    return (user, ip, port), path


def format_loc(server, path):
    user, ip, port = server
    return "ssh://%s@%s:%d%s" % (user, "[%s]" % ip if ":" in ip else ip, port, path if path[:1] == "/" else "/" + path)


def load_hosts():
    """只读使用「SSH 免密登录管理」的服务器记录：[((账号, IP, 端口), 显示名, 是否旧服务器)]"""
    path = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), "SshKeyManage", "hosts.json")
    try:
        with open(path, encoding="utf-8") as f:
            items = json.load(f).get("hosts") or {}
    except FileNotFoundError:
        return []
    except (OSError, ValueError, AttributeError):
        raise ToolError("读取服务器记录失败")
    out = []
    for key, h in items.items() if isinstance(items, dict) else ():
        try:
            server = str(h.get("user", "")), str(h.get("ip") or key), int(h.get("port", 22))
            name = " ".join(str(h.get("remark") or h.get("alias") or "").split())[:64]
        except (AttributeError, TypeError, ValueError):
            continue
        if RE_USER.match(server[0]) and RE_HOST.match(server[1]) and 1 <= server[2] <= 65535:
            text = "%s@%s:%d" % server
            out.append((server, "%s（%s）" % (name, text) if name and name != server[1] else text, h.get("legacy") is True))
    return sorted(out, key=lambda x: x[1].lower())


def ssh_argv(server):
    exe = None
    if os.name == "nt":
        exe = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "OpenSSH", "ssh.exe")
    if not exe or not os.path.isfile(exe):
        exe = shutil.which("ssh")
    if not exe:
        raise ToolError("找不到 ssh，请在「设置 → 系统 → 可选功能」安装 OpenSSH 客户端")
    legacy = any(s == server and old for s, _, old in load_hosts())
    key = os.path.join(os.path.expanduser("~"), ".ssh", "id_rsa_sshkm" if legacy else "id_ed25519_sshkm")
    return [exe, "-T", "-p", str(server[2]), "-i", key] + list(LEGACY_OPTS if legacy else ()) + [
        "-o", "IdentitiesOnly=yes", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10",
        "-o", "StrictHostKeyChecking=accept-new", "-o", "LogLevel=ERROR", "-o", "ServerAliveInterval=10",
        "-o", "ServerAliveCountMax=3", "%s@%s" % server[:2], REMOTE_CMD]


def remote_call(server, req, cancel=None, progress=None):
    script = read_bytes(os.path.abspath(__file__))
    if progress:
        progress("连接服务器", 0, 0)
    try:
        p = subprocess.Popen(ssh_argv(server), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             creationflags=CREATE_NO_WINDOW)
    except OSError:
        raise ToolError("无法启动 ssh")
    err, over = [], threading.Event()

    def feed():
        try:
            p.stdin.write(b"%d\n" % len(script) + script + json.dumps(req).encode("ascii") + b"\n")
            p.stdin.flush()
            while not over.wait(0.1):
                if cancel is not None and cancel.is_set():
                    break
            p.stdin.close()  # 服务器据此停止并清理临时目录
            if not over.wait(8):
                p.kill()
        except (OSError, ValueError):
            try:
                p.stdin.close()
            except (OSError, ValueError):
                pass
    drain = threading.Thread(target=lambda: err.append(p.stderr.read()), daemon=True)
    feeder = threading.Thread(target=feed, daemon=True)
    drain.start()
    feeder.start()
    result = None
    try:
        for line in p.stdout:
            line = line.decode("utf-8", "replace")
            i = line.find(MARK)  # 忽略登录脚本打印的内容
            if i < 0:
                continue
            msg = json.loads(line[i + len(MARK):])
            if "progress" in msg:
                if progress:
                    progress(*msg["progress"])
            else:
                result = msg
                break
    finally:
        over.set()
        try:
            code = p.wait(10)
        except subprocess.TimeoutExpired:
            p.kill()
            code = p.wait()
        drain.join(2)
        feeder.join(2)
        p.stdout.close()
    if result is None:
        if cancel is not None and cancel.is_set():
            raise Cancelled("已停止")
        if code == 97:
            raise ToolError("服务器上需要 Python 3.6 或更高版本（python3）")
        text = b"".join(err).decode("utf-8", "replace")
        for keys, msg in SSH_ERRORS:
            if any(k.lower() in text.lower() for k in keys):
                raise ToolError(msg)
        raise ToolError("服务器连接中断（退出码 %s）" % code)
    if "error" in result:
        raise ToolError(result["error"])
    return result["ok"]


# ---------------------------------------------------------------- 本机 / 服务器统一入口

class RemoteChange(object):
    """服务器返回的改动，只有脱敏后的比对，没有原值。"""

    def __init__(self, rel, kind, error, note, copy_hash, diff):
        self.rel, self.kind, self.error, self.note, self.copy_hash = rel, kind, error, note, copy_hash
        self.diff = lambda: diff


def any_default_dst(src):
    if not is_remote(src):
        return default_dst(src)
    server, path = parse_loc(src)
    return format_loc(server, "~/AiSafe/" + (path.rstrip("/").rsplit("/", 1)[-1].strip("~") or "project"))


def any_pending(dst):
    if not is_remote(dst):
        return pending(dst)
    server, path = parse_loc(dst)
    return remote_call(server, {"op": "pending", "dst": path})


def any_delete(dst, seen):
    if not is_remote(dst):
        return delete_copy(dst, seen)
    server, path = parse_loc(dst)
    return remote_call(server, {"op": "delete", "dst": path, "seen": seen})


def any_export(src, dst, strict=(), exclude=(), discard=False, cancel=None, progress=None, scope="all",
               types=ALL_TYPES):
    words = load_words()
    if not is_remote(src) and not is_remote(dst):
        return export(src, dst, strict, exclude, discard, cancel, progress, words, scope, types)
    if not (is_remote(src) and is_remote(dst)) or parse_loc(src)[0] != parse_loc(dst)[0]:
        raise ToolError("源项目和副本目录必须在同一台机器上")
    server, src_path = parse_loc(src)
    r = remote_call(server, {"op": "export", "src": src_path, "dst": parse_loc(dst)[1], "strict": list(strict),
                             "exclude": list(exclude), "discard": discard, "words": words, "scope": scope,
                             "types": list(types)}, cancel, progress)
    r["dst"] = format_loc(server, r["dst"])
    return r


def any_plan(dst, cancel=None, progress=None):
    if not is_remote(dst):
        return plan(dst, cancel, progress, load_words())
    server, path = parse_loc(dst)
    r = remote_call(server, {"op": "plan", "dst": path, "words": load_words()}, cancel, progress)
    return ({"src": format_loc(server, r["src"]), "dst": format_loc(server, r["dst"])},
            [RemoteChange(*c) for c in r["changes"]])


def any_apply(state, changes, progress=None):
    if not is_remote(state["dst"]):
        return apply_changes(state, changes)
    server, path = parse_loc(state["dst"])
    return remote_call(server, {"op": "apply", "dst": path, "words": load_words(), "changes": wanted(changes)}, None, progress)


def wanted(changes):
    return [[c.rel, c.kind, c.note, c.copy_hash] for c in changes]


def any_sync(src, info, cancel=None, progress=None):
    """按本地项目的仓库地址和分支，在源码目录克隆或更新。"""
    if not is_remote(src):
        return sync_source(src, info["url"], info["branch"], cancel, progress)
    server, path = parse_loc(src)
    r = remote_call(server, {"op": "sync", "src": path, "url": info["url"], "branch": info["branch"]}, cancel, progress)
    r["src"] = format_loc(server, r["src"])
    return r


def any_commit(dst, changes, message, info, cancel=None, progress=None):
    want = wanted(changes)
    if not is_remote(dst):
        return commit_push(dst, want, message, info["url"], info["branch"], info["author"], load_words(), cancel, progress)
    server, path = parse_loc(dst)
    r = remote_call(server, {"op": "commit", "dst": path, "changes": want, "message": message, "url": info["url"],
                             "branch": info["branch"], "author": info["author"], "words": load_words()}, cancel, progress)
    r["src"] = format_loc(server, r["src"])
    return r


def open_terminal(loc):
    """打开一个已进入该目录的终端，用来处理冲突。"""
    flags = getattr(subprocess, "CREATE_NEW_CONSOLE", 0)
    if not is_remote(loc):
        subprocess.Popen(["cmd.exe"] if os.name == "nt" else ["x-terminal-emulator"], cwd=loc, creationflags=flags)
        return
    server, path = parse_loc(loc)
    argv = ssh_argv(server)
    argv[argv.index("-T")] = "-t"
    argv[-1] = "cd %s && git status; exec \"${SHELL:-sh}\" -l" % shlex.quote(path)
    subprocess.Popen((["x-terminal-emulator", "-e"] if os.name != "nt" else []) + argv, creationflags=flags)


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
        self.dialog = None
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
        self.rec, self.shown = None, {}
        self.var_strict, self.var_exclude = tk.StringVar(), tk.StringVar()
        for row, (key, text) in enumerate((("name", "项目："), ("local", "本地目录："), ("repo", "仓库："), ("server", "服务器："),
                                           ("src", "源码目录："), ("dst", "脱敏目录："))):
            ttk.Label(form, text=text).grid(row=row, column=0, sticky="e", **pad)
            self.shown[key] = tk.StringVar()
            ttk.Label(form, textvariable=self.shown[key]).grid(row=row, column=1, sticky="we", **pad)
        side = ttk.Frame(form)
        side.grid(row=0, column=2, rowspan=2, sticky="ne", **pad)
        self.btn_switch = ttk.Button(side, text="切换…", command=self.switch_project)
        self.btn_new = ttk.Button(side, text="新建项目…", command=self.new_project)
        self.btn_set = ttk.Button(side, text="设置…", command=self.edit_settings)
        for i, b in enumerate((self.btn_switch, self.btn_new, self.btn_set)):
            b.pack(side="left", padx=(px(8) if i else 0, 0))
        ttk.Label(form, text="脱敏范围：").grid(row=6, column=0, sticky="e", **pad)
        self.var_scope = tk.StringVar(value="all")
        box = ttk.Frame(form)
        box.grid(row=6, column=1, columnspan=2, sticky="w", **pad)
        for i, (k, text) in enumerate(SCOPES):
            ttk.Radiobutton(box, text=text, value=k, variable=self.var_scope, command=self.set_buttons).pack(side="left", padx=(px(16) if i else 0, 0))
        ttk.Label(form, text="文件类型：").grid(row=7, column=0, sticky="e", **pad)
        box = ttk.Frame(form)
        box.grid(row=7, column=1, columnspan=2, sticky="w", **pad)
        self.var_types, self.chk_types = {}, []
        for i, (k, text, _) in enumerate(TYPES):
            self.var_types[k] = tk.BooleanVar(value=True)
            c = ttk.Checkbutton(box, text=text, variable=self.var_types[k])
            c.pack(side="left", padx=(px(12) if i else 0, 0))
            self.chk_types.append(c)
        for row, text, var in ((8, "追加严格脱敏：", self.var_strict), (9, "追加排除：", self.var_exclude)):
            ttk.Label(form, text=text).grid(row=row, column=0, sticky="e", **pad)
            ttk.Entry(form, textvariable=var).grid(row=row, column=1, columnspan=2, sticky="we", **pad)
        bar = ttk.Frame(form)
        bar.grid(row=10, column=0, columnspan=3, sticky="we", **pad)
        self.btn_sync = ttk.Button(bar, text="1 拉取源码", command=self.on_sync)
        self.btn_export = ttk.Button(bar, text="2 生成脱敏副本", command=self.on_export)
        self.btn_plan = ttk.Button(bar, text="3 检查改动", command=self.on_plan)
        self.btn_commit = ttk.Button(bar, text="4 提交并推送", command=self.on_commit)
        self.btn_pull = ttk.Button(bar, text="5 更新本地", command=self.on_pull)
        self.btn_stop = ttk.Button(bar, text="停止", command=self.cancel.set, state="disabled")
        for i, b in enumerate((self.btn_sync, self.btn_export, self.btn_plan, self.btn_commit, self.btn_pull, self.btn_stop)):
            b.pack(side="left", padx=(px(8) if i else 0, 0))
        self.btn_copy = ttk.Button(bar, text="复制脱敏路径", command=self.copy_dst)
        self.btn_copy.pack(side="right")
        self.btn_delete = ttk.Button(bar, text="删除副本", command=self.on_delete)
        self.btn_delete.pack(side="right", padx=(0, px(8)))
        ttk.Button(bar, text="敏感词…", command=self.edit_words).pack(side="right", padx=(0, px(8)))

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
        self.btn_apply = ttk.Button(head, text="写回选中", command=self.on_apply)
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

        self.show_project(next((x for _, x in list_records()), None))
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

    # -- 项目
    def show_project(self, rec):
        """显示项目；不连接服务器。"""
        self.rec = rec
        self.show_dirs()
        self.var_scope.set(rec.get("scope", "all") if rec else "all")
        for k, var in self.var_types.items():
            var.set(k in rec.get("types", ALL_TYPES) if rec else True)
        self.var_strict.set(", ".join(rec["strict"]) if rec else "")
        self.var_exclude.set(", ".join(rec["exclude"]) if rec else "")
        self.report = []
        self.fill_report()
        self.set_changes(None, [])
        self.set_buttons()
        self.var_status.set("就绪")

    def show_dirs(self):
        rec, v = self.rec, dict.fromkeys(self.shown, "")
        if rec:
            v.update(name=base_name(rec["local"]), local=rec["local"], repo="%s    %s" % (rec["url"], rec["branch"]),
                     **self.remote_dirs(rec))
        for k, var in self.shown.items():
            var.set(v[k])

    @staticmethod
    def remote_dirs(rec):
        try:
            (server, src), (_, dst) = parse_loc(rec["src"]), parse_loc(rec["dst"])
            return {"server": "%s@%s:%d" % server, "src": src, "dst": dst}
        except ToolError:
            return {"server": "", "src": rec["src"], "dst": rec["dst"]}

    def picked_types(self):
        return [k for k in ALL_TYPES if self.var_types[k].get()]

    def save_record(self, **new):
        if self.rec:
            self.rec.update(new, scope=self.var_scope.get(), types=self.picked_types(),
                            strict=split_names(self.var_strict.get()),
                            exclude=split_names(self.var_exclude.get()))
            save_flow(self.rec)
            self.show_dirs()

    def open_project(self, rec):
        self.save_record()  # 保留上一个项目填写的选项
        save_flow(rec)
        self.show_project(rec)

    @staticmethod
    def local_note(info):
        parts = ["%d 个未提交的改动" % info["dirty"]] * bool(info["dirty"]) + ["%d 个未推送的提交" % info["ahead"]] * bool(info["ahead"])
        return "本地有 %s，不在服务器源码中" % "、".join(parts) if parts else ""

    def switch_project(self):
        from tkinter import messagebox
        ttk, px = self.ttk, self.px
        if self.busy:
            return
        win = self.popup("切换项目", 1020, 420)
        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=self.gap, pady=self.gap)
        body = ttk.Frame(win)
        body.pack(fill="both", expand=True, padx=self.gap, pady=(self.gap, 0))
        tree = self.table(body, (("name", "项目", 140), ("local", "本地目录", 250), ("server", "服务器", 170),
                                 ("src", "源码目录", 205), ("dst", "脱敏目录", 205)), "browse")
        records = {}

        def load():
            tree.delete(*tree.get_children())
            records.clear()
            for i, (name, x) in enumerate(list_records()):
                d = self.remote_dirs(x)
                records[str(i)] = name, x
                tree.insert("", "end", iid=str(i), values=(name, x["local"], d["server"], d["src"], d["dst"]))
                if self.rec and norm(x["local"]) == norm(self.rec["local"]):
                    tree.selection_set(str(i))
            if records and not tree.selection():
                tree.selection_set("0")
            state()

        def state(_=None):
            for b in (go, drop):
                b.configure(state="normal" if tree.selection() else "disabled")

        def switch(_=None):
            if tree.selection():
                rec = records[tree.selection()[0]][1]
                win.destroy()
                if not self.rec or norm(rec["local"]) != norm(self.rec["local"]):
                    self.open_project(rec)

        def remove():
            name, rec = records[tree.selection()[0]]
            if messagebox.askyesno(APP_TITLE, "移除项目「%s」？不会删除任何文件。" % name, parent=win):
                remove_record(rec)
                if self.rec and norm(rec["local"]) == norm(self.rec["local"]):
                    self.show_project(None)
                load()
        go = ttk.Button(bar, text="切换", style="Primary.TButton", command=switch)
        go.pack(side="right")
        ttk.Button(bar, text="取消", command=win.destroy).pack(side="right", padx=(0, px(8)))
        drop = ttk.Button(bar, text="移除", command=remove)
        drop.pack(side="left")
        tree.bind("<<TreeviewSelect>>", state)
        tree.bind("<Double-Button-1>", lambda e: switch() if tree.identify_row(e.y) else None)
        tree.bind("<Return>", switch)
        load()
        win.grab_set()
        tree.focus_set()

    def new_project(self):
        from tkinter import filedialog
        tk, ttk, px = self.tk, self.ttk, self.px
        if self.busy:
            return
        conf = load_settings()
        if not conf:
            self.edit_settings(self.new_project)
            return
        win = self.popup("新建项目", 680, 230)
        form = ttk.Frame(win)
        form.pack(fill="both", expand=True, padx=self.gap, pady=(self.gap, 0))
        form.columnconfigure(2, weight=1)
        pad = {"pady": px(4)}
        var_local, var_repo = tk.StringVar(), tk.StringVar()
        names = {"origin": tk.StringVar(), "safe": tk.StringVar()}
        found = {}
        ttk.Label(form, text="本地目录：").grid(row=0, column=0, sticky="e", **pad)
        ttk.Entry(form, textvariable=var_local, state="readonly").grid(row=0, column=1, columnspan=2, sticky="we", **pad)
        ttk.Label(form, text="仓库：").grid(row=1, column=0, sticky="e", **pad)
        ttk.Label(form, textvariable=var_repo).grid(row=1, column=1, columnspan=3, sticky="we", **pad)
        for row, key, text in ((2, "origin", "源码目录："), (3, "safe", "脱敏目录：")):
            ttk.Label(form, text=text).grid(row=row, column=0, sticky="e", **pad)
            ttk.Label(form, text=conf[key].rstrip("/") + "/").grid(row=row, column=1, sticky="e", **pad)
            ttk.Entry(form, textvariable=names[key]).grid(row=row, column=2, columnspan=2, sticky="we", **pad)

        def chosen(info):
            if not win.winfo_exists():
                return
            found.clear()
            found.update(info)
            var_local.set(info["local"])
            var_repo.set("%s    %s" % (info["url"], info["branch"]))
            for var in names.values():
                var.set(base_name(info["local"]))
            ok.configure(state="normal")
            self.var_status.set("就绪")

        def browse():
            d = filedialog.askdirectory(parent=win, title="选择本地目录")
            if d and not self.busy:
                self.dialog = win
                self.run(lambda p: local_info(os.path.normpath(d)), chosen)

        def create():
            try:
                rec = create_project(conf, found, names["origin"].get(), names["safe"].get())
            except (ToolError, OSError) as e:
                self.show_error(str(e) if isinstance(e, ToolError) else "项目记录保存失败", win)
                return
            win.destroy()
            self.open_project(rec)
            self.var_status.set(self.local_note(found) or "就绪")
        ttk.Button(form, text="浏览…", command=browse).grid(row=0, column=3, padx=(px(8), 0), **pad)
        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=self.gap, pady=self.gap)
        ok = ttk.Button(bar, text="创建", style="Primary.TButton", command=create, state="disabled")
        ok.pack(side="right")
        ttk.Button(bar, text="取消", command=win.destroy).pack(side="right", padx=(0, px(8)))
        win.grab_set()

    def edit_settings(self, then=None):
        tk, ttk, px = self.tk, self.ttk, self.px
        if self.busy:
            return
        try:
            hosts = [h[:2] for h in load_hosts()]
        except ToolError as e:
            self.show_error(str(e))
            return
        conf = load_settings()
        if conf and conf["server"] not in [h[0] for h in hosts]:
            hosts.append((conf["server"], "%s@%s:%d" % conf["server"]))
        if not hosts:
            self.show_error("没有服务器记录，请先在「SSH 免密登录管理」中添加")
            return
        servers = [h[0] for h in hosts]
        win = self.popup("设置", 620, 230)
        form = ttk.Frame(win)
        form.pack(fill="both", expand=True, padx=self.gap, pady=(self.gap, 0))
        form.columnconfigure(1, weight=1)
        pad = {"pady": px(4)}
        ttk.Label(form, text="服务器：").grid(row=0, column=0, sticky="e", **pad)
        cb = ttk.Combobox(form, state="readonly", values=[h[1] for h in hosts])
        cb.grid(row=0, column=1, columnspan=2, sticky="we", **pad)
        cb.current(servers.index(conf["server"]) if conf else 0)
        origin = tk.StringVar(value=conf["origin"] if conf else DEFAULT_ORIGIN)
        safe = tk.StringVar(value=conf["safe"] if conf else DEFAULT_SAFE)
        for row, text, var in ((1, "原始代码目录：", origin), (2, "安全副本目录：", safe)):
            ttk.Label(form, text=text).grid(row=row, column=0, sticky="e", **pad)
            ttk.Entry(form, textvariable=var).grid(row=row, column=1, sticky="we", **pad)
            ttk.Button(form, text="浏览…", command=lambda v=var: self.browse_remote(win, servers[cb.current()], v)).grid(
                row=row, column=2, padx=(px(8), 0), **pad)

        def save():
            try:
                save_settings(servers[cb.current()], origin.get(), safe.get())
            except (ToolError, OSError) as e:
                self.show_error(str(e) if isinstance(e, ToolError) else "设置保存失败", win)
                return
            win.destroy()
            self.var_status.set("设置已保存")
            if then:
                then()
        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=self.gap, pady=self.gap)
        ttk.Button(bar, text="保存", style="Primary.TButton", command=save).pack(side="right")
        ttk.Button(bar, text="取消", command=win.destroy).pack(side="right", padx=(0, px(8)))
        win.grab_set()

    def copy_dst(self):
        self.root.clipboard_clear()
        self.root.clipboard_append(self.shown["dst"].get())  # 在服务器上使用，只要路径
        self.var_status.set("已复制脱敏路径")

    def popup(self, title, width, height, parent=None):
        parent = parent or self.root
        win = self.tk.Toplevel(parent)
        win.title(title)
        win.transient(parent)
        x, y = parent.winfo_rootx() + self.px(60), parent.winfo_rooty() + self.px(40)
        win.geometry("%dx%d+%d+%d" % (self.px(width), self.px(height), x, y))
        win.bind("<Escape>", lambda e: win.destroy())
        return win

    def show_error(self, text, parent=None):
        from tkinter import messagebox
        messagebox.showerror(APP_TITLE, text, parent=parent or self.root)

    def edit_words(self):
        tk, ttk, px = self.tk, self.ttk, self.px
        try:
            words = load_words()
        except ToolError as e:
            self.show_error(str(e))
            return
        win = self.popup("敏感词（每行一个）", 460, 420)
        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=self.gap, pady=self.gap)
        card = card_frame(win)
        card.pack(fill="both", expand=True, padx=self.gap, pady=(self.gap, 0))
        txt = tk.Text(card, font="TkFixedFont", wrap="none", undo=True)
        sb = ttk.Scrollbar(card, command=txt.yview)
        txt.configure(yscrollcommand=auto_scroll(sb, txt, side="right", fill="y"))
        txt.pack(fill="both", expand=True)
        txt.insert("1.0", "\n".join(words))
        txt.edit_reset()

        def save():
            try:
                n = len(save_words(txt.get("1.0", "end").splitlines()))
            except (ToolError, OSError) as e:
                self.show_error(str(e) if isinstance(e, ToolError) else "敏感词清单保存失败", win)
                return
            self.var_status.set("已保存 %d 个敏感词" % n)
            win.destroy()
        ttk.Button(bar, text="保存", style="Primary.TButton", command=save).pack(side="right")
        ttk.Button(bar, text="取消", command=win.destroy).pack(side="right", padx=(0, px(8)))
        win.grab_set()
        txt.focus_set()

    def browse_remote(self, parent, server, target):
        tk, ttk, px = self.tk, self.ttk, self.px
        if self.busy:
            return
        win = self.popup("选择服务器目录", 560, 440, parent)
        top = ttk.Frame(win)
        top.pack(fill="x", padx=self.gap, pady=(self.gap, px(6)))
        top.columnconfigure(1, weight=1)
        ttk.Label(top, text="目录：").grid(row=0, column=0, sticky="e", pady=px(3))
        var = tk.StringVar(value=posixpath.dirname(target.get().strip().rstrip("/")) or "/")
        ent = ttk.Entry(top, textvariable=var)
        ent.grid(row=0, column=1, sticky="we", pady=px(3))
        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=self.gap, pady=self.gap)
        card = card_frame(win)
        card.pack(fill="both", expand=True, padx=self.gap)
        lst = tk.Listbox(card, activestyle="none", borderwidth=0, highlightthickness=0)
        sb = ttk.Scrollbar(card, command=lst.yview)
        lst.configure(yscrollcommand=auto_scroll(sb, lst, side="right", fill="y"))
        lst.pack(fill="both", expand=True)

        def shown(r):
            if win.winfo_exists():
                var.set(r["path"])
                lst.delete(0, "end")
                lst.insert("end", "..", *r["dirs"])
            self.var_status.set("就绪")

        def go(path):
            if not self.busy:
                self.dialog = win
                self.run(lambda p: remote_call(server, {"op": "dirs", "path": path}, self.cancel, p), shown)

        def enter(_=None):
            if lst.curselection():
                go(var.get().strip().rstrip("/") + "/" + lst.get(lst.curselection()[0]))

        def pick():
            target.set(var.get().strip())
            win.destroy()

        def closed(e):
            if e.widget is win:
                if self.dialog is win:
                    self.cancel.set()
                if parent.winfo_exists():
                    parent.grab_set()
        ent.bind("<Return>", lambda e: go(var.get().strip() or "~"))
        lst.bind("<Double-Button-1>", enter)
        lst.bind("<Return>", enter)
        ttk.Button(top, text="打开", command=lambda: go(var.get().strip() or "~")).grid(row=0, column=2, padx=(px(8), 0))
        ttk.Button(bar, text="选择此目录", style="Primary.TButton", command=pick).pack(side="right")
        ttk.Button(bar, text="取消", command=win.destroy).pack(side="right", padx=(0, px(8)))
        win.bind("<Destroy>", closed)
        win.grab_set()
        go(var.get())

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
            except Exception as e:  # 后台线程异常必须回到界面
                self.q.put(("error", internal_error(e)))
        threading.Thread(target=work, daemon=True).start()

    def set_buttons(self):
        for b in (self.btn_switch, self.btn_new, self.btn_set):
            b.configure(state="disabled" if self.busy else "normal")
        for b in (self.btn_sync, self.btn_export, self.btn_plan, self.btn_commit, self.btn_pull, self.btn_apply, self.btn_copy,
                  self.btn_delete):
            b.configure(state="disabled" if self.busy or not self.rec else "normal")
        for c in self.chk_types:
            c.configure(state="normal" if self.var_scope.get() == "all" else "disabled")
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
                dialog, self.dialog = self.dialog, None
                if m[0] == "done":
                    m[1](m[2])
                else:
                    self.var_status.set(m[1].splitlines()[0])
                    if dialog is None or dialog.winfo_exists():
                        self.show_error(m[1], dialog)
        except queue.Empty:
            pass
        self.root.after(80, self.poll)

    def on_close(self):
        self.cancel.set()
        if self.busy:
            self.root.after(100, self.on_close)
        else:
            self.save_record()
            self.root.destroy()

    # -- 源码与本地
    def on_sync(self):
        src, local = self.rec["src"], self.rec["local"]

        def work(p):
            info = local_info(local)
            return info, any_sync(src, info, self.cancel, p)

        def done(r):
            info, r = r
            self.save_record(url=info["url"], branch=info["branch"], src=r["src"])
            note = self.local_note(info)
            self.var_status.set("源码%s%s" % (r["text"], "；" + note if note else ""))
        self.run(work, done)

    def on_pull(self):
        local = self.rec["local"]

        def done(n):
            self.save_record()
            self.var_status.set("本地已更新 %d 个提交" % n if n else "本地已是最新")
        self.run(lambda p: pull_local(local, self.cancel, p), done)

    def on_commit(self):
        """每次都重新检查，避免漏掉上次检查之后的改动；没变的文件沿用原来的勾选。"""
        chosen = set(self.tree_c.selection())
        seen = {(c.rel, c.kind, c.note, c.copy_hash): str(i) in chosen for i, c in enumerate(self.changes)}

        def ready():
            self.tree_c.selection_set([str(i) for i, c in enumerate(self.changes) if seen.get(
                (c.rel, c.kind, c.note, c.copy_hash), not c.error and not c.note)])
            self.commit_dialog()
        self.on_plan(ready)

    def commit_dialog(self):
        ttk, tk, px = self.ttk, self.tk, self.px
        picked = [self.changes[int(i)] for i in self.tree_c.selection()]
        picked = [c for c in picked if not c.error]
        win = self.popup("提交并推送", 600, 420)
        ttk.Label(win, text="提交说明：").pack(anchor="w", padx=self.gap, pady=(self.gap, px(3)))
        card = card_frame(win)
        card.pack(fill="x", padx=self.gap)
        txt = tk.Text(card, height=4, wrap="word", font="TkTextFont", undo=True)
        txt.pack(fill="x")
        ttk.Label(win, text="写回的改动 %d / %d：" % (len(picked), len(self.changes))).pack(
            anchor="w", padx=self.gap, pady=(px(8), px(3)))
        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=self.gap, pady=self.gap)
        card = card_frame(win)
        card.pack(fill="both", expand=True, padx=self.gap)
        lst = tk.Listbox(card, activestyle="none", borderwidth=0, highlightthickness=0)
        sb = ttk.Scrollbar(card, command=lst.yview)
        lst.configure(yscrollcommand=auto_scroll(sb, lst, side="right", fill="y"))
        lst.pack(fill="both", expand=True)
        lst.insert("end", *["%s  %s%s" % (c.kind, c.rel, "（%s）" % c.note if c.note else "") for c in picked])
        dst, local = self.state["dst"], self.rec["local"]

        def go():
            message = txt.get("1.0", "end").strip()
            if picked and not message:
                self.show_error("请填写提交说明", win)
                return
            win.destroy()

            def work(p):
                info = local_info(local)
                return info, any_commit(dst, picked, message, info, self.cancel, p)
            self.run(work, self.committed)
        ttk.Button(bar, text="提交并推送", style="Primary.TButton", command=go).pack(side="right")
        ttk.Button(bar, text="取消", command=win.destroy).pack(side="right", padx=(0, px(8)))
        win.grab_set()
        txt.focus_set()

    def committed(self, r):
        from tkinter import messagebox
        info, r = r
        self.save_record(url=info["url"], branch=info["branch"])
        done = set(r["done"])
        self.set_changes(self.state, [c for c in self.changes if c.rel not in done])
        self.var_status.set(r["text"])
        if r["conflicts"] and messagebox.askyesno(
                APP_TITLE, "%s：\n\n%s\n\n解决并 git add 后，再点「提交并推送」继续。\n现在打开源码目录的终端？" % (
                    r["text"], "\n".join(r["conflicts"][:15])), icon="warning", parent=self.root):
            try:
                open_terminal(r["src"])
            except (OSError, ToolError):
                self.show_error("无法打开终端")

    # -- 生成
    def on_export(self):
        from tkinter import messagebox
        src, dst = self.rec["src"], self.rec["dst"]
        strict, exclude = split_names(self.var_strict.get()), split_names(self.var_exclude.get())
        scope, types = self.var_scope.get(), self.picked_types()
        if scope == "conf":
            types = list(ALL_TYPES)  # 仅 Conf 目录时文件类型不起作用
        elif not types:
            self.var_status.set("请至少选择一种文件类型")
            return

        def start(n):
            if n and not messagebox.askyesno(APP_TITLE, "副本里有 %d 个尚未写回的改动，确定丢弃？" % n,
                                             default="no", icon="warning", parent=self.root):
                self.var_status.set("就绪")
                return
            self.run(lambda p: any_export(src, dst, strict, exclude, bool(n), self.cancel, p, scope, types), self.exported)
        self.run(lambda p: any_pending(dst), start)

    def on_delete(self):
        from tkinter import messagebox
        dst = self.rec["dst"]

        def ask(n):
            text = "确定删除副本？\n\n%s" % self.remote_dirs(self.rec)["dst"]
            if n:
                text += "\n\n有 %d 个尚未写回的改动会一起删除。" % n
            if messagebox.askyesno(APP_TITLE, text, default="no", icon="warning", parent=self.root):
                self.run(lambda p: any_delete(dst, n), deleted)
            else:
                self.var_status.set("就绪")

        def deleted(_):
            self.report = []
            self.fill_report()
            self.set_changes(None, [])
            self.var_status.set("已删除副本")
        self.run(lambda p: any_pending(dst), ask)

    def exported(self, r):
        self.report = [(rel, how, counts_text(c)) for rel, how, c in r["report"]]
        shown, hidden = split_skipped(r["skipped"])
        self.report += [(rel, "未包含", why) for rel, why in shown]
        self.fill_report()
        self.set_changes(None, [])
        self.save_record(dst=r["dst"])
        self.nb.select(0)
        self.var_status.set("已生成 %d 个文件，复查通过%s%s%s" % (
            r["files"], words_text(r), "；另有 %d 项排除或二进制文件未包含" % hidden if hidden else "",
            "" if r["git"] else "；未能建立 git 基线"))

    def fill_report(self):
        self.tree_r.delete(*self.tree_r.get_children())
        f = self.var_filter.get()
        for row in self.report:
            if f in ("全部", row[1]):
                self.tree_r.insert("", "end", values=row)

    # -- 写回
    def on_plan(self, then=None):
        dst = self.rec["dst"]

        def done(r):
            self.planned(*r)
            if then:
                then()
        self.run(lambda p: any_plan(dst, self.cancel, p), done)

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
            self.run(lambda p: any_apply(state, picked, p), self.applied)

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
    g.add_argument("--set-words", metavar="清单文件", help="用文件内容（每行一个，- 为标准输入）替换本机敏感词清单")
    ap.add_argument("--scope", choices=[k for k, _ in SCOPES], default="all", help="脱敏范围：all 全项目（第三方库除外），conf 仅配置目录")
    ap.add_argument("--types", default=",".join(ALL_TYPES), help="全项目脱敏时处理的文件类型，逗号分隔，默认全部：%(default)s")
    ap.add_argument("--strict", default="", help="追加严格脱敏的目录或文件，逗号分隔")
    ap.add_argument("--exclude", default="", help="追加排除的目录或文件，逗号分隔")
    ap.add_argument("--discard", action="store_true", help="丢弃副本里未写回的改动")
    ap.add_argument("--only", default="", help="只写回指定文件；带提示的改动和删除必须在这里点名")
    a = ap.parse_args(argv)
    try:
        if a.set_words:
            try:
                data = sys.stdin.buffer.read() if a.set_words == "-" else read_bytes(a.set_words)
            except OSError:
                raise ToolError("无法读取清单文件")
            print("已保存 %d 个敏感词" % len(save_words(decode(data)[0].lstrip("\ufeff").splitlines())))
            return 0
        if a.export:
            if len(a.export) > 2:
                ap.error("--export 最多两个参数")
            src = a.export[0]
            r = any_export(src, a.export[1] if len(a.export) > 1 else any_default_dst(src), split_names(a.strict),
                       split_names(a.exclude), a.discard, scope=a.scope,
                       types=[x.lstrip(".").lower() for x in split_names(a.types)])
            for rel, how, counts in r["report"]:
                print("[%s] %s  %s" % (how, rel, counts_text(counts)))
            for rel, why in sorted(r["skipped"]):
                print("[未包含] %s  %s" % (rel, why))
            print("已生成 %d 个文件，复查通过%s：%s" % (r["files"], words_text(r), r["dst"]))
            if not r["git"]:
                print("未能建立 git 基线")
            return 0
        state, changes = any_plan(a.changes or a.apply)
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
        done, failed, backup = any_apply(state, picked)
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
            ok("排除和二进制只计数不列出", split_skipped([["b.png", "二进制"], ["a.php", "二进制"], ["c.key", "排除"], ["d.txt", "文件过大"]])
               == ([("a.php", "二进制"), ("d.txt", "文件过大")], 2))
            ok("不跟随链接", ("link", "链接") in r["skipped"] and not os.path.exists(os.path.join(dst, "link")))
            os.makedirs(os.path.join(dst, "link"))
            with open(os.path.join(dst, "link", "evil.php"), "w") as f:
                f.write("x")
            ok("不经链接写到项目外", plan(dst)[1][0].error != "")

        # 识别规则与脱敏范围
        base = os.path.join(root, "work", "rule")

        def put2(rel, text):
            p = os.path.join(base, *rel.split("/"))
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "wb") as f:
                f.write(text.encode("utf-8"))
        glue = """<?php
$s = 'token=' . $token . '&no=' . $no; $w = "bidno_token='" . $x['bidno_token'] . "'";
$u = URL . '?password=' . API_PASSWORD . '&r=' . $r; $d = "api_key: " . $this->apiKey . " secret_key: ";
// ?userid=***&password=***&r=1
$m = table('t', 'master'); $db['heimdall'] = $db['x']; $r->setex($key, 2592000, $v); $n = 123456;
$pem = "-----BEGIN RSA %s KEY-----\\n" . implode("\\n", $a) . "\\n-----END RSA %s KEY-----";
""" % ("PRIVATE", "PRIVATE")
        put2("App/Glue.php", glue)
        phone, card, idno = "138" + "12345678", "622202" + "0200112233440", "110105" + "19491231002X"
        personal = [phone, "622202" + "0200112233446", idno]
        put2("App/Old.php", "<?php\ndefine('PASS_WORD', 'nowPw_81');//'%s');\n$password = 'nowPw_82'; // 旧 %s\n"
                            "$a = '%s'; // 电话%s\n$b = '%s'; $c = '%s'; $id = %s;\n" % (
                                "oldpw!", "lastPw83", card, *personal, "1489833151000"))
        put2("App/Hard.php", "<?php\n$password = 'hardPw_84'; $k = 'Cf#Shared-85'; $w = 'Rule-Word'; f('plainauth');\n")
        put2("App/Conf/config.php", """<?php
// 连接池类型
return array(
    'pool' => array('class' => 'Swoolefy\\Core\\Pool', 'DB_PWD' => 'Cf#Shared-85'), // 1 开启 0 关闭
    'TOKEN_EXPIRE' => 2592000, 'SESSION_TIMEOUT' => '864000', 'WEAK_PASSWORD' => 'heimdall', 'NUM_PASSWORD' => 123456,
    'REDIS_AUTH' => 'plainauth', 'SITE' => 'www.inner-site.test', 'DIR' => '/data/inner', 'db_key' => 'master',
    // 密码
    // qwertplain
    'API_SECRET' => 'x8', // qwertplain
    'A' => 1, // 见 wiki.inner-site.test
);
""")
        third = "<?php\n$token = '!='; $password = 'libDemo_86'; $h = '10.9.8.7'; // demo\n"
        put2("App/vendor/lib/config/config.php", third)
        put2("composer.lock", '{"token": "%s"}\n' % hashlib.sha1(b"x").hexdigest())
        put2("App/vendor/lib/Leak.php", "<?php\n$a = 'Cf#Shared-85'; $b = '%s'; $c = 'Rule-Word';\n%s\n" % (aws, pem))
        out2 = os.path.join(root, "safe", "rule")

        def text2(rel):
            return get(out2, rel).decode("utf-8")
        rule = ["Rule-Word"]
        export(base, out2, words=rule)
        ok("拼接、打码示例、常见单词和过期时间不当作密码", text2("App/Glue.php") == glue)
        ok("配置里的弱口令在别处的字符串也替换", "plainauth" not in text2("App/Hard.php") + text2("App/Conf/config.php"))
        o = text2("App/Old.php")
        ok("行尾注释里的旧密码", not any(x in o for x in ("nowPw_81", "oldpw!", "nowPw_82", "lastPw83")))
        ok("手机号、银行卡号、身份证号", not any(x in o for x in personal) and all("_%s_" % k in o for k in ("PHONE", "CARD", "IDNO")))
        ok("校验位不符的卡号和时间戳保留", card in o and "1489833151000" in o)
        c = text2("App/Conf/config.php")
        ok("配置里保留类名、过期时间和说明性注释", all(x in c for x in (
            "Core\\Pool", "2592000", "'864000'", "// 连接池类型", "// 1 开启 0 关闭")))
        ok("配置里的密码、域名、路径和可疑注释仍替换", not any(x in c for x in (
            "Cf#Shared", "heimdall", "123456", "inner-site", "/data/inner", "qwertplain", "'x8'")))
        ok("第三方库不套用字段名和配置规则", text2("App/vendor/lib/config/config.php") == third and "REDACTED" not in text2("composer.lock"))
        v = text2("App/vendor/lib/Leak.php")
        ok("第三方库仍查已知密码、固定格式密钥和敏感词", not any(x in v for x in ("Cf#Shared", aws, "q9fakeline2", "Rule-Word")))
        export(base, out2, strict=["App/vendor/lib/config"], words=rule)
        ok("点名的第三方目录按严格脱敏", "libDemo_86" not in text2("App/vendor/lib/config/config.php"))
        export(base, out2, words=rule, scope="conf")
        h = text2("App/Hard.php")
        ok("仅 Conf 目录：其他文件只换敏感词", "hardPw_84" in h and "Cf#Shared-85" in h and "Rule-Word" not in h
           and "Cf#Shared" not in text2("App/Conf/config.php") and aws in text2("App/vendor/lib/Leak.php"))
        for rel, a, b in (("App/Hard.php", "$k =", "$k2 ="), ("App/Conf/config.php", "'A' => 1", "'A' => 2")):
            t = text2(rel)
            with open(os.path.join(out2, *rel.split("/")), "wb") as f:
                f.write(t.replace(a, b).encode("utf-8"))
        state, ch = plan(out2, words=rule)
        ok("写回沿用副本的脱敏范围", state["scope"] == "conf" and len(ch) == 2 and not any(x.error for x in ch))
        apply_changes(state, ch)
        with open(os.path.join(base, "App", "Conf", "config.php"), encoding="utf-8") as f:
            t = f.read()
        ok("仅 Conf 目录：写回还原", "'A' => 2" in t and "Cf#Shared-85" in t and "REDACTED" not in t)
        put2("App/hard.go", "package a\nvar password = \"goPw_87\"\n// Rule-Word\n")
        put2("App/hard.sh", "PASSWORD=shPw_88\n")
        put2("App/Conf/app.ini", "password = iniPw_89\n")
        export(base, out2, discard=True, words=rule, types=["php"])
        ok("文件类型：只处理选中的，配置和敏感词不受影响", "hardPw_84" not in text2("App/Hard.php") and "goPw_87" in text2("App/hard.go")
           and "shPw_88" in text2("App/hard.sh") and "iniPw_89" not in text2("App/Conf/app.ini")
           and "Rule-Word" not in text2("App/hard.go"))
        with open(os.path.join(out2, "App", "hard.go"), "ab") as f:
            f.write(b"// x\n")
        ch = plan(out2, words=rule)[1]
        ok("写回沿用副本的文件类型", len(ch) == 1 and not ch[0].error)
        export(base, out2, discard=True, words=rule, types=["go", "other"])
        ok("文件类型：多选与其他", "hardPw_84" in text2("App/Hard.php") and "goPw_87" not in text2("App/hard.go")
           and "shPw_88" not in text2("App/hard.sh"))
        ok("文件类型不正确时拒绝", raises(lambda: export(base, out2, types=[]), "文件类型") and raises(
            lambda: export(base, out2, types=["exe"]), "文件类型"))
        ok("脱敏范围不正确时拒绝", raises(lambda: export(base, out2, scope="x"), "范围"))

        # 敏感词
        words = ["锦绣山河", "Acme/Corp", "it's-me", "zed", "Unused-Word"]
        save_words(["", " 锦绣山河 "] + words[1:] + ["zed"])
        ok("敏感词去重并可读回", load_words() == words)
        ok("过短的敏感词被拒绝且不回显", raises(lambda: save_words(["ok-word", "q"]), "第 2 行"))
        if os.name == "posix":
            ok("敏感词清单仅本人可读", stat.S_IMODE(os.stat(words_path()).st_mode) == 0o600)
        put("Word.php", "<?php\n// 锦绣山河科技 Xzedy\n$a='Acme/Corp'; $b='it\\'s-me'; $n='%s'; $u='%s'; $j='%s'; $h='abc';\n" % (
            base64.b64encode(b"Acme/Corp").decode(), urllib.parse.quote("锦绣山河"), json.dumps("锦绣山河")[1:-1]))
        put("Gw.php", "<?php\n$t = '锦绣山河';\n".encode("gbk"))
        put("Mix.php", b"<?php\n// \xff " + "锦绣山河".encode("utf-8") + b"\n")
        put("docs/锦绣山河.md", "x\n")
        word_raw = get(src, "Word.php")

        def word_free(base):
            data = b"\n".join(os.path.relpath(p, base).encode() + read_bytes(p) for d, _, fs in os.walk(base)
                              if ".git" not in d.split(os.sep) for p in (os.path.join(d, f) for f in fs))
            forms = [f.encode() for f, _ in Known(words).forms] + ["锦绣山河".encode("gbk")]
            return not any(f in data for f in forms)

        def flow(tag, s_loc, d_loc, folder):
            """同一套流程分别跑本机和服务器：生成、比对、写回。"""
            nonlocal dst
            before = snapshot()
            r = any_export(s_loc, d_loc, discard=True)
            ok(tag + "敏感词不在副本中（含编码写法和文件名）", word_free(folder) and r["words"] == [5, 4])
            ok(tag + "含敏感词的路径不导出", ("docs/锦绣山河.md", "路径含敏感词") in [tuple(x) for x in r["skipped"]])
            ok(tag + "导出不改源项目", snapshot() == before)
            dst = folder
            edit("Word.php", b"$h='abc'", b"$h='xyz'")
            edit("Gw.php", b"$t =", b"$t2 =")
            ok(tag + "未写回计数", any_pending(d_loc) == 2)
            ok(tag + "有改动时拒绝覆盖", raises(lambda: any_export(s_loc, d_loc), "尚未写回"))
            save_words(words + ["xyz"])
            state, ch = any_plan(d_loc)
            ok(tag + "新增敏感词不影响旧副本", len(ch) == 2 and not any(c.error for c in ch))
            ok(tag + "比对不含敏感词", not any(w in c.diff() for c in ch for w in words))
            save_words(words[1:])
            ok(tag + "移除敏感词后提示加回", all("加回" in c.error for c in any_plan(d_loc)[1]))
            save_words(words)
            state, ch = any_plan(d_loc)
            edit("Gw.php", b"$t2 =", b"$t3 =")
            done, failed, _ = any_apply(state, ch) if is_remote(d_loc) else (["Word.php"], [("Gw.php", "")], "")
            if is_remote(d_loc):
                ok(tag + "检查后又变化的文件不写回", done == ["Word.php"] and [f[0] for f in failed] == ["Gw.php"])
            else:
                any_apply(state, [c for c in ch if c.rel == "Word.php"])
            ok(tag + "写回还原敏感词", get(src, "Word.php") == word_raw.replace(b"'abc'", b"'xyz'"))
            put("Word.php", word_raw)
            n, before, written = any_pending(d_loc), snapshot(), any_plan(d_loc)[0]
            ok(tag + "确认后又有改动时不删副本", raises(lambda: any_delete(d_loc, n + 1), "有变化") and os.path.isdir(folder))
            any_delete(d_loc, n)
            ok(tag + "删除副本，不影响源项目", not os.path.exists(folder) and snapshot() == before
               and not any(".deleting-" in x for x in os.listdir(os.path.dirname(folder))))
            ok(tag + "副本删除后不当成删除全部文件", any_plan(d_loc) == (written, []) and any_pending(d_loc) == 0)
            ok(tag + "副本不存在时提示", raises(lambda: any_delete(d_loc, 0), "不存在"))
            any_export(s_loc, d_loc)
            ok(tag + "删除后可重新生成", os.path.isfile(os.path.join(folder, GUIDE_NAME)))
        ok("不删除无关目录", raises(lambda: delete_copy(other, 0), "不是本工具") and os.path.exists(os.path.join(other, "keep.txt")))
        flow("", src, dst, dst)
        with open(state_path(dst), "rb") as f:
            st = f.read()
        ok("状态文件不含敏感词", not any(json.dumps(w)[1:-1].encode() in st or w.encode() in st for w in words[:3]))

        def git_flow(tag, prefix, code, safe):
            """本地 → 克隆源码 → 脱敏 → 提交合并推送 → 更新本地；远端用临时 bare 仓库。"""
            top = os.path.join(root, "git" + str(len(prefix)))
            bare, local, mate = (os.path.join(top, x) for x in ("demo.git", "demo", "mate"))
            os.makedirs(top)
            url = "file://" + ("/" if os.name == "nt" else "") + bare.replace(os.sep, "/")

            def sh_git(cwd, *args):
                subprocess.run([git, "-c", "commit.gpgsign=false"] + list(args), cwd=cwd, check=True,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW)

            def write(base, rel, text):
                with open(os.path.join(base, rel), "w", encoding="utf-8", newline="\n") as f:
                    f.write(text)

            def read(base, rel):
                return read_bytes(os.path.join(base, rel)).decode("utf-8")

            def swap(rel, a, b):
                write(safe, rel, read(safe, rel).replace(a, b))

            def mate_push(rel, text):
                sh_git(mate, "pull", "-q")
                write(mate, rel, text)
                sh_git(mate, "add", "-A")
                sh_git(mate, "commit", "-q", "-m", "mate")
                sh_git(mate, "push", "-q")
            sh_git(top, "init", "-q", "--bare", bare)
            sh_git(top, "clone", "-q", url, local)
            for k, v in (("user.name", "me"), ("user.email", "me@localhost"), ("core.autocrlf", "false")):
                sh_git(local, "config", k, v)
            sh_git(local, "checkout", "-q", "-b", "dev")
            php = "<?php\n$password = 'Flow#Pw_77';\n$a = 1;\n"
            write(local, "a.php", php)
            write(local, "b.php", "<?php\n$b = 1;\n")
            write(local, ".gitignore", "*.tmp\n")
            sh_git(local, "add", "-A")
            sh_git(local, "commit", "-q", "-m", "init")
            ok(tag + "没有远端分支时提示", raises(lambda: local_info(local), "远端分支"))
            sh_git(local, "push", "-q", "-u", "origin", "dev")
            sh_git(top, "clone", "-q", "-b", "dev", url, mate)
            sh_git(mate, "config", "user.name", "mate")
            sh_git(mate, "config", "user.email", "mate@localhost")
            info = local_info(local)
            ok(tag + "读取仓库地址和分支", info["url"] == url and info["branch"] == "dev" and info["author"][0] == "me")
            s_loc, d_loc = prefix + code, prefix + safe
            ok(tag + "首次克隆", any_sync(s_loc, info)["text"] == "已克隆" and read(code, "a.php") == php)
            ok(tag + "再次执行为最新", any_sync(s_loc, info)["text"] == "已是最新")
            ok(tag + "分支不符时拒绝", raises(lambda: any_sync(s_loc, dict(info, branch="main")), "分支是 dev"))
            ok(tag + "仓库不符时拒绝", raises(lambda: any_sync(s_loc, dict(info, url="https://h/x.git")), "另一个仓库"))
            any_export(s_loc, d_loc)
            ok(tag + "副本已脱敏", "Flow#Pw_77" not in read(safe, "a.php"))
            swap("a.php", "$a = 1", "$a = 2")
            write(safe, "x.tmp", "x")
            write(safe, "new.php", "<?php\n")
            mate_push("b.php", "<?php\n$b = 2;\n")
            _, ch = any_plan(d_loc)
            ok(tag + "没有提交说明时拒绝", raises(lambda: any_commit(d_loc, ch, " ", info), "提交说明"))
            res = any_commit(d_loc, ch, "改 a", info)
            ok(tag + "提交并合并远端 " + res["text"], "已合并远端更新" in res["text"] and "已推送" in res["text"] and "忽略" in res["text"]
               and len(res["done"]) == 3)
            ok(tag + "更新本地后密钥和双方改动都在", pull_local(local) > 0 and read(local, "a.php") == php.replace("$a = 1", "$a = 2")
               and "$b = 2" in read(local, "b.php") and os.path.exists(os.path.join(local, "new.php")))
            who = Git(local).ask("log", "-1", "--no-merges", "--author=me", "--format=%an|%s")
            ok(tag + "提交者与说明", who == "me|改 a")

            any_sync(s_loc, info)
            any_export(s_loc, d_loc, discard=True)
            swap("b.php", "$b = 2", "$b = 3")
            mate_push("b.php", "<?php\n$b = 4;\n")
            res = any_commit(d_loc, any_plan(d_loc)[1], "改 b", info)
            ok(tag + "冲突时不推送并列出文件", res["conflicts"] == ["b.php"] and "尚未推送" in res["text"])
            ok(tag + "未解决时再次提示", any_commit(d_loc, [], "", info)["conflicts"] == ["b.php"])
            sh_git(code, "add", "b.php")
            ok(tag + "残留冲突标记时拒绝", raises(lambda: any_commit(d_loc, [], "", info), "冲突标记"))
            write(code, "b.php", "<?php\n$b = 5;\n")
            sh_git(code, "add", "b.php")
            ok(tag + "解决后继续推送", "已推送" in any_commit(d_loc, [], "", info)["text"])
            write(local, "a.php", "local edit")
            ok(tag + "更新本地不动未提交修改", pull_local(local) > 0 and read(local, "a.php") == "local edit"
               and "$b = 5" in read(local, "b.php"))
            any_sync(s_loc, info)
            any_export(s_loc, d_loc, discard=True)
            swap("b.php", "$b = 5", "$b = 6")
            _, ch = any_plan(d_loc)
            os.rename(bare, bare + ".off")
            before = read(code, "b.php")
            ok(tag + "连不上远端时不写源码", raises(lambda: any_commit(d_loc, ch, "x", info), "未做任何修改")
               and read(code, "b.php") == before)
            os.rename(bare + ".off", bare)
            save_flow(dict(info, src=s_loc, dst=d_loc, strict=[], exclude=[]))
        ok("地址去凭证", clean_url("https://tok:pw@h/a.git") == "https://h/a.git" and clean_url("git@h:a/b.git") == "git@h:a/b.git")
        if git:
            git_flow("本机流程：", "", os.path.join(root, "code", "demo"), os.path.join(root, "safe2", "demo"))
            ok("不在服务器上的项目不列出", not list_records())

        # 全局目录与项目记录
        host = ("root", "10.0.0.1", 22)
        ok("未设置全局目录", load_settings() is None)
        for name, a, b, word in (("相对路径", "srv/a", "/srv/b", "原始代码目录"), ("根目录", "/srv/a", "//", "安全副本目录"),
                                 ("相同", "/srv/a", "/srv/a/", "互相包含"), ("包含", "/srv/x/../a", "/srv/a/b", "互相包含")):
            ok("全局目录拒绝：" + name, raises(lambda: save_settings(host, a, b), word) and load_settings() is None)
        save_settings(host, "/srv/code-origin/", " /srv/code-safe ")
        conf = load_settings()
        ok("全局目录保存", conf == {"server": host, "origin": "/srv/code-origin", "safe": "/srv/code-safe"})
        info = {"local": os.path.join(root, "p1", "shop"), "url": "git@h:a/shop.git", "branch": "main", "author": ["me", "m@x"]}
        info2 = dict(info, local=os.path.join(root, "p2", "shop"))
        rec = create_project(conf, info, "shop", "shop")
        ok("新建项目位于全局目录下", rec["src"] == "ssh://root@10.0.0.1:22/srv/code-origin/shop"
           and rec["dst"] == "ssh://root@10.0.0.1:22/srv/code-safe/shop" and "author" not in rec)
        ok("项目以本地目录名显示", [n for n, _ in list_records()] == ["shop"])
        ok("目录名只能一级", all(raises(lambda: create_project(conf, info2, n, "x"), "斜杠") for n in ("", "..", "a/b", "a\\b", "a\nb")))
        ok("本地目录不能重复建项目", raises(lambda: create_project(conf, info, "s2", "s2"), "已有项目"))
        ok("目录不能被两个项目共用", raises(lambda: create_project(conf, info2, "shop", "s2"), "已用于")
           and raises(lambda: create_project(conf, info2, "s2", "shop"), "已用于"))
        create_project(conf, info2, "shop-2", "shop-2")
        ok("同名项目带路径区分", sorted(n for n, _ in list_records()) == sorted("shop（%s）" % x["local"] for x in (info, info2)))
        remove_record(rec)
        ok("移除只去掉对应记录", [x["local"] for _, x in list_records()] == [info2["local"]])

        # 服务器：用本机 sh 代替 ssh，其余与真实流程一致
        ok("地址解析", parse_loc("ssh://root@10.0.0.1:2222/~/a") == (("root", "10.0.0.1", 2222), "~/a")
           and parse_loc("ssh://u@[::1]/srv/x") == (("u", "::1", 22), "/srv/x")
           and format_loc(("u", "::1", 22), "/srv/x") == "ssh://u@[::1]:22/srv/x"
           and raises(lambda: parse_loc("ssh://-oProxy@h/x"), "不合法") and raises(lambda: parse_loc("ssh://u@h:0/x"), "不合法"))
        ok("源和副本须在同一台机器", raises(lambda: any_export("ssh://u@h/x", dst), "同一台"))
        if os.name != "posix":
            print("SKIP 服务器流程（需要 sh）")
        else:
            global ssh_argv
            real_argv, far = ssh_argv, os.path.join(root, "far")
            sh = "echo 登录提示; export HOME='%s' AI_SAFE_COPY_HOME='%s'; " % (far, os.path.join(far, "home"))
            os.makedirs(far)
            try:
                ssh_argv = lambda server: ["sh", "-c", sh + REMOTE_CMD]
                there = os.path.join(far, "AiSafe", "cll")
                flow("服务器：", "ssh://u@h" + src, any_default_dst("ssh://u@h" + src), there)
                kept = b"".join(read_bytes(os.path.join(d, f)) for d, _, fs in os.walk(os.path.join(far, "home"))
                                if "backup" not in d.split(os.sep) for f in fs)
                ok("服务器上不留脚本和敏感词", b"def serve" not in kept and "words.dat" not in os.listdir(os.path.join(far, "home"))
                   and not any(json.dumps(w)[1:-1].encode() in kept for w in words[:3]))
                ok("列出服务器目录", remote_call(("u", "h", 22), {"op": "dirs", "path": far})["dirs"] == ["AiSafe", "home"])
                ok("服务器错误可读", raises(lambda: any_plan("ssh://u@h/none"), "没有这个副本"))
                stop, many = threading.Event(), os.path.join(root, "many")
                os.makedirs(many)
                for i in range(2000):
                    with open(os.path.join(many, "%d.php" % i), "w") as f:
                        f.write("<?php\n$password = 'Many_%d';\n" % i)
                ok("停止后服务器不留临时目录", raises(lambda: any_export(
                    "ssh://u@h" + many, "ssh://u@h" + os.path.join(far, "AiSafe", "many"), cancel=stop,
                    progress=lambda stage, i, n: stage == "脱敏" and stop.set()), "已停止") and os.listdir(os.path.dirname(there)) == ["cll"])
                ssh_argv = lambda server: ["sh", "-c", sh + REMOTE_CMD]
                if git:
                    git_flow("服务器流程：", "ssh://u@h", os.path.join(far, "code", "demo"), os.path.join(far, "safe", "demo"))
                ssh_argv = lambda server: ["sh", "-c", "exit 97"]
                ok("缺少 python3 时提示", raises(lambda: any_pending("ssh://u@h/x"), "Python 3.6"))
                ssh_argv = lambda server: ["sh", "-c", "echo 'u@h: Permission denied (publickey).' >&2; exit 255"]
                ok("登录失败时提示", raises(lambda: any_pending("ssh://u@h/x"), "免密"))
            finally:
                ssh_argv = real_argv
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
elif __name__ == "__asc_remote__":
    serve()
