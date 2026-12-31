#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
SshKeyManage —— 一键给多台 Linux 服务器配置 SSH 免密登录（Windows 端运行）。

用法：
  双击运行（GUI）   ssh_key_manage.pyw
  自测              python ssh_key_manage.pyw --selftest

流程（每台服务器）：
  1. 本机没有专用密钥就生成一把 ed25519（~/.ssh/id_ed25519_sshkm，无口令，所有服务器共用）；
  2. 用输入的密码登录一次，把公钥追加到服务器 ~/.ssh/authorized_keys（已存在则跳过）；
  3. 在 ~/.ssh/config 的自动管理区写入 Host 条目（别名 + IP 都能匹配）；
  4. 用 BatchMode（禁止密码）验证免密登录是否生效。

只依赖 Python 标准库 + Windows 自带 OpenSSH（ssh.exe / ssh-keygen.exe）。
密码只在内存中使用一次，通过 SSH_ASKPASS 交给 ssh，不落盘、不写日志、不出现在命令行。
服务器记录按 IP + 端口保存在 %APPDATA%\\SshKeyManage\\hosts.json（不含密码）。

隧道（ssh -R）：把服务器的 127.0.0.1:端口 转发到本机能访问的地址，规则保存在同目录 tunnels.json。
"""

import json
import os
import queue
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

APP_NAME = "SshKeyManage"
ASKPASS_ENV = "SSHKM_ASKPASS_PW"
KEY_NAME = "id_ed25519_sshkm"
LEGACY_KEY_NAME = "id_rsa_sshkm"   # 仅用于勾选「兼容旧服务器」的记录：OpenSSH 6.5 以下不支持 ed25519
# 只对这些服务器放开 ssh-rsa（SHA-1），不放开 ssh-dss；用旧选项名 KeyTypes，新旧 OpenSSH 都认
LEGACY_OPTS = (("HostKeyAlgorithms", "+ssh-rsa"), ("PubkeyAcceptedKeyTypes", "+ssh-rsa"))
MARK_BEGIN = "# >>> SshKeyManage BEGIN (managed by ssh_key_manage.pyw, do not edit) >>>"
MARK_END = "# <<< SshKeyManage END <<<"
SSH_TIMEOUT = 40
CHECK_JOBS = 4

TN_STOP = "未启动"
TN_CONN = "连接中"
TN_OK = "已连接"
TN_RETRY = "重连中"
TN_FAIL = "失败"
TN_RETRY_MIN, TN_RETRY_MAX = 5, 60   # 断线重连间隔（秒），逐次加倍

ST_NONE = "未部署"
ST_OK = "免密正常"
ST_FAIL = "失败"
ST_RUN = "进行中"

CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
CREATE_NEW_CONSOLE = getattr(subprocess, "CREATE_NEW_CONSOLE", 0)

RE_HOST = re.compile(r"^[A-Za-z0-9.:\-]{1,253}$")
RE_USER = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\-]{0,31}\$?$")
RE_ALIAS = re.compile(r"^[A-Za-z0-9_.\-]{1,64}$")
RE_PUBKEY = re.compile(r"^(ssh-ed25519|ssh-rsa) ([A-Za-z0-9+/=]+)( [A-Za-z0-9_.@:\-]*)?$")


def askpass_main(argv):
    """被 ssh 通过 SSH_ASKPASS 调用：只对「密码」类提示返回环境变量里的密码。"""
    prompt = " ".join(argv).lower()
    pw = os.environ.get(ASKPASS_ENV)
    if pw is None or not ("password" in prompt or "passphrase" in prompt or "密码" in prompt):
        return 1
    os.write(1, (pw + "\n").encode("utf-8"))
    return 0


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "--askpass":
    sys.exit(askpass_main(sys.argv[2:]))

try:
    import tkinter as tk
    from tkinter import messagebox, ttk
    from tkinter import font as tkfont
except ImportError:
    tk = None


# ---------------------------------------------------------------------------
# 路径与外部工具
# ---------------------------------------------------------------------------

class KmError(Exception):
    def __init__(self, msg, raw=""):
        super().__init__(msg)
        self.raw = raw            # ssh 原始输出（不含密码），用于日志排查


class HostKeyChanged(KmError):
    def __init__(self, msg, raw="", fingerprint=""):
        super().__init__(msg, raw)
        self.fingerprint = fingerprint


def ssh_dir():
    return os.path.join(os.path.expanduser("~"), ".ssh")


def key_path(legacy=False):
    return os.path.join(ssh_dir(), LEGACY_KEY_NAME if legacy else KEY_NAME)


def legacy_args(legacy):
    return [x for k, v in LEGACY_OPTS for x in ("-o", f"{k}={v}")] if legacy else []


def ssh_config_path():
    return os.path.join(ssh_dir(), "config")


def store_path():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    return os.path.join(base, APP_NAME, "hosts.json")


def find_tool(name):
    """优先用 Windows 自带 OpenSSH（与大多数工具读同一份 ~/.ssh/config），找不到再走 PATH。"""
    if os.name == "nt":
        sysroot = os.environ.get("SystemRoot", r"C:\Windows")
        p = os.path.join(sysroot, "System32", "OpenSSH", name + ".exe")
        if os.path.isfile(p):
            return p
    p = shutil.which(name)
    if p:
        return p
    raise KmError(f"找不到 {name}，请在「设置 → 系统 → 可选功能」安装 OpenSSH 客户端")


def console_python():
    """askpass 需要能写 stdout 的解释器，pythonw 换成同目录的 python.exe。"""
    exe = sys.executable
    d, b = os.path.split(exe)
    if b.lower() == "pythonw.exe":
        cand = os.path.join(d, "python.exe")
        if os.path.isfile(cand):
            return cand
    return exe


def _decode(data):
    return (data or b"").decode("utf-8", errors="replace").replace("\r\n", "\n")


def run(args, input_bytes=None, timeout=SSH_TIMEOUT, env=None):
    """返回 (退出码, 输出)；超时退出码为 None。"""
    try:
        p = subprocess.run(args, input=input_bytes,
                           stdin=None if input_bytes is not None else subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout, env=env, creationflags=CREATE_NO_WINDOW)
        return p.returncode, _decode(p.stdout)
    except subprocess.TimeoutExpired as e:
        return None, _decode(e.output) + f"\n(超过 {timeout} 秒未完成)"
    except OSError as e:
        return -1, f"无法启动 {args[0]}：{e}"


# ---------------------------------------------------------------------------
# 本机文件权限：Windows OpenSSH 要求私钥 / ~/.ssh/config 不能被其他用户访问
# ---------------------------------------------------------------------------

FIXED_MARK = "SSHKM_FIXED_ACL "
_sid_cache = []


def current_user_sid():
    if not _sid_cache:
        rc, out = run(["whoami", "/user", "/fo", "csv", "/nh"], timeout=15)
        m = re.search(r"S-1-5-[0-9\-]+", out or "")
        if not m:
            raise KmError("无法获取当前 Windows 用户 SID", out)
        _sid_cache.append(m.group(0))
    return _sid_cache[0]


def secure_file(path):
    """文件 ACL 改为「仅当前用户 + SYSTEM 完全控制、禁用继承」，属主尽量设为当前用户。"""
    if os.name != "nt":
        os.chmod(path, 0o600)
        return
    import ctypes
    from ctypes import wintypes
    adv = ctypes.WinDLL("advapi32", use_last_error=True)
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    adv.ConvertStringSecurityDescriptorToSecurityDescriptorW.argtypes = [
        wintypes.LPCWSTR, wintypes.DWORD, ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
    adv.GetSecurityDescriptorDacl.argtypes = [ctypes.c_void_p, ctypes.POINTER(wintypes.BOOL),
                                              ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(wintypes.BOOL)]
    adv.GetSecurityDescriptorOwner.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p),
                                               ctypes.POINTER(wintypes.BOOL)]
    adv.SetNamedSecurityInfoW.argtypes = [wintypes.LPWSTR, ctypes.c_int, wintypes.DWORD, ctypes.c_void_p,
                                          ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    adv.SetNamedSecurityInfoW.restype = wintypes.DWORD
    k32.LocalFree.argtypes = [ctypes.c_void_p]
    sid = current_user_sid()
    sd = ctypes.c_void_p()
    if not adv.ConvertStringSecurityDescriptorToSecurityDescriptorW(
            f"O:{sid}D:P(A;;FA;;;{sid})(A;;FA;;;SY)", 1, ctypes.byref(sd), None):
        raise KmError(f"构造权限描述失败（错误码 {ctypes.get_last_error()}）")
    try:
        present, defaulted = wintypes.BOOL(), wintypes.BOOL()
        dacl, owner = ctypes.c_void_p(), ctypes.c_void_p()
        adv.GetSecurityDescriptorDacl(sd, ctypes.byref(present), ctypes.byref(dacl), ctypes.byref(defaulted))
        adv.GetSecurityDescriptorOwner(sd, ctypes.byref(owner), ctypes.byref(defaulted))
        OWNER, DACL, PROTECTED = 0x1, 0x4, 0x80000000
        rc = adv.SetNamedSecurityInfoW(path, 1, OWNER | DACL | PROTECTED, owner, None, dacl, None)
        if rc != 0:   # 没有改属主的权限时，只改 DACL
            rc = adv.SetNamedSecurityInfoW(path, 1, DACL | PROTECTED, None, None, dacl, None)
        if rc != 0:
            raise KmError(f"修改文件权限失败（错误码 {rc}）：{path}")
    finally:
        k32.LocalFree(sd)


PERM_PATTERNS = (re.compile(r"Permissions for '([^']+)' are too open"),
                 re.compile(r"Bad permissions\..*? on file (.+?)\.?\s*$", re.M),
                 re.compile(r"Bad owner or permissions on (.+?)\s*$", re.M))


def _norm(p):
    return os.path.normcase(os.path.abspath(p.strip().strip("'\"").replace("\\\\", "\\").replace("/", "\\")
                                            if os.name == "nt" else p.strip()))


def perm_complaints(out):
    """ssh 输出中被指出权限过宽、且位于 ~/.ssh 下的文件。"""
    base = _norm(ssh_dir()) + os.sep
    found = []
    for pat in PERM_PATTERNS:
        for m in pat.finditer(out or ""):
            p = _norm(m.group(1))
            if p.startswith(base) and os.path.isfile(p) and p not in found:
                found.append(p)
    return found


def run_ssh(args, input_bytes=None, env=None):
    """运行 ssh；若因 ~/.ssh 下文件权限过宽被拒，自动收紧权限后重试一次。"""
    rc, out = run(args, input_bytes=input_bytes, env=env)
    fixed = []
    for p in perm_complaints(out):
        try:
            secure_file(p)
            fixed.append(p)
        except KmError:
            pass
    if fixed:
        rc, out = run(args, input_bytes=input_bytes, env=env)
        out = "".join(f"{FIXED_MARK}{p}\n" for p in fixed) + out
    return rc, out


def raw_tail(out, n=8):
    lines = [l.rstrip() for l in (out or "").splitlines()]
    lines = [l for l in lines if l.strip() and not l.startswith(("@", FIXED_MARK, "Warning: Permanently added"))
             and not l.startswith("SSHKM_")]
    return "\n".join(lines[-n:])


def fixed_paths(out):
    return [l[len(FIXED_MARK):] for l in (out or "").splitlines() if l.startswith(FIXED_MARK)]


# ---------------------------------------------------------------------------
# 本机密钥
# ---------------------------------------------------------------------------

def key_comment():
    raw = f"{os.environ.get('USERNAME', 'user')}@{socket.gethostname()}-sshkm"
    return re.sub(r"[^A-Za-z0-9_.@\-]", "_", raw)


def ensure_key(log=lambda s: None, legacy=False):
    """确保专用密钥存在，返回公钥行。"""
    priv = key_path(legacy)
    pub = priv + ".pub"
    keygen = find_tool("ssh-keygen")
    if not os.path.exists(priv):
        os.makedirs(ssh_dir(), exist_ok=True)
        rc, out = run([keygen, "-q", *(("-t", "rsa", "-b", "3072") if legacy else ("-t", "ed25519")), "-N", "", "-C", key_comment(), "-f", priv], timeout=30)
        if rc != 0 or not os.path.exists(priv):
            raise KmError(f"生成密钥失败：{out.strip()}")
        log(f"已生成本机密钥：{priv}")
    if not os.path.exists(pub):
        rc, out = run([keygen, "-y", "-P", "", "-f", priv], timeout=30)
        if rc != 0:
            raise KmError(f"无法从私钥导出公钥（私钥可能设置了口令）：{out.strip()}")
        with open(pub, "w", encoding="ascii", newline="\n") as f:
            f.write(out.strip() + "\n")
    try:
        secure_file(priv)   # 生成的或已有的私钥都确保只有当前用户可读，否则 Windows OpenSSH 拒用
    except (KmError, OSError) as e:
        log(f"警告：无法收紧私钥权限（{e}），若 ssh 报权限过宽请手动处理")
    with open(pub, encoding="ascii", errors="replace") as f:
        line = f.read().strip()
    if not RE_PUBKEY.match(line):
        raise KmError(f"公钥格式异常：{pub}")
    return line


def pubkey_body(line):
    return line.split()[1]


# ---------------------------------------------------------------------------
# 远程脚本（通过 stdin 交给 `sh -s`，避免登录 shell 差异与引号转义）
# ---------------------------------------------------------------------------

def add_key_script(pub):
    return f"""set -e
umask 077
mkdir -p "$HOME/.ssh"
chmod 700 "$HOME/.ssh"
f="$HOME/.ssh/authorized_keys"
touch "$f"
chmod 600 "$f"
if [ -n "$(find "$HOME" -maxdepth 0 -perm /022 2>/dev/null)" ]; then echo SSHKM_WARN_HOME; fi
if grep -qF '{pubkey_body(pub)}' "$f"; then echo SSHKM_EXISTS; exit 0; fi
if [ -s "$f" ] && [ -n "$(tail -c1 "$f")" ]; then echo >> "$f"; fi
printf '%s\\n' '{pub}' >> "$f"
echo SSHKM_ADDED
"""


def remove_key_script(pub):
    return f"""f="$HOME/.ssh/authorized_keys"
if [ ! -f "$f" ]; then echo SSHKM_REMOVED; exit 0; fi
t="$f.sshkm.$$"
grep -vF '{pubkey_body(pub)}' "$f" > "$t"
cat "$t" > "$f"
rm -f "$t"
echo SSHKM_REMOVED
"""


# ---------------------------------------------------------------------------
# ssh 调用
# ---------------------------------------------------------------------------

ERROR_RULES = [
    (("remote port forwarding failed",), "服务器端口已被占用，或服务器禁止端口转发"),
    (("REMOTE HOST IDENTIFICATION HAS CHANGED", "Host key verification failed"),
     "服务器主机指纹与本机记录不一致（服务器重装过，或存在中间人）。确认是自己的服务器后，点「清除旧指纹」再重试"),
    (("no matching host key type",), "服务器 SSH 版本过旧，新版 OpenSSH 默认拒绝其主机密钥。请勾选「兼容旧服务器」后重试"),
    (("Connection refused",), "连接被拒绝：端口不对，或服务器 sshd 没有运行"),
    (("timed out", "Operation timed out", "超过"), "连接超时：IP/端口不通，或被安全组/防火墙拦截"),
    (("Could not resolve hostname",), "无法解析主机名"),
    (("No route to host", "Network is unreachable"), "网络不可达"),
    (("kex_exchange_identification", "Connection reset", "Connection closed by"),
     "连接被服务器断开（端口可能不是 ssh，或 IP 被 fail2ban 等封禁）"),
    (("UNPROTECTED PRIVATE KEY FILE", "bad permissions", "Bad owner or permissions"),
     "本机 ~/.ssh 下的文件权限过宽，ssh 拒绝使用（自动修复未成功，具体文件见日志里的 ssh 原始输出）"),
]
RE_FINGERPRINT = re.compile(r"SHA256:[A-Za-z0-9+/=]+")


def ssh_failure(out, mode):
    msg = classify(out, mode)
    raw = raw_tail(out)
    if "REMOTE HOST IDENTIFICATION HAS CHANGED" in out:
        m = RE_FINGERPRINT.search(out)
        return HostKeyChanged(msg, raw, m.group(0) if m else "")
    return KmError(msg, raw)


def classify(out, mode):
    for keys, msg in ERROR_RULES:
        if any(k.lower() in out.lower() for k in keys):
            return msg
    if "Permission denied" in out:
        if mode == "password":
            if "Permission denied (publickey)" in out:
                return "服务器禁用了密码登录，无法用密码推送公钥（需先在服务器上开启 PasswordAuthentication）"
            return "密码错误，或该账号不允许密码登录（Ubuntu 默认 PermitRootLogin prohibit-password，禁止 root 用密码登录）"
        return "密钥登录被拒绝：公钥未写入该账号，或服务器禁止该账号密钥登录"
    tail = [l for l in out.strip().splitlines() if l.strip() and not l.startswith("Warning: Permanently added")]
    return tail[-1].strip() if tail else "未知错误（无输出）"


def ssh_common(h):
    return ["-T", "-p", str(h["port"]),
            "-o", "ConnectTimeout=10",
            "-o", "StrictHostKeyChecking=accept-new",
            "-o", "ServerAliveInterval=10", "-o", "ServerAliveCountMax=3",
            *legacy_args(h.get("legacy"))]


def ssh_password(h, script, password):
    """用密码登录执行脚本。密码经 SSH_ASKPASS 传入，不进命令行。"""
    ssh = find_tool("ssh")
    tmp = tempfile.mkdtemp(prefix="sshkm_")
    cmd = os.path.join(tmp, "askpass.cmd")
    try:
        line = f'@"{console_python()}" "{os.path.abspath(__file__)}" --askpass %*\r\n'
        with open(cmd, "w", encoding="mbcs" if os.name == "nt" else "utf-8", newline="") as f:
            f.write(line)
        env = dict(os.environ)
        env.update({"SSH_ASKPASS": cmd, "SSH_ASKPASS_REQUIRE": "force", "DISPLAY": ":0",
                    ASKPASS_ENV: password})
        args = [ssh, *ssh_common(h),
                "-o", "PubkeyAuthentication=no",
                "-o", "PreferredAuthentications=password,keyboard-interactive",
                "-o", "NumberOfPasswordPrompts=1",
                f"{h['user']}@{h['ip']}", "sh -s"]
        return run_ssh(args, input_bytes=script.encode("utf-8"), env=env)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def ssh_key(h, script=None, via_alias=False):
    """只用专用密钥登录（BatchMode，绝不弹密码）。via_alias=True 时走 ~/.ssh/config 的别名，验证配置本身。"""
    ssh = find_tool("ssh")
    batch = ["-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "-o", "StrictHostKeyChecking=accept-new", "-T"]
    if via_alias:
        args = [ssh, *batch, h["alias"]]
    else:
        args = [ssh, *ssh_common(h), "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes",
                "-i", key_path(h.get("legacy")), f"{h['user']}@{h['ip']}"]
    if script is None:
        return run_ssh(args + ["echo SSHKM_OK"])
    return run_ssh(args + ["sh -s"], input_bytes=script.encode("utf-8"))


def known_hosts_name(h):
    return h["ip"] if int(h["port"]) == 22 else f"[{h['ip']}]:{h['port']}"


def clear_host_key(h):
    keygen = find_tool("ssh-keygen")
    return run([keygen, "-R", known_hosts_name(h)], timeout=15)


# ---------------------------------------------------------------------------
# ~/.ssh/config 自动管理区
# ---------------------------------------------------------------------------

def render_block(hosts):
    """同一 IP 只有一条记录时，裸 IP 也作为 Host 名；同 IP 多端口时只用别名，避免 IP 指向不确定。"""
    ip_count, aliases = {}, {h["alias"] for h in hosts}
    for h in hosts:
        ip_count[h["ip"]] = ip_count.get(h["ip"], 0) + 1
    lines = [MARK_BEGIN]
    for h in sorted(hosts, key=lambda x: x["alias"]):
        names = [h["alias"]]
        if h["alias"] != h["ip"] and ip_count[h["ip"]] == 1 and h["ip"] not in aliases:
            names.append(h["ip"])
        lines += [f"Host {' '.join(names)}",
                  f"    HostName {h['ip']}",
                  f"    Port {h['port']}",
                  f"    User {h['user']}",
                  f"    IdentityFile ~/.ssh/{LEGACY_KEY_NAME if h.get('legacy') else KEY_NAME}",
                  "    IdentitiesOnly yes",
                  *(f"    {k} {v}" for k, v in LEGACY_OPTS if h.get("legacy")),
                  "    ServerAliveInterval 30",
                  "    ServerAliveCountMax 3",
                  ""]
    lines.append(MARK_END)
    return "\n".join(lines) + "\n"


def strip_block(text):
    """删掉旧的管理区，其余内容原样保留。"""
    out, inside = [], False
    for line in text.splitlines(keepends=True):
        s = line.strip()
        if s == MARK_BEGIN:
            inside = True
            continue
        if inside:
            if s == MARK_END:
                inside = False
            continue
        out.append(line)
    return "".join(out).lstrip("\r\n")


def merge_config(old_text, hosts):
    """管理区放在文件最前：ssh 配置「先匹配者优先」，避免被用户的 Host * 覆盖。"""
    rest = strip_block(old_text)
    if not hosts:
        return rest
    return render_block(hosts) + ("\n" + rest if rest else "")


def write_ssh_config(hosts):
    path = ssh_config_path()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    old = ""
    if os.path.exists(path):
        with open(path, encoding="utf-8", errors="surrogateescape") as f:
            old = f.read()
    new = merge_config(old, hosts)
    if new == old:
        return
    if old and not os.path.exists(path + ".sshkm.bak"):
        shutil.copyfile(path, path + ".sshkm.bak")   # 首次改动前留一份原始备份
    tmp = path + ".sshkm.tmp"
    with open(tmp, "w", encoding="utf-8", errors="surrogateescape", newline="\n") as f:
        f.write(new)
    os.replace(tmp, path)


# ---------------------------------------------------------------------------
# 服务器记录（按 IP + 端口保存，不含密码；同一 IP 可有多个端口）
# ---------------------------------------------------------------------------

def host_key(ip, port):
    return f"{ip}:{int(port)}"


def alias_taken(alias, ip, others):
    """别名不能与其他记录的别名重复，也不能是另一台服务器的 IP。"""
    return any(alias == o.get("alias") or (alias == o.get("ip") and o.get("ip") != ip) for o in others)


def default_alias(ip, port, others):
    """IP 只有这一条记录时别名就是 IP；同 IP 多端口时用 IP-端口。"""
    cands = [] if any(o.get("ip") == ip for o in others) else [ip]
    cands.append(re.sub(r"[^A-Za-z0-9_.\-]", "-", f"{ip}-{port}"))
    for a in cands:
        if not alias_taken(a, ip, others):
            return a
    return cands[-1]


def validate(ip, port, user, alias):
    ip, user, alias = ip.strip(), user.strip(), (alias or "").strip() or ip.strip()
    if not RE_HOST.match(ip):
        raise KmError("IP/主机名格式不正确")
    try:
        port = int(str(port).strip())
    except ValueError:
        raise KmError("端口必须是数字")
    if not 1 <= port <= 65535:
        raise KmError("端口范围 1-65535")
    if not RE_USER.match(user):
        raise KmError("用户名格式不正确")
    if not RE_ALIAS.match(alias):
        raise KmError("别名只能包含字母、数字、点、下划线、横线")
    return ip, port, user, alias


def clean_remark(text):
    """备注只用于显示，允许中文和符号；换行、制表等控制字符并成空格，最长 64 字。"""
    return " ".join("".join(c if c.isprintable() else " " for c in str(text or "")).split())[:64]


class Store:
    def __init__(self, path=None):
        self.path = path or store_path()
        self.lock = threading.RLock()
        self.hosts = {}
        self.ui = {}
        self._load()

    def _load(self):
        try:
            with open(self.path, encoding="utf-8") as f:
                data = json.load(f)
            for key, h in (data.get("hosts") or {}).items():   # 旧版以 IP 为键，记录里的 ip 字段才是准的
                try:
                    v = validate(str(h.get("ip") or key), h.get("port", 22), h.get("user", ""), h.get("alias", ""))
                except (KmError, AttributeError):
                    continue
                self.hosts[host_key(v[0], v[1])] = {
                    "ip": v[0], "port": v[1], "user": v[2], "alias": v[3],
                    "remark": clean_remark(h.get("remark")),
                    "legacy": h.get("legacy") is True,
                    "deployed": bool(h.get("deployed")),
                    "status": h.get("status") if h.get("status") in (ST_NONE, ST_OK, ST_FAIL) else ST_NONE,
                    "message": str(h.get("message", ""))[:300],
                    "checked_at": int(h.get("checked_at") or 0),
                }
            self.ui = data.get("ui") if isinstance(data.get("ui"), dict) else {}
        except FileNotFoundError:
            pass
        except Exception:
            pass

    def save(self):
        with self.lock:
            data = {"hosts": self.hosts, "ui": self.ui}
            os.makedirs(os.path.dirname(self.path), exist_ok=True)
            tmp = self.path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
            os.replace(tmp, self.path)

    def get(self, key):
        with self.lock:
            h = self.hosts.get(key)
            return dict(h) if h else None

    def all(self):
        with self.lock:
            return [dict(h) for h in sorted(self.hosts.values(), key=lambda x: (x["ip"], x["port"]))]

    def keys(self):
        with self.lock:
            return [host_key(h["ip"], h["port"]) for h in self.all()]

    def upsert(self, ip, port, user, alias, remark=None, legacy=None):
        """按 IP + 端口新增或更新；改端口即新增一条记录，原端口的记录保留。别名留空自动生成；
        remark / legacy 为 None 时保留原值。"""
        ip, port, user, _ = validate(ip, port, user, alias)
        key = host_key(ip, port)
        alias = (alias or "").strip()
        with self.lock:
            h = self.hosts.get(key)
            others = [o for k, o in self.hosts.items() if k != key]
            if not alias:
                auto = (ip, default_alias(ip, port, []), default_alias(ip, port, [{"ip": ip}]))
                keep = h is not None and h["alias"] in auto and not alias_taken(h["alias"], ip, others)
                alias = h["alias"] if keep else default_alias(ip, port, others)
            validate(ip, port, user, alias)
            for other in others:
                if alias_taken(alias, ip, [other]):
                    raise KmError(f"别名「{alias}」已被 {other['ip']}:{other['port']} 使用")
            old_legacy = bool(h and h.get("legacy"))
            legacy = old_legacy if legacy is None else bool(legacy)
            changed = h is not None and (h["user"] != user or old_legacy != legacy)
            if h is None:
                h = {"ip": ip, "port": port, "deployed": False, "status": ST_NONE, "message": "", "checked_at": 0}
                self.hosts[key] = h
            h.update(user=user, alias=alias, legacy=legacy,
                     remark=h.get("remark", "") if remark is None else clean_remark(remark))
            if changed:   # 换了账号或密钥类型，之前的部署结论不再可信
                h.update(deployed=False, status=ST_NONE, message="账号或兼容选项已修改，需重新部署")
            self.save()
            self.sync_config()
            return dict(h)

    def update(self, key, **kw):
        with self.lock:
            if key in self.hosts:
                self.hosts[key].update(kw)
                self.save()

    def delete(self, key):
        with self.lock:
            self.hosts.pop(key, None)
            self.save()
            self.sync_config()

    def sync_config(self):
        with self.lock:
            write_ssh_config([h for h in self.hosts.values() if h["deployed"]])


# ---------------------------------------------------------------------------
# 隧道：服务器 127.0.0.1:端口 -> 本机能访问的目标地址（ssh -R），每条规则一个 ssh 进程
# ---------------------------------------------------------------------------

# 不用 -N：远端 echo 能执行，说明转发已建立（ExitOnForwardFailure）；本程序异常退出时 stdin 关闭，
# cat 随之结束，ssh 不会残留。同时记下服务器端 sshd 进程，断线重连时用来清理仍占着端口的旧连接。
TUNNEL_CMD = 'echo "SSHKM_TUNNEL_OK $PPID $(LC_ALL=C ps -o lstart= -p $PPID)"; exec cat'
RE_TUNNEL_OK = re.compile(r"^SSHKM_TUNNEL_OK(?: (\d+) +([A-Za-z0-9: ]+?))?\s*$")


def tunnel_key(server, rport):
    return f"{server}|{int(rport)}"


def tunnel_target(t):
    return f"[{t['host']}]:{t['port']}" if ":" in t["host"] else f"{t['host']}:{t['port']}"


def validate_tunnel(server, rport, host, port, remark=""):
    host = str(host).strip()
    if not server:
        raise KmError("请选择服务器")
    if not RE_HOST.match(host):
        raise KmError("目标地址格式不正确")
    nums = []
    for name, v in (("服务器端口", rport), ("目标端口", port)):
        try:
            v = int(str(v).strip())
        except ValueError:
            raise KmError(f"{name}必须是数字")
        if not 1 <= v <= 65535:
            raise KmError(f"{name}范围 1-65535")
        nums.append(v)
    return {"server": str(server), "rport": nums[0], "host": host, "port": nums[1], "remark": clean_remark(remark)}


def tunnel_args(h, t):
    """服务器端只监听 127.0.0.1，不对外网开放。"""
    return [find_tool("ssh"), *ssh_common(h), "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes",
            "-i", key_path(h.get("legacy")), "-o", "ExitOnForwardFailure=yes",
            "-R", f"127.0.0.1:{t['rport']}:{tunnel_target(t)}", f"{h['user']}@{h['ip']}", TUNNEL_CMD]


def stale_script(pid, started):
    """只结束启动时间一致的 sshd 进程，避免进程号被复用时误杀。"""
    return f"""case "$(ps -o comm= -p {pid})" in sshd*) ;; *) exit 0;; esac
if [ "$(LC_ALL=C ps -o lstart= -p {pid} | tr -s ' ')" = '{" ".join(started.split())}' ]; then kill {pid} && echo SSHKM_KILLED; fi
"""


class Tunnels:
    """规则保存与后台连接。emit(kind, data) 由工作线程调用，只往界面队列里塞事件。"""

    def __init__(self, store, path=None, emit=lambda kind, data: None):
        self.store, self.emit = store, emit
        self.path = path or os.path.join(os.path.dirname(store.path), "tunnels.json")
        self.lock = threading.RLock()
        self.items = {}
        self.runs = {}       # key -> {"stop": Event, "proc": Popen|None, "status": str, "message": str}
        try:
            with open(self.path, encoding="utf-8") as f:
                rows = json.load(f).get("tunnels")
        except (OSError, ValueError, AttributeError):
            rows = None
        for r in rows if isinstance(rows, list) else []:
            try:
                t = validate_tunnel(r["server"], r["rport"], r["host"], r["port"], r.get("remark"))
            except (KmError, KeyError, TypeError, AttributeError):
                continue
            self.items[tunnel_key(t["server"], t["rport"])] = t

    def save(self):
        os.makedirs(os.path.dirname(self.path), exist_ok=True)
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"tunnels": list(self.items.values())}, f, ensure_ascii=False, indent=2)
        os.replace(tmp, self.path)

    def all(self):
        with self.lock:
            return [(k, dict(t), self.state(k)) for k, t in sorted(
                self.items.items(), key=lambda x: (x[1]["server"], x[1]["rport"]))]

    def of_server(self, server):
        with self.lock:
            return [k for k, t in self.items.items() if t["server"] == server]

    def state(self, key):
        with self.lock:
            r = self.runs.get(key)
            return (r["status"], r["message"]) if r else (TN_STOP, "")

    def active(self, key=None):
        with self.lock:
            keys = [k for k, r in self.runs.items() if r["status"] in (TN_CONN, TN_OK, TN_RETRY)]
            return keys if key is None else key in keys

    def upsert(self, *args):
        """按服务器 + 服务器端口新增或更新。"""
        t = validate_tunnel(*args)
        key = tunnel_key(t["server"], t["rport"])
        with self.lock:
            if self.active(key) and any(t[k] != self.items[key][k] for k in ("host", "port")):
                raise KmError("该隧道正在运行，请先停止")
            self.items[key] = t
            self.save()
        return key

    def delete(self, key):
        self.stop(key)
        with self.lock:
            self.items.pop(key, None)
            self.runs.pop(key, None)
            self.save()

    def start(self, key):
        with self.lock:
            if self.active(key) or key not in self.items:
                return
            r = self.runs[key] = {"stop": threading.Event(), "proc": None, "status": TN_CONN, "message": ""}
            t = dict(self.items[key])
        threading.Thread(target=self._run, args=(r, t), daemon=True).start()

    def stop(self, key):
        with self.lock:
            r = self.runs.get(key)
            if not r:
                return
            r["stop"].set()
            r.update(status=TN_STOP, message="")
            p = r["proc"]
        if p and p.poll() is None:
            try:
                p.terminate()
            except OSError:
                pass

    def stop_all(self):
        for k in self.active():
            self.stop(k)

    def _set(self, r, status, message):
        with self.lock:
            if r["stop"].is_set():
                return
            r.update(status=status, message=message)
        self.emit("tunnel", None)

    def _run(self, r, t):
        tag = f"[隧道 {t['server']} {t['rport']}→{tunnel_target(t)}]"
        log = lambda s: self.emit("log", f"{tag} {s}")  # noqa: E731
        try:
            self._loop(r, t, log)
        except Exception as e:   # 兜底：工作线程异常不能让界面一直显示「连接中」
            self._set(r, TN_FAIL, str(e))
            log(f"失败：{e}")

    def _loop(self, r, t, log):
        stop, peer, connected, delay = r["stop"], None, False, TN_RETRY_MIN
        while not stop.is_set():
            h = self.store.get(t["server"])
            if not h:
                raise KmError("服务器记录不存在")
            if peer:
                rc, out = ssh_key(h, stale_script(*peer))
                if "SSHKM_KILLED" in out:
                    log("已清理服务器上断线残留的旧连接")
                if rc == 0:
                    peer = None
                if stop.is_set():
                    return
            with self.lock:   # 与 stop() 互斥，避免停止后又启动出新进程
                if stop.is_set():
                    return
                p = r["proc"] = subprocess.Popen(
                    tunnel_args(h, t), stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    creationflags=CREATE_NO_WINDOW)
            tail, noted, up = [], {}, False
            for raw in p.stdout:
                line = _decode(raw).strip()
                m = RE_TUNNEL_OK.match(line)
                if m:
                    up = connected = True
                    delay = TN_RETRY_MIN
                    peer = (m.group(1), m.group(2)) if m.group(1) else None
                    try:
                        socket.create_connection((t["host"], t["port"]), 5).close()
                        msg = "隧道已建立"
                    except OSError:
                        msg = f"隧道已建立，但本机连不上 {tunnel_target(t)}"
                    self._set(r, TN_OK, msg)
                    if not stop.is_set():
                        log(msg)
                elif line:
                    tail = (tail + [line])[-30:]
                    if up and time.time() - noted.get(line, 0) > 60:   # 目标连不上时每次访问都会报，限频
                        noted[line] = time.time()
                        log(line)
            p.wait()
            p.stdin.close()
            p.stdout.close()
            if stop.is_set():
                return
            out = "\n".join(tail)
            msg = "连接已断开" if up and not out else classify(out, "key")
            fatal = "Permission denied" in out or "Host key verification failed" in out
            if fatal or not connected:   # 首次就连不上、或密钥/指纹有问题时不反复重试，避免被 fail2ban 封禁
                self._set(r, TN_FAIL, msg)
                log(f"失败：{msg}" + (f"\n    {raw_tail(out)}".replace("\n", "\n    ") if out else ""))
                return
            self._set(r, TN_RETRY, msg)
            log(f"{msg}，{delay} 秒后重连")
            stop.wait(delay)
            delay = min(delay * 2, TN_RETRY_MAX)


# ---------------------------------------------------------------------------
# 业务动作（工作线程里执行，log 只往队列里塞文本）
# ---------------------------------------------------------------------------

def _log_fixed(out, tag, log):
    for p in fixed_paths(out):
        log(f"{tag} 已自动收紧本机文件权限（仅当前用户可访问）：{p}")


def do_deploy(store, key, password, log):
    h = store.get(key)
    tag = f"[{key}]"
    pub = ensure_key(log, h["legacy"])
    if password:
        log(f"{tag} 使用密码登录 {h['user']}@{h['ip']}:{h['port']}，写入公钥…")
        rc, out = ssh_password(h, add_key_script(pub), password)
        _log_fixed(out, tag, log)
        if "SSHKM_ADDED" in out:
            log(f"{tag} 公钥已追加到 ~/.ssh/authorized_keys")
        elif "SSHKM_EXISTS" in out:
            log(f"{tag} 服务器上已有该公钥，跳过追加")
        else:
            raise ssh_failure(out, "password")
        if "SSHKM_WARN_HOME" in out:
            log(f"{tag} 警告：服务器家目录对组/其他用户可写，sshd 的 StrictModes 可能拒绝密钥登录（可在服务器执行 chmod 755 ~）")
    else:
        log(f"{tag} 未填写密码，只检测现有密钥能否登录…")
    store.update(key, deployed=True)
    store.sync_config()
    rc, out = ssh_key(store.get(key), via_alias=True)
    _log_fixed(out, tag, log)
    if rc == 0 and "SSHKM_OK" in out:
        store.update(key, status=ST_OK, message="免密登录已生效", checked_at=int(time.time()))
        log(f"{tag} 验证通过：现在可以直接 ssh {h['alias']}")
        return
    err = ssh_failure(out, "key")
    if isinstance(err, HostKeyChanged):
        raise err
    if not password:
        store.update(key, deployed=False)
        store.sync_config()
        raise KmError(f"密钥登录不可用，请填写密码后再部署（{err}）", err.raw)
    raise KmError(f"公钥已写入但密钥登录验证失败：{err}", err.raw)


def do_check(store, key):
    """返回 (是否正常, 说明, 原始输出摘要)。"""
    h = store.get(key)
    rc, out = ssh_key(h, via_alias=h["deployed"])
    if rc == 0 and "SSHKM_OK" in out:
        return True, "免密登录正常", ""
    return False, classify(out, "key"), raw_tail(out)


def do_remove(store, key, password, log):
    h = store.get(key)
    pub = ensure_key(log, h["legacy"])
    if password:
        rc, out = ssh_password(h, remove_key_script(pub), password)
        mode = "password"
    else:
        rc, out = ssh_key(h, remove_key_script(pub))
        mode = "key"
    _log_fixed(out, f"[{key}]", log)
    if "SSHKM_REMOVED" not in out:
        raise ssh_failure(out, mode)
    store.update(key, deployed=False, status=ST_NONE, message="已从服务器移除公钥", checked_at=int(time.time()))
    store.sync_config()
    log(f"[{key}] 已从服务器 authorized_keys 移除本机公钥，并删除本机 ssh 配置条目")


# ---------------------------------------------------------------------------
# GUI
# ---------------------------------------------------------------------------

def set_dpi_awareness():
    if os.name != "nt":
        return
    try:
        import ctypes
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass


def fmt_time(ts):
    return time.strftime("%m-%d %H:%M", time.localtime(ts)) if ts else ""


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


class TunnelDialog:
    COLS = (("server", "服务器", 230), ("rport", "服务器端口", 90), ("target", "目标地址", 180), ("remark", "备注", 120),
            ("status", "状态", 80), ("message", "说明", 260))

    def __init__(self, app):
        self.app, self.tunnels = app, app.tunnels
        px, pad = app.px, app.gap
        win = self.win = tk.Toplevel(app.root)
        win.title("隧道")
        win.transient(app.root)
        w, h = min(px(1040), win.winfo_screenwidth() - px(32)), min(px(520), win.winfo_screenheight() - px(100))
        x = app.root.winfo_rootx() + (app.root.winfo_width() - w) // 2
        y = app.root.winfo_rooty() + (app.root.winfo_height() - h) // 2
        win.geometry(f"{w}x{h}+{max(0, x)}+{max(0, y)}")
        win.minsize(min(px(820), w), min(px(380), h))

        form = ttk.Frame(win)
        form.pack(fill="x", padx=pad - 6, pady=(pad, 0))
        self.v_server, self.v_rport, self.v_host = tk.StringVar(), tk.StringVar(), tk.StringVar()
        self.v_port, self.v_remark = tk.StringVar(), tk.StringVar()
        self.servers = {self.server_name(s): host_key(s["ip"], s["port"]) for s in app.store.all()}
        for i, (label, var, width) in enumerate((
                ("服务器", self.v_server, 24), ("服务器端口", self.v_rport, 8), ("目标地址", self.v_host, 16),
                ("目标端口", self.v_port, 8), ("备注(可空)", self.v_remark, 14))):
            form.columnconfigure(i, weight=width)
            ttk.Label(form, text=label).grid(row=0, column=i, padx=6, sticky="w")
            e = (ttk.Combobox(form, textvariable=var, values=list(self.servers), state="readonly", width=5) if i == 0
                 else ttk.Entry(form, textvariable=var, width=5))
            e.grid(row=1, column=i, padx=6, pady=(4, 0), sticky="ew")
            e.bind("<Return>", lambda _e: self.save())
        ttk.Button(form, text="保存", style="Primary.TButton", command=self.save).grid(
            row=1, column=5, padx=6, pady=(4, 0))
        picked = app.tree.selection() or list(self.servers.values())
        self.v_server.set(next((n for n, k in self.servers.items() if k == picked[0]), "") if picked else "")

        bar = ttk.Frame(win)
        bar.pack(side="bottom", fill="x", padx=pad, pady=(0, pad))
        for text, cmd in (("启动选中", self.start), ("停止选中", self.stop), ("全部启动", self.start_all),
                          ("全部停止", self.stop_all), ("删除", self.delete)):
            ttk.Button(bar, text=text, command=cmd, style="Danger.TButton" if text == "删除" else "TButton").pack(
                side="left", padx=(0, px(8)))
        tf = card_frame(win)
        tf.pack(fill="both", expand=True, padx=pad, pady=pad)
        self.tree = ttk.Treeview(tf, height=4, columns=[c[0] for c in self.COLS], show="headings", selectmode="extended")
        for key, title, width in self.COLS:
            self.tree.heading(key, text=title, anchor="w")
            self.tree.column(key, width=px(width), stretch=(key == "message"), anchor="w")
        sb = ttk.Scrollbar(tf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=auto_scroll(sb, self.tree, side="right", fill="y"))
        self.tree.pack(side="left", fill="both", expand=True)
        for tag, color in (("ok", "#1a7f37"), ("bad", "#cf222e"), ("run", "#0969da"), ("muted", "#888")):
            self.tree.tag_configure(tag, foreground=color)
        self.tree.bind("<<TreeviewSelect>>", self._on_select)
        self.refresh()

    @staticmethod
    def server_name(h):
        key = host_key(h["ip"], h["port"])
        return f"{h['remark']}  {key}" if h["remark"] else key

    def refresh(self):
        names = {v: k for k, v in self.servers.items()}
        rows = self.tunnels.all()
        for k in set(self.tree.get_children()) - {r[0] for r in rows}:
            self.tree.delete(k)
        for i, (key, t, (status, msg)) in enumerate(rows):   # 原地更新，保留选中和滚动位置
            tag = {TN_OK: "ok", TN_FAIL: "bad", TN_CONN: "run", TN_RETRY: "run"}.get(status, "muted")
            values = (names.get(t["server"], t["server"]), t["rport"], tunnel_target(t), t["remark"], status, msg)
            if self.tree.exists(key):
                self.tree.item(key, values=values, tags=(tag,))
                self.tree.move(key, "", i)
            else:
                self.tree.insert("", i, iid=key, values=values, tags=(tag,))

    def _on_select(self, _e=None):
        sel = self.tree.selection()
        t = self.tunnels.items.get(sel[0]) if len(sel) == 1 else None
        if t:
            self.v_server.set({v: k for k, v in self.servers.items()}.get(t["server"], ""))
            for var, k in ((self.v_rport, "rport"), (self.v_host, "host"), (self.v_port, "port"), (self.v_remark, "remark")):
                var.set(str(t[k]))

    def save(self):
        try:
            key = self.tunnels.upsert(self.servers.get(self.v_server.get(), ""), self.v_rport.get(), self.v_host.get(),
                                      self.v_port.get(), self.v_remark.get())
        except (KmError, OSError) as e:
            messagebox.showerror("保存失败", str(e), parent=self.win)
            return
        self.refresh()
        self.tree.selection_set([key])
        self.tree.see(key)

    def selected(self):
        sel = self.tree.selection()
        if not sel:
            messagebox.showinfo("提示", "请先在列表中选中隧道", parent=self.win)
        return sel

    def start(self, keys=None):
        for k in self.selected() if keys is None else keys:
            self.tunnels.start(k)
        self.refresh()

    def stop(self, keys=None):
        for k in self.selected() if keys is None else keys:
            self.tunnels.stop(k)
        self.refresh()

    def start_all(self):
        self.start(self.tree.get_children())

    def stop_all(self):
        self.stop(self.tree.get_children())

    def delete(self):
        sel = self.selected()
        if not sel or not messagebox.askyesno("确认", f"删除 {len(sel)} 条隧道？", parent=self.win):
            return
        try:
            for k in sel:
                self.tunnels.delete(k)
        except OSError as e:
            messagebox.showerror("删除失败", str(e), parent=self.win)
        self.refresh()


class App:
    COLS = (("ip", "IP", 140), ("port", "端口", 60), ("user", "用户", 90), ("alias", "别名（ssh 名称）", 150),
            ("remark", "备注", 130),
            ("status", "状态", 80), ("checked", "最后检测", 130), ("message", "说明", 360))

    def __init__(self):
        set_dpi_awareness()
        self.root = tk.Tk()
        self.root.title("SSH 免密登录管理")
        self.scale = max(1.0, self.root.winfo_fpixels("1i") / 96.0)
        self.store = Store()
        w = int(self.store.ui.get("width") or 1360)
        hgt = int(self.store.ui.get("height") or 860)
        self.events = queue.Queue()
        self.tunnels = Tunnels(self.store, emit=lambda kind, data: self.events.put((kind, data)))
        self.tunnel_dialog = None
        self.busy = False
        self.running = set()
        self.hostkey_pending = []    # [(ip, 新指纹, 密码)]：本批结束后统一询问是否清除旧指纹重试
        self._setup_style(w, hgt)
        self._build()
        self.refresh()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.after(100, self._poll)
        self._show_env()

    def px(self, v):
        return int(v * self.scale)

    def _setup_style(self, w, hgt):
        # 保持单文件可移植，样式由本文件内的 apply_theme 提供。
        root = self.root
        px = self.px
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        limit_w, limit_h = sw - px(32), sh - px(100)
        root.minsize(min(px(980), limit_w), min(px(710), limit_h))
        width = min(px(w), limit_w)
        height = min(px(hgt), limit_h)
        root.geometry(f"{width}x{height}+{(sw-width)//2}+{max(0, (sh-height-px(50))//2)}")
        compact = limit_h < px(760)
        self.gap = px(10 if compact else 16)
        for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
            tkfont.nametofont(name).configure(family="Microsoft YaHei UI", size=10)
        tkfont.nametofont("TkFixedFont").configure(family="Consolas", size=10)
        apply_theme(root, self.scale, compact)

    def _build(self):
        pad = self.gap
        form = ttk.LabelFrame(self.root, text="服务器信息")
        form.pack(fill="x", padx=pad, pady=(pad, 0))
        self.v_ip, self.v_port = tk.StringVar(), tk.StringVar(value="22")
        self.v_user, self.v_alias, self.v_pw = tk.StringVar(value="root"), tk.StringVar(), tk.StringVar()
        self.v_remark, self.v_legacy = tk.StringVar(), tk.BooleanVar(value=False)
        fields = (("IP", self.v_ip, 18, {}), ("端口", self.v_port, 6, {}), ("用户", self.v_user, 12, {}),
                  ("别名(可空)", self.v_alias, 16, {}), ("备注(可空)", self.v_remark, 16, {}),
                  ("密码", self.v_pw, 18, {"show": "●"}))
        for i, (label, var, width, kw) in enumerate(fields):
            form.columnconfigure(i, weight=width)
            ttk.Label(form, text=label).grid(row=0, column=i, padx=6, sticky="w")
            e = ttk.Entry(form, textvariable=var, width=5, **kw)
            e.grid(row=1, column=i, padx=6, pady=(4, 8), sticky="ew")
            if label == "IP":
                self.e_ip = e
            if label == "密码":
                e.bind("<Return>", lambda _e: self.save_and_deploy())
        btns = ttk.Frame(form)
        btns.grid(row=2, column=0, columnspan=len(fields), sticky="ew", padx=6)
        self.b_deploy = ttk.Button(btns, text="保存并配置免密", style="Primary.TButton", command=self.save_and_deploy)
        self.b_deploy.pack(side="left")
        self.b_save = ttk.Button(btns, text="仅保存", command=self.save_only)
        self.b_save.pack(side="left", padx=(self.px(8), 0))
        ttk.Button(btns, text="清空表单", command=self.clear_form).pack(side="left", padx=(self.px(8), 0))
        ttk.Checkbutton(btns, text="兼容旧服务器", variable=self.v_legacy).pack(side="left", padx=(self.px(16), 0))

        bar = ttk.Frame(self.root)
        bar.pack(fill="x", padx=pad, pady=(pad, 0))
        maintenance = ttk.Frame(self.root)
        maintenance.pack(side="bottom", fill="x", padx=pad, pady=(0, pad))
        ttk.Label(maintenance, text="维护选中服务器", style="Section.TLabel").pack(side="left", padx=(0, pad))
        self.action_buttons = []
        for text, cmd in (("部署选中（用上方密码）", self.deploy_selected), ("检测选中", self.check_selected),
                          ("全部检测", self.check_all), ("打开终端连接", self.open_terminal),
                          ("复制 ssh 命令", self.copy_cmd), ("清除旧指纹", self.clear_fingerprint),
                          ("从服务器移除公钥", self.remove_selected), ("删除记录", self.delete_selected)):
            destructive = cmd in (self.clear_fingerprint, self.remove_selected, self.delete_selected)
            b = ttk.Button(maintenance if destructive else bar, text=text, command=cmd,
                           style="Danger.TButton" if destructive else "TButton")
            b.pack(side="left", padx=(0, self.px(8)))
            self.action_buttons.append(b)
        ttk.Button(bar, text="隧道", command=self.open_tunnels).pack(side="left", padx=(0, self.px(8)))

        self.status = tk.StringVar()
        ttk.Label(self.root, textvariable=self.status, style="Hint.TLabel").pack(
            side="bottom", fill="x", padx=pad, pady=(0, 4))
        mid = ttk.PanedWindow(self.root, orient="vertical")
        mid.pack(fill="both", expand=True, padx=pad, pady=pad)
        tf = card_frame(mid)
        self.tree = ttk.Treeview(tf, height=4, columns=[c[0] for c in self.COLS], show="headings", selectmode="extended")
        for key, title, width in self.COLS:
            self.tree.heading(key, text=title, anchor="w")
            self.tree.column(key, width=self.px(width), stretch=(key == "message"), anchor="w")
        sb = ttk.Scrollbar(tf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=auto_scroll(sb, self.tree, side="right", fill="y"))
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.tag_configure("ok", foreground="#1a7f37")
        self.tree.tag_configure("bad", foreground="#cf222e")
        self.tree.tag_configure("run", foreground="#0969da")
        self.tree.tag_configure("muted", foreground="#888")
        self.tree.bind("<<TreeviewSelect>>", self._on_select)
        self.tree.bind("<Double-1>", lambda _e: self.open_terminal())
        mid.add(tf, weight=3)

        lf = ttk.Frame(mid)
        ttk.Label(lf, text="日志", style="Section.TLabel").pack(anchor="w")
        lc = card_frame(lf)
        lc.pack(fill="both", expand=True)
        self.log_text = tk.Text(lc, height=4, wrap="word", spacing3=self.px(3), font="TkFixedFont", state="disabled")
        lsb = ttk.Scrollbar(lc, orient="vertical", command=self.log_text.yview)
        self.log_text.configure(yscrollcommand=auto_scroll(lsb, self.log_text, side="right", fill="y"))
        self.log_text.pack(side="left", fill="both", expand=True)
        mid.add(lf, weight=1)


    # ---- 工具方法 ----
    def _show_env(self):
        try:
            ssh = find_tool("ssh")
        except KmError as e:
            ssh = str(e)
        self.status.set(f"密钥：{key_path()}    ssh：{ssh}    配置：{ssh_config_path()}")

    def log(self, text):
        self.log_text.configure(state="normal")
        self.log_text.insert("end", time.strftime("%H:%M:%S ") + text + "\n")
        self.log_text.see("end")
        self.log_text.configure(state="disabled")

    def refresh(self):
        sel = set(self.tree.selection())
        self.tree.delete(*self.tree.get_children())
        for h in self.store.all():
            key = host_key(h["ip"], h["port"])
            status = ST_RUN if key in self.running else h["status"]
            tag = {ST_OK: "ok", ST_FAIL: "bad", ST_RUN: "run"}.get(status, "muted")
            self.tree.insert("", "end", iid=key, tags=(tag,), values=(
                h["ip"], h["port"], h["user"], h["alias"], h["remark"], status, fmt_time(h["checked_at"]),
                "进行中…" if key in self.running else h["message"]))
        keep = [i for i in sel if self.tree.exists(i)]
        if keep:
            self.tree.selection_set(keep)

    def selected(self, need=True):
        ips = list(self.tree.selection())
        if need and not ips:
            messagebox.showinfo("提示", "请先在列表中选中服务器", parent=self.root)
        return ips

    def _on_select(self, _e=None):
        ips = self.tree.selection()
        if len(ips) == 1:
            h = self.store.get(ips[0])
            if h:
                self.v_ip.set(h["ip"])
                self.v_port.set(str(h["port"]))
                self.v_user.set(h["user"])
                auto = (h["ip"], default_alias(h["ip"], h["port"], [{"ip": h["ip"]}]))
                self.v_alias.set("" if h["alias"] in auto else h["alias"])
                self.v_remark.set(h["remark"])
                self.v_legacy.set(h["legacy"])

    def clear_form(self):
        self.v_ip.set("")
        self.v_port.set("22")
        self.v_user.set("root")
        self.v_alias.set("")
        self.v_remark.set("")
        self.v_legacy.set(False)
        self.v_pw.set("")
        self.tree.selection_remove(*self.tree.selection())
        self.e_ip.focus_set()

    def _set_busy(self, busy):
        self.busy = busy
        state = "disabled" if busy else "normal"
        for b in [self.b_deploy, self.b_save] + self.action_buttons:
            b.configure(state=state)

    def _start(self, ips, worker, title):
        if self.busy:
            return
        self._set_busy(True)
        self.running = set(ips)
        self.refresh()
        self.log(f"—— {title} ——")

        def wrap():
            try:
                worker()
            except Exception as e:   # 兜底：工作线程异常不能拖垮界面
                self.events.put(("log", f"内部错误：{e}"))
            finally:
                self.events.put(("done", None))
        threading.Thread(target=wrap, daemon=True).start()

    def _save_form(self):
        try:
            h = self.store.upsert(self.v_ip.get(), self.v_port.get(), self.v_user.get(), self.v_alias.get(),
                                  self.v_remark.get(), self.v_legacy.get())
        except KmError as e:
            messagebox.showerror("输入有误", str(e), parent=self.root)
            return None
        except OSError as e:
            messagebox.showerror("保存失败", str(e), parent=self.root)
            return None
        key = host_key(h["ip"], h["port"])
        self.refresh()
        self.tree.selection_set([key])
        self.tree.see(key)
        h["key"] = key
        return h

    # ---- 动作 ----
    def save_only(self):
        h = self._save_form()
        if h:
            self.log(f"[{h['key']}] 已保存（{h['user']}@{h['ip']}:{h['port']}，别名 {h['alias']}）")

    def save_and_deploy(self):
        if self.busy:
            return
        h = self._save_form()
        if h:
            self._deploy([h["key"]])

    def deploy_selected(self):
        ips = self.selected()
        if ips:
            self._deploy(ips)

    def _log_raw(self, ip, raw):
        """工作线程调用：把 ssh 原始输出摘要放进日志，便于排查。"""
        if raw:
            self.events.put(("log", f"[{ip}] ssh 原始输出：\n    " + raw.replace("\n", "\n    ")))

    def _deploy(self, ips, password=None):
        if password is None:
            password = self.v_pw.get()
            self.v_pw.set("")

        def worker():
            for ip in ips:
                try:
                    do_deploy(self.store, ip, password, lambda s: self.events.put(("log", s)))
                except HostKeyChanged as e:
                    self.store.update(ip, status=ST_FAIL, message=str(e), checked_at=int(time.time()))
                    self.events.put(("log", f"[{ip}] 失败：{e}"))
                    self._log_raw(ip, e.raw)
                    self.events.put(("hostkey", (ip, e.fingerprint, password)))
                except KmError as e:
                    self.store.update(ip, status=ST_FAIL, message=str(e), checked_at=int(time.time()))
                    self.events.put(("log", f"[{ip}] 失败：{e}"))
                    self._log_raw(ip, e.raw)
                except OSError as e:
                    self.store.update(ip, status=ST_FAIL, message=f"本机文件操作失败：{e}")
                    self.events.put(("log", f"[{ip}] 本机文件操作失败：{e}"))
                self.events.put(("row_done", ip))
        self._start(ips, worker, f"配置免密（{len(ips)} 台）")

    def check_selected(self):
        ips = self.selected()
        if ips:
            self._check(ips)

    def check_all(self):
        ips = self.store.keys()
        if ips:
            self._check(ips)

    def _check(self, ips):
        def one(ip):
            try:
                ok, msg, raw = do_check(self.store, ip)
            except KmError as e:
                ok, msg, raw = False, str(e), e.raw
            self.store.update(ip, status=ST_OK if ok else (ST_FAIL if self.store.get(ip)["deployed"] else ST_NONE),
                              message=msg, checked_at=int(time.time()))
            self.events.put(("log", f"[{ip}] {'正常' if ok else '不可用'}：{msg}"))
            self._log_raw(ip, raw)
            self.events.put(("row_done", ip))

        def worker():
            with ThreadPoolExecutor(max_workers=CHECK_JOBS) as ex:
                list(ex.map(one, ips))
        self._start(ips, worker, f"检测免密登录（{len(ips)} 台）")

    def remove_selected(self):
        ips = self.selected()
        if not ips:
            return
        if not messagebox.askyesno("确认", f"将从 {len(ips)} 台服务器的 authorized_keys 中删除本机公钥，"
                                         "并删除本机 ssh 配置条目。之后再登录需要密码。\n继续？", parent=self.root):
            return
        password = self.v_pw.get()
        self.v_pw.set("")

        def worker():
            for ip in ips:
                try:
                    do_remove(self.store, ip, password, lambda s: self.events.put(("log", s)))
                except KmError as e:
                    self.store.update(ip, status=ST_FAIL, message=f"移除失败：{e}")
                    self.events.put(("log", f"[{ip}] 移除失败：{e}"))
                    self._log_raw(ip, e.raw)
                self.events.put(("row_done", ip))
        self._start(ips, worker, "移除服务器公钥")

    def delete_selected(self):
        ips = self.selected()
        if not ips:
            return
        tunnels = [k for ip in ips for k in self.tunnels.of_server(ip)]
        extra = f"，以及 {len(tunnels)} 条隧道" if tunnels else ""
        if not messagebox.askyesno("确认", f"删除 {len(ips)} 条记录及其本机 ssh 配置条目{extra}？\n"
                                         "不会改动服务器。",
                                   parent=self.root):
            return
        for ip in ips:
            try:
                for k in self.tunnels.of_server(ip):
                    self.tunnels.delete(k)
                self.store.delete(ip)
                self.log(f"[{ip}] 已删除记录")
            except OSError as e:
                self.log(f"[{ip}] 删除失败：{e}")
        self.refresh()

    def clear_fingerprint(self):
        ips = self.selected()
        if not ips:
            return
        if not messagebox.askyesno("确认", "清除本机 known_hosts 中这些服务器的旧指纹？",
                                   parent=self.root):
            return
        for ip in ips:
            h = self.store.get(ip)
            try:
                rc, out = clear_host_key(h)
                self.log(f"[{ip}] 清除指纹 {known_hosts_name(h)}：{'完成' if rc == 0 else out.strip()}")
            except KmError as e:
                self.log(f"[{ip}] {e}")

    def _ssh_target(self, h):
        if h["deployed"]:
            return h["alias"]
        return " ".join([*legacy_args(h["legacy"]), "-p", str(h["port"]), f"{h['user']}@{h['ip']}"])

    def copy_cmd(self):
        ips = self.selected()
        if not ips:
            return
        text = "\n".join("ssh " + self._ssh_target(self.store.get(ip)) for ip in ips)
        self.root.clipboard_clear()
        self.root.clipboard_append(text)
        self.log(f"已复制：{text.replace(chr(10), ' ; ')}")

    def open_terminal(self):
        ips = self.selected()
        if not ips:
            return
        try:
            ssh = find_tool("ssh")
        except KmError as e:
            messagebox.showerror("错误", str(e), parent=self.root)
            return
        for ip in ips[:5]:
            h = self.store.get(ip)
            args = [ssh, h["alias"]] if h["deployed"] else [
                ssh, *legacy_args(h["legacy"]), "-p", str(h["port"]), f"{h['user']}@{h['ip']}"]
            try:
                subprocess.Popen(args, creationflags=CREATE_NEW_CONSOLE)
            except OSError as e:
                self.log(f"[{ip}] 打开终端失败：{e}")

    def open_tunnels(self):
        if self.tunnel_dialog and self.tunnel_dialog.win.winfo_exists():
            self.tunnel_dialog.win.destroy()   # 重新打开以取得最新的服务器列表；隧道在后台不受影响
        self.tunnel_dialog = TunnelDialog(self)

    # ---- 事件循环 ----
    def _poll(self):
        try:
            while True:
                kind, data = self.events.get_nowait()
                if kind == "log":
                    self.log(data)
                elif kind == "row_done":
                    self.running.discard(data)
                    self.refresh()
                elif kind == "tunnel":
                    if self.tunnel_dialog and self.tunnel_dialog.win.winfo_exists():
                        self.tunnel_dialog.refresh()
                elif kind == "hostkey":
                    self.hostkey_pending.append(data)
                elif kind == "done":
                    self.running.clear()
                    self._set_busy(False)
                    self.refresh()
                    if self.hostkey_pending:
                        pending, self.hostkey_pending = self.hostkey_pending, []
                        self.root.after(50, lambda p=pending: self._ask_hostkey(p))
        except queue.Empty:
            pass
        self.root.after(100, self._poll)

    def _ask_hostkey(self, pending):
        """主机指纹变化：展示新指纹，用户确认后清除旧指纹并用原密码重试（密码只留在内存）。"""
        lines = "\n".join(f"  {ip}    新指纹 {fp or '(未知)'}" for ip, fp, _pw in pending)
        ok = messagebox.askyesno(
            "服务器主机指纹已变化",
            f"以下服务器的主机指纹与本机 known_hosts 记录不一致：\n\n{lines}\n\n"
            "确认是自己的服务器，清除旧指纹并重试吗？",
            icon="warning", parent=self.root)
        if not ok:
            self.log("已取消：保留旧指纹，未重试")
            return
        groups = {}
        for ip, _fp, pw in pending:
            h = self.store.get(ip)
            if not h:
                continue
            try:
                rc, out = clear_host_key(h)
                self.log(f"[{ip}] 已清除旧指纹 {known_hosts_name(h)}" if rc == 0 else f"[{ip}] 清除旧指纹失败：{out.strip()}")
            except KmError as e:
                self.log(f"[{ip}] {e}")
                continue
            groups.setdefault(pw, []).append(ip)
        for pw, ips in groups.items():   # 同一批次密码相同，通常只有一组
            self._deploy(ips, password=pw)
            break

    def on_close(self):
        n = len(self.tunnels.active())
        if n and not messagebox.askyesno("确认", f"{n} 条隧道正在运行，退出后会断开。\n退出？", parent=self.root):
            return
        self.tunnels.stop_all()
        try:
            self.store.ui.update(width=int(self.root.winfo_width() / self.scale),
                                 height=int(self.root.winfo_height() / self.scale))
            self.store.save()
        except Exception:
            pass
        self.root.destroy()

    def run(self):
        self.root.mainloop()


# ---------------------------------------------------------------------------
# 自测：不连任何服务器，只验证本机可验证的部分
# ---------------------------------------------------------------------------

def selftest():
    global ssh_dir
    failures = []

    def check(name, cond):
        print(("PASS " if cond else "FAIL ") + name)
        if not cond:
            failures.append(name)

    tmp = tempfile.mkdtemp(prefix="sshkm_test_")
    real_ssh_dir = ssh_dir
    ssh_dir = lambda: os.path.join(tmp, ".ssh")  # noqa: E731
    try:
        # 1. 输入校验
        check("validate ok", validate(" 10.0.0.1 ", "2222", "root", "") == ("10.0.0.1", 2222, "root", "10.0.0.1"))
        for bad in (("1.1.1.1;rm", 22, "root", ""), ("1.1.1.1", 70000, "root", ""), ("1.1.1.1", 22, "ro ot", ""),
                    ("1.1.1.1", 22, "root", "a b")):
            try:
                validate(*bad)
                check(f"validate reject {bad}", False)
            except KmError:
                check(f"validate reject {bad}", True)

        # 2. 生成密钥
        pub = ensure_key()
        check("keygen", RE_PUBKEY.match(pub) is not None and os.path.exists(key_path()))
        check("keygen idempotent", ensure_key() == pub)

        # 3. ssh config 管理区：保留用户内容、幂等、放在最前、删除干净
        user_cfg = "Host *\n    ServerAliveInterval 60\n\nHost old\n    HostName 1.2.3.4\n"
        hosts = [{"ip": "10.0.0.1", "port": 22, "user": "root", "alias": "web1"},
                 {"ip": "10.0.0.2", "port": 2222, "user": "ubuntu", "alias": "10.0.0.2"}]
        merged = merge_config(user_cfg, hosts)
        check("config prepended", merged.startswith(MARK_BEGIN))
        check("config keeps user", merged.endswith(user_cfg))
        check("config idempotent", merge_config(merged, hosts) == merged)
        check("config host line", "Host web1 10.0.0.1\n" in merged and "Host 10.0.0.2\n" in merged)
        check("config remove", merge_config(merged, []) == user_cfg)
        os.makedirs(ssh_dir(), exist_ok=True)
        with open(ssh_config_path(), "w", encoding="utf-8") as f:
            f.write(user_cfg)
        write_ssh_config(hosts)
        with open(ssh_config_path(), encoding="utf-8") as f:
            check("config file written", f.read() == merged)
        check("config backup", os.path.exists(ssh_config_path() + ".sshkm.bak"))
        ssh = find_tool("ssh")
        rc, out = run([ssh, "-G", "-F", ssh_config_path(), "web1"], timeout=15)
        check("ssh -G parses alias", rc == 0 and "hostname 10.0.0.1" in out and "identitiesonly yes" in out)
        rc, out = run([ssh, "-G", "-F", ssh_config_path(), "10.0.0.2"], timeout=15)
        check("ssh -G parses ip", rc == 0 and "port 2222" in out and "user ubuntu" in out)

        # 4. Store：按 IP + 端口保存、不含密码、别名冲突、改账号后重置部署状态
        st = Store(os.path.join(tmp, "hosts.json"))
        st.upsert("10.0.0.1", 22, "root", "web1")
        try:
            st.upsert("10.0.0.3", 22, "root", "web1")
            check("alias conflict", False)
        except KmError:
            check("alias conflict", True)
        st.update("10.0.0.1:22", deployed=True, status=ST_OK)
        st.upsert("10.0.0.1", 22, "ubuntu", "web1")
        check("user change resets", st.get("10.0.0.1:22")["deployed"] is False)
        with open(st.path, encoding="utf-8") as f:
            check("no password stored", "password" not in f.read().lower())
        check("store reload", Store(st.path).get("10.0.0.1:22")["user"] == "ubuntu")

        # 4a. 备注：可用中文和符号，改备注不影响免密状态，不写入 ssh config
        st.update("10.0.0.1:22", deployed=True, status=ST_OK)
        rh = st.upsert("10.0.0.1", 22, "ubuntu", "web1", " 澳大利亚(我的)\n")
        check("remark saved", rh["remark"] == "澳大利亚(我的)" and rh["deployed"] and rh["status"] == ST_OK)
        check("remark reload", Store(st.path).get("10.0.0.1:22")["remark"] == "澳大利亚(我的)")
        check("remark kept when omitted", st.upsert("10.0.0.1", 22, "ubuntu", "web1")["remark"] == "澳大利亚(我的)")
        check("remark not in ssh config", "澳大利亚" not in render_block([st.get("10.0.0.1:22")]))
        check("remark cleared", st.upsert("10.0.0.1", 22, "ubuntu", "web1", "")["remark"] == "")

        # 4aa. 兼容旧服务器：单独的 RSA 密钥，只对勾选的服务器放开 ssh-rsa
        rsa = ensure_key(legacy=True)
        check("legacy rsa key", rsa.startswith("ssh-rsa ") and ensure_key().startswith("ssh-ed25519 "))
        st.update("10.0.0.1:22", deployed=True, status=ST_OK)
        check("legacy toggle resets", st.upsert("10.0.0.1", 22, "ubuntu", "web1", legacy=True)["deployed"] is False)
        check("legacy reload and kept", Store(st.path).get("10.0.0.1:22")["legacy"]
              and st.upsert("10.0.0.1", 22, "ubuntu", "web1")["legacy"])
        lh = st.get("10.0.0.1:22")
        check("legacy args", "HostKeyAlgorithms=+ssh-rsa" in ssh_common(lh)
              and not any("ssh-rsa" in a for a in ssh_common(hosts[0])))
        lcfg = os.path.join(tmp, "legacy_config")
        with open(lcfg, "w", encoding="utf-8") as f:
            f.write(render_block([lh, hosts[1]]))
        rc, out = run([ssh, "-G", "-F", lcfg, "web1"], timeout=15)
        check("legacy config", rc == 0 and LEGACY_KEY_NAME in out and any(
            l.startswith("hostkeyalgorithms ") and "ssh-rsa" in l.split(" ", 1)[1].split(",") for l in out.splitlines()))
        rc, out = run([ssh, "-G", "-F", lcfg, "10.0.0.2"], timeout=15)
        check("legacy not leaked", rc == 0 and LEGACY_KEY_NAME not in out and KEY_NAME in out)
        check("legacy error hint", "兼容旧服务器" in classify(
            "Unable to negotiate with 1.1.1.1 port 22: no matching host key type found. Their offer: ssh-rsa,ssh-dss", "password"))

        # 4b. 同一 IP 多端口：各自一条记录，别名自动区分，ssh config 里裸 IP 不再指向其中某一台
        st.upsert("10.0.0.9", 2222, "admin", "")
        st.upsert("10.0.0.9", 2224, "admin", "")
        check("multi port kept", [h["port"] for h in st.all() if h["ip"] == "10.0.0.9"] == [2222, 2224])
        check("multi port aliases", (st.get("10.0.0.9:2222")["alias"], st.get("10.0.0.9:2224")["alias"])
              == ("10.0.0.9", "10.0.0.9-2224"))
        st.upsert("10.0.0.9", 2224, "admin", "")
        check("auto alias stable", st.get("10.0.0.9:2224")["alias"] == "10.0.0.9-2224")
        try:
            st.upsert("10.0.0.9", 2225, "admin", "10.0.0.9-2224")
            check("multi port alias conflict", False)
        except KmError:
            check("multi port alias conflict", True)
        mp = [{"ip": "10.0.0.9", "port": 2222, "user": "admin", "alias": "a2222"},
              {"ip": "10.0.0.9", "port": 2224, "user": "admin", "alias": "a2224"}]
        blk = render_block(mp)
        check("multi port no bare ip", "Host a2222\n" in blk and "Host a2224\n" in blk and "10.0.0.9\n    HostName" not in blk)
        legacy = os.path.join(tmp, "legacy.json")
        with open(legacy, "w", encoding="utf-8") as f:
            json.dump({"hosts": {"10.0.0.7": {"ip": "10.0.0.7", "port": 2222, "user": "admin", "alias": "10.0.0.7",
                                              "deployed": True, "status": ST_OK}}}, f)
        lg = Store(legacy)
        check("legacy ip key migrates", lg.get("10.0.0.7:2222") is not None and lg.get("10.0.0.7:2222")["deployed"])

        # 5. askpass：用带口令的私钥驱动 Windows ssh-keygen 走 SSH_ASKPASS，验证密码传递链路
        enc = os.path.join(tmp, "enc_key")
        secret = 'p@ss w"d 中文'
        keygen = find_tool("ssh-keygen")
        rc, _ = run([keygen, "-q", "-t", "ed25519", "-N", secret, "-C", "t", "-f", enc], timeout=30)
        cmd = os.path.join(tmp, "askpass.cmd")
        with open(cmd, "w", encoding="mbcs" if os.name == "nt" else "utf-8", newline="") as f:
            f.write(f'@"{console_python()}" "{os.path.abspath(__file__)}" --askpass %*\r\n')
        env = dict(os.environ, SSH_ASKPASS=cmd, SSH_ASKPASS_REQUIRE="force", DISPLAY=":0")
        env[ASKPASS_ENV] = secret
        rc2, out = run([keygen, "-y", "-f", enc], env=env, timeout=30)
        check("askpass passes password", rc == 0 and rc2 == 0 and out.startswith("ssh-ed25519"))
        env[ASKPASS_ENV] = "wrong"
        rc3, _ = run([keygen, "-y", "-f", enc], env=env, timeout=30)
        check("askpass wrong password fails", rc3 != 0)

        # 6. 远程脚本里不能出现会破坏单引号的字符
        check("script quoting", "'" not in pub and add_key_script(pub).count("'") == 6)

        # 7. 错误分类
        check("classify hostkey", "指纹" in classify("@@@ WARNING: REMOTE HOST IDENTIFICATION HAS CHANGED! @@@", "key"))
        check("classify pw", "密码错误" in classify("root@1.1.1.1: Permission denied (publickey,password).", "password"))
        check("classify refused", "拒绝" in classify("ssh: connect to host 1.1.1.1 port 22: Connection refused", "key"))

        # 8. 指纹变化识别为 HostKeyChanged 并提取新指纹
        hk = ssh_failure("@@@ WARNING: REMOTE HOST IDENTIFICATION HAS CHANGED! @@@\n"
                         "The fingerprint for the ED25519 key sent by the remote host is\nSHA256:abc+/9=.\n"
                         "Host key verification failed.\n", "password")
        check("hostkey exception", isinstance(hk, HostKeyChanged) and hk.fingerprint == "SHA256:abc+/9=")

        # 9. 权限过宽：解析 ssh 报出的文件，且只认 ~/.ssh 下的文件
        if os.name == "nt":
            kp = key_path()
            sample = (f"Bad permissions. Try removing permissions for user: BUILTIN\\Users (S-1-5-32-545) "
                      f"on file {kp.replace(os.sep, '/')}.\nPermissions for 'C:\\Windows\\win.ini' are too open.\n")
            check("perm parse", perm_complaints(sample) == [_norm(kp)])
            run(["icacls", kp, "/grant", "*S-1-5-32-545:(R)"], timeout=15)   # 人为放宽：Users 可读
            rc, out = run([keygen, "-y", "-f", kp], timeout=30)
            check("bad acl rejected by ssh", rc != 0 and ("UNPROTECTED" in out or "Bad permissions" in out))
            check("perm parse real output", perm_complaints(out) == [_norm(kp)])
            secure_file(kp)
            rc, out = run([keygen, "-y", "-f", kp], timeout=30)
            check("secure_file fixes acl", rc == 0 and out.startswith("ssh-ed25519"))

        # 9a. 隧道：校验、命令行只监听 127.0.0.1、保存重载、连不上时给出失败状态且不反复重试
        for bad in (("", 1, "h", 1), ("s", 0, "h", 1), ("s", "x", "h", 1), ("s", 1, "h;rm", 1), ("s", 1, "-h h", 1),
                    ("s", 1, "h", 65536)):
            try:
                validate_tunnel(*bad)
                check(f"tunnel reject {bad}", False)
            except KmError:
                check(f"tunnel reject {bad}", True)
        st.upsert("127.0.0.1", 1, "root", "tn")
        tn = Tunnels(st, os.path.join(tmp, "tunnels.json"))
        tkey = tn.upsert("127.0.0.1:1", "16666", " 10.0.0.3 ", "6666", "库")
        targs = tunnel_args(st.get("127.0.0.1:1"), tn.items[tkey])
        check("tunnel args", targs[targs.index("-R") + 1] == "127.0.0.1:16666:10.0.0.3:6666"
              and "ExitOnForwardFailure=yes" in targs and "BatchMode=yes" in targs)
        check("tunnel ipv6", tunnel_target({"host": "::1", "port": 5}) == "[::1]:5")
        check("tunnel reload", Tunnels(st, tn.path).items == tn.items and len(tn.items) == 1)
        check("tunnel ok line", RE_TUNNEL_OK.match("SSHKM_TUNNEL_OK 12 Thu Dec 31 09:00:00 2026").groups()
              == ("12", "Thu Dec 31 09:00:00 2026") and RE_TUNNEL_OK.match("SSHKM_TUNNEL_OK").group(1) is None)
        check("tunnel port busy", "占用" in classify("Error: remote port forwarding failed for listen port 1", "key"))
        tn.start(tkey)
        end = time.time() + 20
        while tn.active(tkey) and time.time() < end:
            time.sleep(0.1)
        check("tunnel unreachable fails", tn.state(tkey)[0] == TN_FAIL and "拒绝" in tn.state(tkey)[1])
        tn.delete(tkey)
        check("tunnel delete", Tunnels(st, tn.path).items == {})

        # 10. 连接不存在的端口：应快速失败且不挂起
        h = {"ip": "127.0.0.1", "port": 1, "user": "root", "alias": "x"}
        rc, out = ssh_password(h, "echo hi\n", "x")
        check("unreachable fails fast", rc not in (0, None) and "拒绝" in classify(out, "password"))
    finally:
        ssh_dir = real_ssh_dir
        shutil.rmtree(tmp, ignore_errors=True)
    print("ALL PASS" if not failures else f"{len(failures)} FAILED")
    return 1 if failures else 0


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "--selftest":
        return selftest()
    if tk is None:
        print("未找到 tkinter，无法启动图形界面")
        return 2
    App().run()
    return 0


if __name__ == "__main__":
    sys.exit(main())
