#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
RemoteFiles —— 用已保存的 SSH 密钥浏览和管理服务器上的文件（Windows 端运行）。

用法：
  双击运行（GUI）   remote_files.pyw
  自测              python remote_files.pyw --selftest

服务器列表读取 ssh_key_manage.pyw / batch_git_pull.pyw 共用的记录
%APPDATA%\\SshKeyManage\\hosts.json（只读，不改写），用 ~/.ssh/id_ed25519_sshkm 免密登录，不接触密码。

只依赖 Python 标准库 + Windows 自带 OpenSSH（ssh.exe）。文件操作走 SFTP 协议（v3）：
由 `ssh -s sftp` 建立加密通道，本文件实现协议客户端；服务器内复制用远端 cp。
"""

import json
import math
import os
import posixpath
import queue
import re
import shlex
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from collections import deque

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
    from tkinter import font as tkfont
except ImportError:
    tk = None

APP_NAME = "RemoteFiles"
APP_TITLE = "服务器文件管理"
KM_APP_NAME = "SshKeyManage"
KEY_NAME = "id_ed25519_sshkm"
LEGACY_KEY_NAME = "id_rsa_sshkm"   # 仅用于勾选「兼容旧服务器」的记录：OpenSSH 6.5 以下不支持 ed25519
# 只对这些服务器放开 ssh-rsa（SHA-1），不放开 ssh-dss；用旧选项名 KeyTypes，新旧 OpenSSH 都认
LEGACY_OPTS = (("HostKeyAlgorithms", "+ssh-rsa"), ("PubkeyAcceptedKeyTypes", "+ssh-rsa"))
CONNECT_TIMEOUT = 30
CHUNK = 32768                  # 单个 SFTP 读写请求的字节数（各服务器都支持的上限）
WINDOW = 64                    # 同时在途的请求数，决定高延迟链路上的吞吐
MAX_PACKET = 1 << 20
MAX_EDIT = 2 * 1024 * 1024     # 内置编辑器可打开的最大文件
PART_SUFFIX = ".rfpart"        # 传输中的临时文件后缀，完成后改名为正式文件

CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
CREATE_NEW_CONSOLE = getattr(subprocess, "CREATE_NEW_CONSOLE", 0)

RE_HOST = re.compile(r"^[A-Za-z0-9.:][A-Za-z0-9.:\-]{0,252}$")
RE_USER = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\-]{0,31}\$?$")

# 删除、移动、重命名这些目录会让服务器无法工作，一律拒绝
PROTECTED = frozenset("/" + n for n in (
    "", "bin", "boot", "dev", "etc", "home", "lib", "lib32", "lib64", "libx32", "opt", "proc", "root",
    "run", "sbin", "srv", "sys", "tmp", "usr", "var", "usr/bin", "usr/lib", "usr/lib64", "usr/sbin", "var/lib"))


class RfError(Exception):
    """可直接展示给用户的错误。"""


class ConnLost(RfError):
    """连接失败或已断开。"""


class Cancelled(Exception):
    pass


class SftpError(RfError):
    TEXT = {2: "文件或目录不存在", 3: "权限不足", 5: "协议错误", 8: "服务器不支持该操作"}

    def __init__(self, code, msg=""):
        self.code = code
        text = self.TEXT.get(code)
        if not text:
            text = "操作失败" + (f"（{msg}）" if msg and msg != "Failure" else "")
        super().__init__(text)


# ---------------------------------------------------------------------------
# 本机路径、服务器记录、配置
# ---------------------------------------------------------------------------

def key_path(legacy=False):
    return os.path.join(os.path.expanduser("~"), ".ssh", LEGACY_KEY_NAME if legacy else KEY_NAME)


def legacy_args(legacy):
    return [x for k, v in LEGACY_OPTS for x in ("-o", f"{k}={v}")] if legacy else []


def _appdata(*parts):
    return os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), *parts)


def km_store_path():
    return _appdata(KM_APP_NAME, "hosts.json")


def config_path():
    return _appdata(APP_NAME, "config.json")


def find_ssh():
    if os.name == "nt":
        p = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "OpenSSH", "ssh.exe")
        if os.path.isfile(p):
            return p
    p = shutil.which("ssh")
    if p:
        return p
    raise RfError("找不到 ssh，请在「设置 → 系统 → 可选功能」安装 OpenSSH 客户端")


class Host:
    def __init__(self, ip, port, user, alias="", remark="", legacy=False):
        self.ip, self.port, self.user, self.alias = ip, port, user, alias or ip
        self.key = f"{user}@{ip}:{port}"
        self.legacy = legacy
        self.name = remark or self.alias    # 界面显示名：优先用备注

    @property
    def label(self):
        return self.key if self.name == self.ip else f"{self.name}（{self.key}）"


def load_hosts(path=None):
    """读取共用的服务器记录；格式不合法的条目跳过，避免异常内容进入 ssh 命令行。"""
    try:
        with open(path or km_store_path(), encoding="utf-8") as f:
            items = json.load(f).get("hosts") or {}
    except FileNotFoundError:
        return []
    except (OSError, ValueError, AttributeError) as e:
        raise RfError(f"读取服务器记录失败：{e}")
    hosts = []
    for key, h in items.items() if isinstance(items, dict) else ():
        try:
            ip, user, port = str(h.get("ip") or key), str(h.get("user", "")), int(h.get("port", 22))
            alias = str(h.get("alias") or "")
            remark = " ".join(str(h.get("remark") or "").split())[:64]
        except (AttributeError, TypeError, ValueError):
            continue
        if RE_HOST.match(ip) and RE_USER.match(user) and 1 <= port <= 65535:
            hosts.append(Host(ip, port, user, alias, remark, h.get("legacy") is True))
    return sorted(hosts, key=lambda x: (x.alias.lower(), x.port))


def load_config(path=None):
    cfg = {"width": 1360, "height": 860, "tree_width": 360, "show_hidden": True, "local_dir": "", "last_paths": {}}
    try:
        with open(path or config_path(), encoding="utf-8") as f:
            data = json.load(f)
        for k, v in cfg.items():
            if type(data.get(k)) is type(v):
                cfg[k] = data[k]
    except (OSError, ValueError, AttributeError):
        pass
    cfg["last_paths"] = {k: v for k, v in cfg["last_paths"].items() if isinstance(v, str) and v.startswith("/")}
    cfg["width"], cfg["height"] = max(600, cfg["width"]), max(400, cfg["height"])
    cfg["tree_width"] = min(max(160, cfg["tree_width"]), 1200)
    return cfg


def save_config(cfg, path=None):
    path = path or config_path()
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)
    os.replace(tmp, path)


# ---------------------------------------------------------------------------
# ssh 命令行与错误说明
# ---------------------------------------------------------------------------

def ssh_args(host):
    """只用专用密钥登录；BatchMode 保证不会等待任何输入。"""
    return [find_ssh(), "-T", "-p", str(host.port), "-i", key_path(host.legacy), *legacy_args(host.legacy),
            "-o", "IdentitiesOnly=yes", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10",
            "-o", "StrictHostKeyChecking=accept-new", "-o", "LogLevel=ERROR",
            "-o", "ServerAliveInterval=10", "-o", "ServerAliveCountMax=3"]


def sftp_argv(host):
    return [*ssh_args(host), "-s", f"{host.user}@{host.ip}", "sftp"]


def shell_argv(host):
    return [*ssh_args(host), f"{host.user}@{host.ip}", "sh -s"]


SSH_ERRORS = [
    (("REMOTE HOST IDENTIFICATION HAS CHANGED", "Host key verification failed"),
     "服务器主机指纹与本机记录不一致，请确认后在「SSH 免密登录管理」中清除旧指纹"),
    (("UNPROTECTED PRIVATE KEY FILE", "bad permissions", "Bad owner or permissions"),
     "本机 ~/.ssh 下的文件权限过宽，ssh 拒绝使用，请在「SSH 免密登录管理」中检测该服务器以自动修复"),
    (("Permission denied",), "密钥登录被拒绝，请先在「SSH 免密登录管理」中配置免密"),
    (("no matching host key type",), "服务器 SSH 版本过旧，新版 OpenSSH 默认拒绝其主机密钥。请在「SSH 免密登录管理」里为它勾选「兼容旧服务器」并配置免密后重试"),
    (("Connection refused",), "连接被拒绝：端口不对，或服务器 sshd 没有运行"),
    (("timed out",), "连接超时：IP/端口不通，或被安全组/防火墙拦截"),
    (("Could not resolve hostname",), "无法解析主机名"),
    (("No route to host", "Network is unreachable"), "网络不可达"),
    (("subsystem request failed",), "服务器未启用 SFTP（sshd_config 中的 Subsystem sftp）"),
    (("Connection reset", "Connection closed", "kex_exchange_identification"), "连接被服务器断开"),
]


def explain_ssh(err):
    for keys, msg in SSH_ERRORS:
        if any(k.lower() in err.lower() for k in keys):
            return msg
    lines = [x.strip() for x in err.splitlines() if x.strip()]
    return lines[-1] if lines else "连接已断开"


# ---------------------------------------------------------------------------
# 远端路径与文件名（服务器文件名是任意字节，用 surrogateescape 无损往返）
# ---------------------------------------------------------------------------

def _b(s):
    return s if isinstance(s, bytes) else s.encode("utf-8", "surrogateescape")


def _s(b):
    return b.decode("utf-8", "surrogateescape")


def show(name):
    """用于显示：非 UTF-8 字节和控制字符替换成可见占位符，防止界面错乱或伪装文件名。"""
    text = _b(name).decode("utf-8", "replace")
    return re.sub(r"[\x00-\x1f\x7f\u200e\u200f\u202a-\u202e\u2066-\u2069]", "\ufffd", text)


def rjoin(d, name):
    return posixpath.join(d, name)


def check_name(name):
    if not name or name in (".", "..") or "/" in name or "\x00" in name:
        raise RfError("名称不能为空，也不能包含 /")
    if len(_b(name)) > 255:
        raise RfError("名称过长")
    return name


def check_not_protected(path):
    if posixpath.normpath("/" + path.lstrip("/")) in PROTECTED:
        raise RfError(f"系统目录，已拒绝：{path}")


_RESERVED = re.compile(r"^(con|prn|aux|nul|com[0-9]|lpt[0-9])(\..*)?$", re.I)


def local_name(name, used=None):
    """服务器文件名 -> 合法的 Windows 文件名；同时杜绝借 / \\ .. 写到目标目录之外。
    used 记录同目录已用的名字，处理仅大小写不同或替换后重名的文件。"""
    n = _b(name).decode("utf-8", "replace")
    n = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", n).rstrip(". ") or "_"
    if _RESERVED.match(n):
        n = "_" + n
    if used is not None:
        stem, ext = os.path.splitext(n)
        i = 2
        while n.casefold() in used:
            n = f"{stem} ({i}){ext}"
            i += 1
        used.add(n.casefold())
    return n


def long_path(p):
    """Windows 上加 \\\\?\\ 前缀，支持超过 260 字符的深层目录。"""
    if os.name != "nt" or p.startswith("\\\\?\\"):
        return p
    p = os.path.abspath(p)
    return "\\\\?\\UNC\\" + p[2:] if p.startswith("\\\\") else "\\\\?\\" + p


def is_local_link(p):
    """符号链接或 Windows 目录联接：递归上传时不进入，避免循环。"""
    if os.path.islink(p):
        return True
    if os.name != "nt":
        return False
    try:
        return bool(os.lstat(p).st_file_attributes & 0x400)   # FILE_ATTRIBUTE_REPARSE_POINT
    except OSError:
        return False


def fmt_size(n):
    if n is None:
        return ""
    if n < 1024:
        return f"{n} B"
    for unit in ("KB", "MB", "GB", "TB"):
        n /= 1024
        if n < 1024 or unit == "TB":
            return f"{n:.1f} {unit}"


# ---------------------------------------------------------------------------
# SFTP v3 客户端
# ---------------------------------------------------------------------------

INIT, VERSION, OPEN, CLOSE, READ, WRITE, LSTAT, FSTAT, SETSTAT, FSETSTAT, OPENDIR, READDIR, REMOVE, MKDIR, \
    RMDIR, REALPATH, STAT, RENAME, READLINK, SYMLINK = range(1, 21)
STATUS, HANDLE, DATA, NAME, ATTRS = range(101, 106)
EXTENDED = 200
F_READ, F_WRITE, F_CREAT, F_TRUNC, F_EXCL = 0x01, 0x02, 0x08, 0x10, 0x20
POSIX_RENAME = b"posix-rename@openssh.com"


class Attrs:
    size = uid = gid = mode = mtime = None

    @property
    def is_dir(self):
        return self.mode is not None and stat.S_ISDIR(self.mode)

    @property
    def is_link(self):
        return self.mode is not None and stat.S_ISLNK(self.mode)

    @property
    def is_file(self):
        return self.mode is None or stat.S_ISREG(self.mode)


class Entry:
    """目录中的一项。attrs 是链接自身的属性；target 是链接指向对象的属性（失效链接为 None）。"""

    def __init__(self, name, attrs, owner=""):
        self.name, self.attrs, self.owner = name, attrs, owner
        self.target = None

    @property
    def opens_as_dir(self):
        return self.attrs.is_dir or (self.target is not None and self.target.is_dir)


class Reader:
    def __init__(self, data):
        self.d, self.i = data, 0

    def _un(self, fmt, n):
        if self.i + n > len(self.d):
            raise ConnLost("服务器返回了不完整的数据")
        v = struct.unpack_from(fmt, self.d, self.i)[0]
        self.i += n
        return v

    def u32(self):
        return self._un(">I", 4)

    def u64(self):
        return self._un(">Q", 8)

    def str(self):
        n = self.u32()
        if self.i + n > len(self.d):
            raise ConnLost("服务器返回了不完整的数据")
        v = self.d[self.i:self.i + n]
        self.i += n
        return v

    def attrs(self):
        a, flags = Attrs(), self.u32()
        if flags & 1:
            a.size = self.u64()
        if flags & 2:
            a.uid, a.gid = self.u32(), self.u32()
        if flags & 4:
            a.mode = self.u32()
        if flags & 8:
            self.u32()
            a.mtime = self.u32()
        if flags & 0x80000000:
            for _ in range(self.u32()):
                self.str()
                self.str()
        return a


def pstr(s):
    s = _b(s)
    return struct.pack(">I", len(s)) + s


def pattrs(mode=None, mtime=None, owner=None, size=None):
    flags, body = 0, b""
    if size is not None:
        flags |= 1
        body += struct.pack(">Q", size)
    if owner is not None:
        flags |= 2
        body += struct.pack(">II", *owner)
    if mode is not None:
        flags |= 4
        body += struct.pack(">I", mode)
    if mtime is not None:
        flags |= 8
        t = min(max(int(mtime), 0), 0xFFFFFFFF)
        body += struct.pack(">II", t, t)
    return struct.pack(">I", flags) + body


class Slot:
    """一个在途请求。"""
    __slots__ = ("ev", "type", "data")

    def __init__(self):
        self.ev, self.type, self.data = threading.Event(), None, None


class Sftp:
    """线程安全：请求带编号并发发送，由读线程按编号分发应答。"""

    def __init__(self, argv):
        self._lock = threading.Lock()         # 保护 _pending / _next / _dead
        self._send_lock = threading.Lock()
        self._pending, self._next, self._dead = {}, 1, None
        self._err = b""
        try:
            self.proc = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, creationflags=CREATE_NO_WINDOW)
        except OSError as e:
            raise ConnLost(f"无法启动 ssh：{e}")
        self._hello = Slot()
        self._err_thread = threading.Thread(target=self._read_err, daemon=True)
        self._err_thread.start()
        threading.Thread(target=self._read_loop, daemon=True).start()
        self.extensions = {}
        try:
            self._send(struct.pack(">BI", INIT, 3))
            if not self._hello.ev.wait(CONNECT_TIMEOUT):
                raise ConnLost("连接超时")
            if self._hello.type is None:
                raise ConnLost(self._dead)
            r = Reader(self._hello.data)
            r.u32()
            while r.i < len(r.d):
                k = r.str()
                self.extensions[k] = r.str()
        except BaseException:
            self.close()
            raise

    # ---- 通道 ----
    def _read_err(self):
        try:
            for line in self.proc.stderr:
                self._err = (self._err + line)[-8192:]
        except (OSError, ValueError):
            pass

    def _read_loop(self):
        reason = None
        try:
            out = self.proc.stdout
            while True:
                head = out.read(4)
                if len(head) < 4:
                    break
                n = struct.unpack(">I", head)[0]
                if not 1 <= n <= MAX_PACKET:
                    reason = "服务器返回的不是 SFTP 数据（登录脚本如 .bashrc 可能有输出）"
                    break
                body = out.read(n)
                if len(body) < n:
                    break
                if body[0] == VERSION:
                    slot, data = self._hello, body[1:]
                elif n >= 5:
                    with self._lock:
                        slot = self._pending.pop(struct.unpack_from(">I", body, 1)[0], None)
                    data = body[5:]
                else:
                    continue
                if slot:
                    slot.type, slot.data = body[0], data
                    slot.ev.set()
        except (OSError, ValueError):
            pass
        if reason is None:
            self._err_thread.join(2)
            reason = explain_ssh(self._err.decode("utf-8", "replace"))
        with self._lock:
            self._dead = self._dead or reason
            slots, self._pending = list(self._pending.values()), {}
        for s in (*slots, self._hello):
            s.ev.set()
        self._kill()

    def _kill(self):
        try:
            self.proc.kill()
        except OSError:
            pass

    @property
    def alive(self):
        return self._dead is None

    def close(self):
        with self._lock:
            self._dead = self._dead or "连接已关闭"
        self._kill()
        try:
            self.proc.wait(5)
        except subprocess.TimeoutExpired:
            pass

    def _send(self, body):
        try:
            with self._send_lock:
                self.proc.stdin.write(struct.pack(">I", len(body)) + body)
                self.proc.stdin.flush()
        except (OSError, ValueError):
            self._hello.ev.wait(5)       # 等读线程得出断开原因
            raise ConnLost(self._dead or "连接已断开")

    def send(self, op, payload):
        slot = Slot()
        with self._lock:
            if self._dead:
                raise ConnLost(self._dead)
            rid, self._next = self._next, (self._next + 1) & 0xFFFFFFFF
            self._pending[rid] = slot
        self._send(struct.pack(">BI", op, rid) + payload)
        return slot

    def wait(self, slot, token=None):
        """等应答；STATUS 非 0 抛 SftpError。断线由 ssh 的 ServerAlive 检测，不会无限等待。"""
        while True:
            if token and token.is_set():   # 先查取消：高速链路上应答总是立即就绪
                raise Cancelled()
            if slot.ev.wait(0.2 if token else None):
                break
        if slot.type is None:
            raise ConnLost(self._dead or "连接已断开")
        r = Reader(slot.data)
        if slot.type == STATUS:
            code = r.u32()
            if code:
                raise SftpError(code, r.str().decode("utf-8", "replace") if r.i < len(r.d) else "")
        return r

    def call(self, op, payload, token=None):
        return self.wait(self.send(op, payload), token)

    # ---- 基本操作 ----
    def realpath(self, path):
        r = self.call(REALPATH, pstr(path))
        r.u32()
        return _s(r.str())

    def stat(self, path):
        return self.call(STAT, pstr(path)).attrs()

    def lstat(self, path):
        return self.call(LSTAT, pstr(path)).attrs()

    def exists(self, path):
        try:
            self.lstat(path)
            return True
        except SftpError as e:
            if e.code == 2:
                return False
            raise

    def setstat(self, path, **kw):
        self.call(SETSTAT, pstr(path) + pattrs(**kw))

    def mkdir(self, path, mode=None):
        self.call(MKDIR, pstr(path) + pattrs(mode=mode))

    def readlink(self, path):
        r = self.call(READLINK, pstr(path))
        r.u32()
        return _s(r.str())

    def symlink(self, target, path):
        """OpenSSH 的参数顺序与协议草案相反：先目标、后链接路径。"""
        self.call(SYMLINK, pstr(target) + pstr(path))

    def rmdir(self, path):
        self.call(RMDIR, pstr(path))

    def remove(self, path):
        self.call(REMOVE, pstr(path))

    def rename(self, src, dst):
        """不覆盖已有目标。"""
        if self.exists(dst):
            raise RfError(f"目标已存在：{show(dst)}")
        self.call(RENAME, pstr(src) + pstr(dst))

    def replace(self, src, dst):
        """覆盖式改名；服务器支持时是原子操作。"""
        if POSIX_RENAME in self.extensions:
            self.call(EXTENDED, pstr(POSIX_RENAME) + pstr(src) + pstr(dst))
            return
        try:
            self.remove(dst)
        except SftpError as e:
            if e.code != 2:
                raise
        self.call(RENAME, pstr(src) + pstr(dst))

    def open(self, path, flags, mode=None):
        return self.call(OPEN, pstr(path) + struct.pack(">I", flags) + pattrs(mode=mode)).str()

    def close_handle(self, h):
        self.call(CLOSE, pstr(h))

    def listdir(self, path, token=None, follow=False):
        """follow=True 时并发查询符号链接的目标，供界面判断能否进入。"""
        h = self.call(OPENDIR, pstr(path), token).str()
        out = []
        try:
            while True:
                try:
                    r = self.call(READDIR, pstr(h), token)
                except SftpError as e:
                    if e.code == 1:
                        break
                    raise
                for _ in range(r.u32()):
                    name, longname, attrs = _s(r.str()), r.str(), r.attrs()
                    if name in (".", "..") or "/" in name or not name:
                        continue
                    f = longname.decode("utf-8", "replace").split(None, 4)
                    out.append(Entry(name, attrs, f"{f[2]}:{f[3]}" if len(f) == 5 else ""))
        finally:
            self._close_quietly(h)
        if follow:
            links = [e for e in out if e.attrs.is_link]
            for i in range(0, len(links), WINDOW):
                batch = [(e, self.send(STAT, pstr(rjoin(path, e.name)))) for e in links[i:i + WINDOW]]
                for e, slot in batch:
                    try:
                        e.target = self.wait(slot, token).attrs()
                    except SftpError:
                        pass
        return out

    def _close_quietly(self, h):
        try:
            self.send(CLOSE, pstr(h))
        except ConnLost:
            pass

    # ---- 流水线读写 ----
    def read_to(self, path, write, token=None, progress=None, limit=None):
        """读完整个文件，依次交给 write()；返回字节数。以 EOF 为准，兼容 /proc 这类大小为 0 的文件。"""
        h = self.open(path, F_READ)
        try:
            size = self.call(FSTAT, pstr(h)).attrs().size or 0
            q, off, total = deque(), 0, 0

            def ask(o, n):
                return o, n, self.send(READ, pstr(h) + struct.pack(">QI", o, n))
            while True:
                while len(q) < WINDOW and (off < size or not q):
                    q.append(ask(off, CHUNK))
                    off += CHUNK
                o, n, slot = q.popleft()
                try:
                    data = self.wait(slot, token).str()
                except SftpError as e:
                    if e.code == 1:
                        break
                    raise
                if len(data) > n:
                    raise ConnLost("服务器返回了异常数据")
                if len(data) < n:          # 短读：补读剩余部分，保持顺序
                    q.appendleft(ask(o + len(data), n - len(data)))
                write(data)
                total += len(data)
                if progress:
                    progress(len(data))
                if limit is not None and total > limit:
                    raise RfError("文件过大")
            if total < size:
                raise RfError("文件在读取过程中被截断")
            return total
        finally:
            self._close_quietly(h)

    def write_from(self, path, read, flags, token=None, progress=None, truncate=False, mode=None):
        """read(n) 返回空表示结束。truncate=True 时写完再截断到新长度（覆盖原文件用）。"""
        with Writer(self, path, flags, token, progress, mode) as w:
            while True:
                data = read(CHUNK)
                if not data:
                    break
                w.write(data)
            w.finish(truncate)
            return w.off


class Writer:
    """流水线写文件：write() 逐块推入，finish() 等全部确认并关闭；未 finish 就退出视为中止。"""

    def __init__(self, sftp, path, flags, token=None, progress=None, mode=None):
        self.s, self.token, self.progress = sftp, token, progress
        self.q, self.off, self.done = deque(), 0, False
        self.h = sftp.open(path, flags, mode)

    def __enter__(self):
        return self

    def __exit__(self, *_exc):
        if not self.done:
            self.s._close_quietly(self.h)

    def _ack(self):
        n, slot = self.q.popleft()
        self.s.wait(slot, self.token)
        if self.progress:
            self.progress(n)

    def write(self, data):
        if not data:
            return
        if len(self.q) >= WINDOW:
            self._ack()
        self.q.append((len(data), self.s.send(WRITE, pstr(self.h) + struct.pack(">Q", self.off) + pstr(data))))
        self.off += len(data)

    def finish(self, truncate=False):
        while self.q:
            self._ack()
        if truncate:
            self.s.call(FSETSTAT, pstr(self.h) + pattrs(size=self.off))
        self.done = True
        self.s.close_handle(self.h)        # 关闭时才报的写入错误（如配额）不能丢


# ---------------------------------------------------------------------------
# 服务器连接：浏览与传输各用一条通道，大文件传输时浏览不受影响
# ---------------------------------------------------------------------------

class Server:
    def __init__(self, host):
        self.host = host
        self.closed = False
        self._chan = {}
        self._locks = {"browse": threading.Lock(), "transfer": threading.Lock()}

    def _sftp_argv(self):
        return sftp_argv(self.host)

    def _shell_argv(self):
        return shell_argv(self.host)

    def sftp(self, kind="browse"):
        with self._locks[kind]:
            c = self._chan.get(kind)
            if c is None or not c.alive:
                if self.closed:
                    raise ConnLost("连接已关闭")
                c = self._chan[kind] = Sftp(self._sftp_argv())
            return c

    def close(self):
        self.closed = True
        for c in list(self._chan.values()):
            c.close()

    def shell(self, command, token):
        """在服务器上执行一条命令。ssh 断开或取消时，远端进程也会被终止。"""
        script = ("{ exec 3<&0\n" + command + " 3<&- & p=$!\n"
                  "(cat <&3 >/dev/null; kill $p) >/dev/null 2>&1 & w=$!\n"
                  "wait $p; r=$?; kill $w 2>/dev/null; exit $r; }\n")
        try:
            p = subprocess.Popen(self._shell_argv(), stdin=subprocess.PIPE, stdout=subprocess.DEVNULL,
                                 stderr=subprocess.PIPE, creationflags=CREATE_NO_WINDOW)
        except OSError as e:
            raise ConnLost(f"无法启动 ssh：{e}")
        err = []
        t = threading.Thread(target=lambda: err.append(p.stderr.read()), daemon=True)
        t.start()
        try:
            try:
                p.stdin.write(_b(script))
                p.stdin.flush()            # 保持打开：关闭 stdin 即通知远端终止
            except OSError:
                pass
            while True:
                try:
                    rc = p.wait(0.2)
                    break
                except subprocess.TimeoutExpired:
                    if token.is_set():
                        raise Cancelled()
            t.join(5)
            text = b"".join(err).decode("utf-8", "replace").strip()
            if rc == 255:
                raise ConnLost(explain_ssh(text))
            if rc:
                raise RfError(show(text.splitlines()[-1]) if text else f"命令失败（退出码 {rc}）")
        finally:
            try:
                p.stdin.close()
            except OSError:
                pass
            try:
                p.wait(2)
            except subprocess.TimeoutExpired:
                p.kill()


# ---------------------------------------------------------------------------
# 批量任务（在任务线程里执行）
# ---------------------------------------------------------------------------

class Job:
    """一次任务的取消信号、进度与结果。单项失败不中断其余项，最后如实汇总。"""

    def __init__(self):
        self.token = threading.Event()
        self.done = 0
        self.bytes = 0
        self.total = 0           # 总字节数，0 = 未知
        self.current = ""
        self.errors = []
        self.skipped = []

    def check(self):
        if self.token.is_set():
            raise Cancelled()

    def add_bytes(self, n):
        self.bytes += n

    def fail(self, path, e):
        self.errors.append(f"{show(path)}：{e}")

    def skip(self, path, why):
        self.skipped.append(f"{show(path)}：{why}")


def _part_name(directory, name):
    return rjoin(directory, f".{uuid.uuid4().hex[:12]}{PART_SUFFIX}")


def upload(server, locals_, rdir, job, overwrite=False):
    s = server.sftp("transfer")

    def measure(p):
        job.check()
        if os.path.isdir(p):
            if not is_local_link(p):
                for n in os.listdir(p):
                    measure(os.path.join(p, n))
        else:
            job.total += os.path.getsize(p)

    def put_file(src, dst):
        old = None
        try:
            if s.lstat(dst).is_link:
                dst = s.realpath(dst)      # 覆盖链接指向的文件，保留链接本身
            old = s.stat(dst)
        except SftpError as e:
            if e.code != 2:
                raise
        if old is not None:
            if old.is_dir:
                raise RfError("服务器上已有同名目录")
            if not overwrite:
                job.skip(dst, "已存在")
                return
        part = _part_name(posixpath.dirname(dst), posixpath.basename(dst))
        try:
            with open(src, "rb") as f:
                mtime = os.fstat(f.fileno()).st_mtime
                s.write_from(part, f.read, F_WRITE | F_CREAT | F_EXCL, job.token, job.add_bytes,
                             mode=None if old is None else 0o600)   # 原文件可能是私密的，完成后再恢复权限
            if old is not None:
                if old.uid is not None:
                    try:
                        s.setstat(part, owner=(old.uid, old.gid))
                    except SftpError:
                        pass               # 非 root 改不了属主，属正常情况
                if old.mode is not None:
                    s.setstat(part, mode=stat.S_IMODE(old.mode))
            s.setstat(part, mtime=mtime)
            if old is not None:
                s.replace(part, dst)
            else:
                s.rename(part, dst)
        except BaseException:
            try:
                s.remove(part)
            except RfError:
                pass
            raise
        job.done += 1

    def put(src, dst):
        job.check()
        job.current = show(posixpath.basename(dst))
        try:
            if not os.path.isdir(src):
                if not os.path.isfile(src):
                    job.skip(src, "不是普通文件")
                    return
                put_file(src, dst)
                return
            if is_local_link(src):
                job.skip(src, "目录链接")
                return
            names = sorted(os.listdir(src))
            try:
                if not s.stat(dst).is_dir:
                    raise RfError("服务器上已有同名文件")
            except SftpError as e:
                if e.code != 2:
                    raise
                s.mkdir(dst)
        except ConnLost:
            raise
        except (RfError, OSError, ValueError) as e:
            job.fail(src, e)
            return
        for n in names:
            put(os.path.join(src, n), rjoin(dst, n))

    paths = [long_path(p) for p in locals_]
    for p in paths:
        try:
            measure(p)
        except OSError:
            pass                           # 真正的错误在上传该项时报告
    for p in paths:
        put(p, rjoin(rdir, os.path.basename(p.rstrip("\\/"))))


def download(server, items, ldir, job, overwrite=False):
    """items: [(远端路径, 是否目录, 大小)]。"""
    s = server.sftp("transfer")
    if not any(d for _p, d, _n in items):
        job.total = sum(n or 0 for _p, _d, n in items)     # 含目录时不预先遍历，只显示已传输量

    def get_file(src, dst):
        if os.path.isdir(dst):
            raise RfError("本机已有同名目录")
        if os.path.lexists(dst) and not overwrite:
            job.skip(src, "本机已存在")
            return
        a = s.stat(src)
        if not a.is_file:
            job.skip(src, "不是普通文件")
            return
        part = os.path.join(os.path.dirname(dst), uuid.uuid4().hex[:12] + PART_SUFFIX)
        try:
            with open(part, "xb") as f:
                s.read_to(src, f.write, job.token, job.add_bytes)
            if a.mtime:
                os.utime(part, (a.mtime, a.mtime))
            os.replace(part, dst)
        except BaseException:
            try:
                os.remove(part)
            except OSError:
                pass
            raise
        job.done += 1

    def get(src, is_dir, dst):
        job.check()
        job.current = show(posixpath.basename(src))
        try:
            if not is_dir:
                get_file(src, dst)
                return
            entries = s.listdir(src, job.token, follow=True)
            os.makedirs(dst, exist_ok=True)
        except ConnLost:
            raise
        except (RfError, OSError) as e:
            job.fail(src, e)
            return
        used = set()
        for e in sorted(entries, key=lambda x: x.name):
            p = rjoin(src, e.name)
            if e.attrs.is_link and e.opens_as_dir:
                job.skip(p, "目录链接")
                continue
            get(p, e.attrs.is_dir, os.path.join(dst, local_name(e.name, used)))

    used = set()
    root = long_path(ldir)
    for path, is_dir, _size in items:
        get(path, is_dir, os.path.join(root, local_name(posixpath.basename(path), used)))


def delete(server, items, job):
    """items: [(远端路径, 是否真实目录)]。符号链接只删链接本身，绝不进入其目标。"""
    s = server.sftp("transfer")
    for p, _d in items:
        check_not_protected(p)

    def flush(batch):
        ok = True
        for p, slot in batch:
            try:
                s.wait(slot)
                job.done += 1
            except SftpError as e:
                job.fail(p, e)
                ok = False
        return ok

    def rm_files(paths):
        ok = True
        for i in range(0, len(paths), WINDOW):
            job.check()
            job.current = show(posixpath.basename(paths[i]))
            ok = flush([(p, s.send(REMOVE, pstr(p))) for p in paths[i:i + WINDOW]]) and ok
        return ok

    def rm_dir(path):
        job.check()
        try:
            entries = s.listdir(path, job.token)
        except SftpError as e:
            job.fail(path, e)
            return False
        ok = rm_files([rjoin(path, e.name) for e in entries if not e.attrs.is_dir])
        for e in entries:
            if e.attrs.is_dir:
                ok = rm_dir(rjoin(path, e.name)) and ok
        if not ok:
            return False                   # 子项失败已记录，不再重复报「目录非空」
        return flush([(path, s.send(RMDIR, pstr(path)))])

    rm_files([p for p, d in items if not d])
    for p, d in items:
        if d:
            rm_dir(p)


def copy_name(name, is_dir, taken):
    """资源管理器式的副本名：a.txt -> a - 副本.txt -> a - 副本 (2).txt"""
    if name not in taken:
        return name
    stem, ext = (name, "") if is_dir else posixpath.splitext(name)
    i = 1
    while True:
        n = f"{stem} - 副本{'' if i == 1 else f' ({i})'}{ext}"
        if n not in taken:
            return n
        i += 1


def paste(server, items, rdir, move, job):
    """服务器内复制/移动，不经过本机。items: [(路径, 是否目录)]。
    永不覆盖：复制遇重名自动改名，移动遇重名报错。"""
    s = server.sftp("transfer")
    taken = {e.name for e in s.listdir(rdir, job.token)}
    for src, is_dir in items:
        job.check()
        name = posixpath.basename(src)
        job.current = show(name)
        try:
            if is_dir and (rdir + "/").startswith(src.rstrip("/") + "/"):
                raise RfError("目标目录是源目录本身或其子目录")
            if move:
                check_not_protected(src)
                if posixpath.dirname(src) == rdir:
                    continue
                if name in taken:
                    raise RfError("目标目录已有同名项")
                dst = rjoin(rdir, name)
                try:
                    s.rename(src, dst)
                except SftpError as e:
                    if e.code != 4:
                        raise
                    # 跨文件系统时 rename 不可用，交给 mv
                    server.shell(f"mv -n -- {shlex.quote(src)} {shlex.quote(dst)}", job.token)
                    if s.exists(src):
                        raise RfError("移动未完成，源文件仍在")
            else:
                name = copy_name(name, is_dir, taken)
                server.shell(f"cp -a -- {shlex.quote(src)} {shlex.quote(rjoin(rdir, name))}", job.token)
            taken.add(name)
            job.done += 1
        except ConnLost:
            raise
        except RfError as e:
            job.fail(src, e)


def _same_machine(src, dst, rdir):
    """两条记录是否指向同一台机器：在目标目录建一个随机名目录，看源连接能否看到。"""
    probe = _part_name(rdir, "")
    dst.mkdir(probe)
    try:
        return src.exists(probe)
    except SftpError:
        return True                        # 无法确认时按同一台处理（更安全）
    finally:
        dst.rmdir(probe)


def transfer(src_srv, items, dst_srv, rdir, move, job):
    """跨服务器复制/移动，数据经本机内存中转，不落盘。items: [(源路径, 是否目录)]。
    与 paste 规则一致：永不覆盖，复制遇重名自动改名，移动遇重名报错。
    符号链接原样重建；保留权限和修改时间，属主为目标服务器的登录账号。"""
    def connect(srv):
        try:
            return srv.sftp("transfer")
        except ConnLost as e:
            raise ConnLost(f"{srv.host.name}：{e}")
    src, dst = connect(src_srv), connect(dst_srv)
    taken = {e.name for e in dst.listdir(rdir, job.token)}

    def copy_file(a, b, attrs):
        part = _part_name(posixpath.dirname(b), "")
        try:
            with Writer(dst, part, F_WRITE | F_CREAT | F_EXCL, job.token, job.add_bytes, 0o600) as w:
                src.read_to(a, w.write, job.token)
                w.finish()
            if move:                       # 源文件随后会被删除，复制期间有变化就不能算成功
                now = src.lstat(a)
                if (now.size, now.mtime) != (attrs.size, attrs.mtime):
                    raise RfError("源文件在复制过程中被修改")
            finish_attrs(part, attrs)
            dst.rename(part, b)
        except BaseException:
            try:
                dst.remove(part)
            except RfError:
                pass
            raise

    def finish_attrs(p, attrs):
        # 属主已改变，不带 setuid/setgid/sticky 位
        dst.setstat(p, mode=None if attrs.mode is None else attrs.mode & 0o777, mtime=attrs.mtime)

    def copy(a, b, attrs, files, dirs):
        """返回是否完整复制。files / dirs 收集已复制的源路径，移动时只删除这些。"""
        job.check()
        job.current = show(posixpath.basename(a))
        try:
            if attrs.is_link:
                dst.symlink(src.readlink(a), b)
            elif attrs.is_dir:
                entries = src.listdir(a, job.token)
                dst.mkdir(b, 0o700)
                ok = True
                for e in entries:
                    ok = copy(rjoin(a, e.name), rjoin(b, e.name), e.attrs, files, dirs) and ok
                finish_attrs(b, attrs)     # 最后设置：只读目录要先写完内容，写入也会改变修改时间
                dirs.append(a)
                return ok
            elif attrs.is_file:
                copy_file(a, b, attrs)
            else:
                job.skip(a, "不是普通文件")
                return False
        except ConnLost:
            raise
        except RfError as e:
            job.fail(a, e)
            return False
        files.append(a)
        job.done += 1
        return True

    def remove_source(path, files, dirs):
        """逐个删除已复制的项；复制后新出现的文件不会被删，目录因此非空而保留。"""
        for op, paths, step in ((REMOVE, files, WINDOW), (RMDIR, dirs, 1)):   # 目录须由内到外逐个删
            for i in range(0, len(paths), step):
                job.check()
                for p, slot in [(p, src.send(op, pstr(p))) for p in paths[i:i + step]]:
                    try:
                        src.wait(slot)
                    except SftpError as e:
                        job.fail(p, f"已复制，但删除源失败：{e}")
                        if op == RMDIR:
                            return         # 上级目录必然也非空

    try:
        todo = []
        for path, is_dir in items:
            try:
                if move:
                    check_not_protected(path)
                if is_dir and (rdir + "/").startswith(path.rstrip("/") + "/") and _same_machine(src, dst, rdir):
                    raise RfError("目标目录是源目录本身或其子目录")
                todo.append((path, src.lstat(path)))
            except ConnLost:
                raise
            except RfError as e:
                job.fail(path, e)
        if not any(a.is_dir for _p, a in todo):
            job.total = sum(a.size or 0 for _p, a in todo if a.is_file)
        for path, attrs in todo:
            name = posixpath.basename(path)
            if name in taken:
                if move:
                    job.fail(path, "目标目录已有同名项")
                    continue
                name = copy_name(name, attrs.is_dir, taken)
            taken.add(name)
            files, dirs = [], []
            if copy(path, rjoin(rdir, name), attrs, files, dirs) and move:
                remove_source(path, files, dirs)
            elif move:
                job.fail(path, "未完整复制，源文件已保留")
    except ConnLost as e:
        lost = [x.host.name for x, c in ((src_srv, src), (dst_srv, dst)) if not c.alive]
        raise ConnLost(f"{'、'.join(lost)}：{e}" if lost else str(e))


# ---------------------------------------------------------------------------
# 文本编辑
# ---------------------------------------------------------------------------

class TextDoc:
    """文件内容 <-> 编辑器文本；保证未修改部分按原编码、原换行符写回。"""

    def __init__(self, raw):
        if b"\x00" in raw:
            raise RfError("不是文本文件")
        self.raw = raw
        for enc in (("utf-8-sig",) if raw.startswith(b"\xef\xbb\xbf") else ("utf-8", "gb18030")):
            try:
                text = raw.decode(enc)
            except UnicodeDecodeError:
                continue
            n = text.count("\n")
            self.crlf = n > 0 and text.count("\r\n") == n and text.count("\r") == n
            self.encoding = enc
            self.text = text.replace("\r\n", "\n") if self.crlf else text
            if self.encode(self.text) == raw:
                return
        raise RfError("无法识别文件编码")

    def encode(self, text):
        return (text.replace("\n", "\r\n") if self.crlf else text).encode(self.encoding)


def read_small(sftp, path):
    a = sftp.stat(path)
    if not a.is_file:
        raise RfError("不是普通文件")
    if (a.size or 0) > MAX_EDIT:
        raise RfError("文件过大")
    buf = bytearray()
    sftp.read_to(path, buf.extend, limit=MAX_EDIT)
    return bytes(buf)


def write_small(sftp, path, data):
    """原地写入，保留属主、权限、硬链接和符号链接。"""
    view = memoryview(data)
    pos = [0]

    def read(n):
        chunk = bytes(view[pos[0]:pos[0] + n])
        pos[0] += len(chunk)
        return chunk
    sftp.write_from(path, read, F_WRITE, truncate=True)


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


WM_NCDESTROY, WM_DROPFILES = 0x0082, 0x0233


class FileDrop:
    """让一个 Tk 控件接收从 Windows 资源管理器拖入的文件（仅 Windows）。

    子类化控件的窗口过程来接收 WM_DROPFILES。窗口过程在 Tk 派发消息时被调用，
    其中不能调用任何 Tk 接口，否则可能崩溃：on_drop 只应把路径放进队列。
    """

    def __init__(self, widget, on_drop):
        import ctypes
        from ctypes import wintypes as w
        self.on_drop = on_drop
        self.hwnd = widget.winfo_id()
        u32, sh32 = ctypes.WinDLL("user32", use_last_error=True), ctypes.WinDLL("shell32")
        self.ct, self.sh32 = ctypes, sh32
        lresult = ctypes.c_ssize_t
        proc_t = ctypes.WINFUNCTYPE(lresult, w.HWND, w.UINT, w.WPARAM, w.LPARAM)
        # 32 位 Python 的 user32 没有 *Ptr 版本
        set_long = getattr(u32, "SetWindowLongPtrW", None) or u32.SetWindowLongW
        set_long.argtypes, set_long.restype = [w.HWND, ctypes.c_int, ctypes.c_void_p], ctypes.c_void_p
        u32.CallWindowProcW.argtypes = [ctypes.c_void_p, w.HWND, w.UINT, w.WPARAM, w.LPARAM]
        u32.CallWindowProcW.restype = lresult
        u32.ChangeWindowMessageFilterEx.argtypes = [w.HWND, w.UINT, w.DWORD, ctypes.c_void_p]
        sh32.DragAcceptFiles.argtypes, sh32.DragAcceptFiles.restype = [w.HWND, w.BOOL], None
        sh32.DragQueryFileW.argtypes = [ctypes.c_void_p, w.UINT, ctypes.c_void_p, w.UINT]
        sh32.DragQueryFileW.restype = w.UINT
        sh32.DragFinish.argtypes, sh32.DragFinish.restype = [ctypes.c_void_p], None
        gwl_wndproc = -4

        def proc(hwnd, msg, wp, lp):
            if msg == WM_DROPFILES:
                try:
                    self.on_drop(self._paths(wp))
                finally:
                    sh32.DragFinish(wp)
                return 0
            if msg == WM_NCDESTROY:
                set_long(hwnd, gwl_wndproc, self.old)
            return u32.CallWindowProcW(self.old, hwnd, msg, wp, lp)
        self.proc = proc_t(proc)           # 必须保持引用，被回收后系统会调用到无效地址
        self.old = set_long(self.hwnd, gwl_wndproc, ctypes.cast(self.proc, ctypes.c_void_p))
        if not self.old:
            raise OSError(f"SetWindowLongPtr 失败（错误码 {ctypes.get_last_error()}）")
        # 本工具以管理员身份运行时，放行普通权限的资源管理器发来的拖放消息
        for m in (WM_DROPFILES, 0x004A, 0x0049):
            u32.ChangeWindowMessageFilterEx(self.hwnd, m, 1, None)
        sh32.DragAcceptFiles(self.hwnd, True)

    def _paths(self, hdrop):
        out = []
        for i in range(self.sh32.DragQueryFileW(hdrop, 0xFFFFFFFF, None, 0)):
            n = self.sh32.DragQueryFileW(hdrop, i, None, 0) + 1
            buf = self.ct.create_unicode_buffer(n)
            self.sh32.DragQueryFileW(hdrop, i, buf, n)
            out.append(buf.value)
        return out


class DropTarget:
    """识别鼠标下的资源管理器文件夹或桌面，用于拖出下载（仅 Windows）。

    不用 OLE 拖放：DoDragDrop 的消息循环会在 Tk 回调内重入 Tk，可能崩溃。
    改为松手时查出目标文件夹，再走普通下载任务。
    """

    def __init__(self):
        import ctypes
        from ctypes import wintypes as w
        self.ct, self.w = ctypes, w
        u32 = self.u32 = ctypes.WinDLL("user32")
        u32.GetCursorPos.argtypes = [ctypes.POINTER(w.POINT)]
        u32.WindowFromPoint.argtypes, u32.WindowFromPoint.restype = [w.POINT], w.HWND
        u32.GetAncestor.argtypes, u32.GetAncestor.restype = [w.HWND, w.UINT], w.HWND
        u32.GetClassNameW.argtypes = [w.HWND, w.LPWSTR, ctypes.c_int]

    def under_cursor(self):
        """鼠标在文件夹内容区或桌面上时，返回由内到外的 [(窗口句柄, 类名)]，否则返回 None。"""
        pt = self.w.POINT()
        if not self.u32.GetCursorPos(self.ct.byref(pt)):
            return None
        chain, h = [], self.u32.WindowFromPoint(pt)
        while h and len(chain) < 32:
            buf = self.ct.create_unicode_buffer(256)
            self.u32.GetClassNameW(h, buf, 256)
            chain.append((h, buf.value))
            h = self.u32.GetAncestor(h, 1)     # GA_PARENT；顶层窗口的上级是桌面窗口 #32769
        names = {c for _h, c in chain}
        if "SHELLDLL_DefView" in names and names & {"CabinetWClass", "ExploreWClass", "Progman", "WorkerW"}:
            return chain
        return None

    def folder(self, chain):
        """under_cursor() 的结果 -> 本地文件夹路径。会跨进程调用，须在后台线程执行。"""
        if {c for _h, c in chain} & {"Progman", "WorkerW"}:
            d = self.desktop()
        else:
            d = self.explorer_folder({h for h, _c in chain})
        if not d or not os.path.isdir(d):
            raise RfError("该位置不是可保存文件的文件夹")
        return d

    def desktop(self):
        buf = self.ct.create_unicode_buffer(1024)
        f = self.ct.WinDLL("shell32").SHGetFolderPathW
        f.argtypes = [self.w.HWND, self.ct.c_int, self.w.HANDLE, self.w.DWORD, self.w.LPWSTR]
        return buf.value if f(None, 0x10, None, 0, buf) == 0 else ""      # CSIDL_DESKTOPDIRECTORY

    def explorer_folder(self, hwnds):
        """在已打开的资源管理器窗口（Win11 为标签页）中找到句柄属于 hwnds 的那个，返回其路径。"""
        ct, w = self.ct, self.w
        ptr, ref = ct.c_void_p, ct.byref

        class Pair(ct.Structure):
            _fields_ = [("a", ptr), ("b", ptr)]

        class Value(ct.Union):
            _fields_ = [("n", ct.c_longlong), ("pair", Pair)]

        class Variant(ct.Structure):
            _fields_ = [("vt", ct.c_ushort), ("reserved", ct.c_ushort * 3), ("v", Value)]

        def guid(text):
            return (ct.c_byte * 16).from_buffer_copy(uuid.UUID(text).bytes_le)

        def call(obj, index, *args, types=()):
            """按虚表序号调用 COM 方法，失败抛 OSError。"""
            return ct.WINFUNCTYPE(ct.HRESULT, *types)(index, "com")(obj, *args)

        held = []

        def get(obj, index, *args, types=()):
            """调用最后一个参数为输出接口指针的方法；接口在结束时统一释放。"""
            out = ptr()
            call(obj, index, *args, ref(out), types=(*types, ptr))
            if out:
                held.append(out)
            return out

        ole, sh32 = ct.OleDLL("ole32"), ct.WinDLL("shell32")
        ole.CoInitializeEx.argtypes = [ptr, w.DWORD]
        ole.CoCreateInstance.argtypes = [ptr, ptr, w.DWORD, ptr, ptr]
        ole.CoTaskMemFree.argtypes, ole.CoTaskMemFree.restype = [ptr], None
        ole.CoUninitialize.restype = None
        sh32.SHGetPathFromIDListEx.argtypes = [ptr, w.LPWSTR, w.DWORD, ct.c_int]
        i_shell_browser = guid("000214E2-0000-0000-C000-000000000046")

        def browser_of(item):
            provider = get(item, 0, guid("6D5140C1-7436-11CE-8034-00AA006009FA"), types=(ptr,))   # IServiceProvider
            return get(provider, 3, i_shell_browser, i_shell_browser, types=(ptr, ptr))           # QueryService

        def path_of(browser):
            view = get(browser, 15)                                                        # QueryActiveShellView
            fv = get(view, 0, guid("CDE725B0-CCC9-4519-917E-325D72FAB4CE"), types=(ptr,))         # IFolderView
            pf = get(fv, 5, guid("1AC3D9F0-175C-11D1-95BE-00609797EA4F"), types=(ptr,))   # GetFolder(IPersistFolder2)
            pidl = ptr()
            call(pf, 5, ref(pidl), types=(ptr,))                                           # GetCurFolder
            try:
                buf = ct.create_unicode_buffer(32768)
                return buf.value if sh32.SHGetPathFromIDListEx(pidl, buf, len(buf), 0) else ""
            finally:
                ole.CoTaskMemFree(pidl)

        ole.CoInitializeEx(None, 2)            # 单线程套间
        try:
            wins = ptr()
            ole.CoCreateInstance(guid("9BA05972-F6A8-11CF-A442-00A0C90A8F39"), None, 23,          # ShellWindows
                                 guid("85CB6900-4D95-11CF-960C-0080C7F4EE85"), ref(wins))
            held.append(wins)
            n = ct.c_long()
            call(wins, 7, ref(n), types=(ptr,))                                            # get_Count
            for i in range(n.value):
                index = Variant(vt=3)                                                      # VT_I4
                index.v.n = i
                try:
                    item = get(wins, 8, index, types=(Variant,))                           # Item
                    if not item:
                        continue
                    browser, h = browser_of(item), w.HWND()
                    call(browser, 3, ref(h), types=(ptr,))                                 # GetWindow
                except OSError:                # 正在关闭的窗口等，不影响查找其他窗口
                    continue
                if h.value in hwnds:
                    return path_of(browser)
            return ""
        finally:
            for o in reversed(held):
                ct.WINFUNCTYPE(ct.c_ulong)(2, "Release")(o)
            ole.CoUninitialize()


def file_type(e):
    if e.attrs.is_link:
        return "链接（目录）" if e.opens_as_dir else ("链接" if e.target else "失效链接")
    if e.attrs.is_dir:
        return "文件夹"
    if not e.attrs.is_file:
        return "特殊文件"
    ext = posixpath.splitext(e.name)[1]
    return f"{show(ext[1:]).upper()} 文件" if len(ext) > 1 else "文件"


BG, CARD, LINE, TEXT, MUTED = "#f4f6f9", "#ffffff", "#dde2e8", "#1f2328", "#5f6b76"
ACCENT, SELECTED, HOVER = "#0f6cbd", "#dcebfa", "#e6eaf0"


class App:
    COLS = (("#0", "名称", 330), ("mtime", "修改时间", 150), ("type", "类型", 110), ("size", "大小", 90),
            ("mode", "权限", 110), ("owner", "属主", 130))
    TASK_COLS = (("name", "任务", 300), ("status", "状态", 90), ("progress", "进度", 220), ("message", "说明", 420))

    def __init__(self):
        set_dpi_awareness()
        self.root = tk.Tk()
        self.root.title(APP_TITLE)
        self.scale = max(1.0, self.root.winfo_fpixels("1i") / 96.0)
        self.cfg = load_config()
        self.events = queue.Queue()
        self.servers = {}            # host.key -> Server
        self.host = None             # 当前服务器
        self.path = ""               # 当前目录（已由服务器规范化）
        self.entries = {}            # 右侧列表 iid -> Entry
        self.all_entries = []
        self.gen = 0                 # 导航序号，丢弃过期的列目录结果
        self.loading = False         # 有导航正在进行
        self.stale = False           # 导航期间内容有变化，完成后需再刷新一次
        self.back, self.forward = [], []
        self.sort_col, self.sort_desc = "#0", False
        self.clip = None             # (host.key, 是否移动, [(路径, 是否目录)])
        self.nodes, self.node_of = {}, {}   # 目录树 iid -> (host.key, 路径)；反向
        self.loaded = set()
        self.tasks = queue.Queue()
        self.jobs = {}               # 任务 iid -> Job（仅未结束的）
        self.editors = []
        self.destroyed = False
        self._setup_style()
        self._icons()
        self._build()
        self.reload_hosts()
        self._update_controls()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        threading.Thread(target=self._task_loop, daemon=True).start()
        self.root.after(100, self._poll)

    def px(self, v):
        return int(v * self.scale)

    # ---- 界面构建 ----
    def _setup_style(self):
        # 保持单文件可移植：基于内置 clam 主题，圆角等图形由 _skin 用代码绘制。
        root, px = self.root, self.px
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        limit_w, limit_h = sw - px(32), sh - px(100)
        root.minsize(min(px(980), limit_w), min(px(620), limit_h))
        width, height = min(px(self.cfg["width"]), limit_w), min(px(self.cfg["height"]), limit_h)
        root.geometry(f"{width}x{height}+{(sw-width)//2}+{max(0, (sh-height-px(50))//2)}")
        compact = limit_h < px(760)
        self.gap = px(10 if compact else 16)
        for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
            tkfont.nametofont(name).configure(family="Microsoft YaHei UI", size=10)
        tkfont.nametofont("TkFixedFont").configure(family="Consolas", size=10)
        pad_v = px(2 if compact else 4)
        row_h = tkfont.nametofont("TkDefaultFont").metrics("linespace") + px(6 if compact else 12)
        bold = ("Microsoft YaHei UI", 10, "bold")
        style = ttk.Style(root)
        style.theme_use("clam")
        root.configure(bg=BG)
        root.option_add("*Toplevel.background", BG)
        style.configure(".", font="TkDefaultFont", background=BG, foreground=TEXT, troughcolor=CARD,
                        selectbackground=ACCENT, selectforeground="#ffffff", insertcolor=TEXT)
        style.map(".", foreground=[("disabled", "#a5adb6")])
        style.configure("TButton", width=-4, padding=(px(8), pad_v - 1), anchor="center")
        style.configure("Tool.TButton", padding=(px(5), pad_v - 1))
        style.configure("Accent.TButton", foreground="#ffffff")
        style.map("Accent.TButton", foreground=[("disabled", "#ffffff")])
        style.configure("TEntry", padding=(px(5), pad_v))
        style.configure("Section.TLabel", font=bold, padding=(0, px(3)))
        style.configure("Status.TLabel", foreground=MUTED)
        style.map("TCheckbutton", background=[])
        style.configure("Card.TFrame", background=CARD, relief="solid", borderwidth=1, bordercolor=LINE,
                        lightcolor=CARD, darkcolor=CARD)
        style.configure("Treeview", rowheight=row_h, font="TkDefaultFont", background=CARD, fieldbackground=CARD,
                        bordercolor=CARD, lightcolor=CARD, darkcolor=CARD, borderwidth=0)
        style.map("Treeview", background=[("selected", SELECTED)], foreground=[("selected", TEXT)],
                  bordercolor=[], lightcolor=[])
        style.configure("Treeview.Heading", font="TkDefaultFont", foreground=MUTED, background=CARD, relief="flat",
                        bordercolor=LINE, lightcolor=CARD, darkcolor=CARD, padding=(px(2), pad_v + px(2)))
        style.map("Treeview.Heading", background=[("active", HOVER)], relief=[])
        style.configure("Nav.Treeview", indent=px(18))
        style.configure("Sash", sashthickness=px(10), gripcount=0, background=BG, bordercolor=BG, lightcolor=BG)
        style.configure("TPanedwindow", background=BG)
        self._skin(style)
        root.option_add("*Text.borderWidth", 0)
        root.option_add("*Text.highlightThickness", 0)
        root.option_add("*Text.padX", px(10))
        root.option_add("*Text.padY", px(7))

    def _skin(self, style):
        """用代码绘制圆角按钮、输入框、复选框和滚动条，作为可拉伸的图片元素。"""
        px, self.skin = self.px, []            # skin 保持图片引用，被回收后控件会变空白

        def rgb(c):
            return [int(c[i:i + 2], 16) for i in (1, 3, 5)]

        def box(fill, border=None, back=BG, radius=5, size=None, mark=()):
            """圆角矩形；边缘与背景色 back 混合来抗锯齿。mark 为叠加的折线（0~1 坐标）。"""
            rad, line = px(radius), max(1, px(1))
            n = size or 2 * rad + 4
            f, b, k = rgb(fill), rgb(border or fill), rgb(back)
            pts = [(x * n, y * n) for x, y in mark]

            def mix(c1, c2, t):
                t = min(1.0, max(0.0, t))
                return [u + (v - u) * t for u, v in zip(c1, c2)]

            def color(x, y):
                qx, qy = abs(x - n / 2) - (n / 2 - rad), abs(y - n / 2) - (n / 2 - rad)
                d = math.hypot(max(qx, 0), max(qy, 0)) + min(max(qx, qy), 0) - rad
                c = mix(mix(k, b, 0.5 - d), f, 0.5 - d - line)
                for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
                    t = ((x - x1) * (x2 - x1) + (y - y1) * (y2 - y1)) / ((x2 - x1) ** 2 + (y2 - y1) ** 2)
                    t = min(1.0, max(0.0, t))
                    dist = math.hypot(x - x1 - t * (x2 - x1), y - y1 - t * (y2 - y1))
                    c = mix(c, (255, 255, 255), 0.5 + 0.9 * self.scale - dist)
                return "#%02x%02x%02x" % tuple(round(v) for v in c)
            img = tk.PhotoImage(master=self.root, width=n, height=n)
            img.put(" ".join("{" + " ".join(color(x + .5, y + .5) for x in range(n)) + "}" for y in range(n)))
            self.skin.append(img)
            return img

        def button(name, normal, hover, pressed, disabled):
            el = name + ".box"
            style.element_create(el, "image", box(*normal), ("disabled", box(*disabled)), ("pressed", box(*pressed)),
                                 ("active", box(*hover)), ("focus", box(normal[0], ACCENT)),
                                 border=px(5) + 1, padding=px(3), sticky="nswe")
            style.layout(name, [(el, {"sticky": "nswe", "children": [("Button.padding", {
                "sticky": "nswe", "children": [("Button.label", {"sticky": "nswe"})]})]})])
        button("TButton", (CARD, "#cfd6de"), (HOVER, "#c3ccd6"), ("#d6dde5", "#b8c2cd"), (BG, LINE))
        button("Tool.TButton", (BG,), (HOVER,), ("#d6dde5",), (BG,))
        button("Accent.TButton", (ACCENT,), ("#2b7fca",), ("#0c5a9e",), ("#a9c8e4",))

        style.element_create("Modern.field", "image", box(CARD, "#cfd6de"), ("disabled", box(BG, LINE)),
                             ("focus", box(CARD, ACCENT)), border=px(5) + 1, padding=px(2), sticky="nswe")
        style.layout("TEntry", [("Modern.field", {"sticky": "nswe", "children": [("Entry.padding", {
            "sticky": "nswe", "children": [("Entry.textarea", {"sticky": "nswe"})]})]})])

        n, tick = px(16), ((.25, .52), (.43, .7), (.76, .33))
        style.element_create("Modern.check", "image", box(CARD, "#9aa5b1", radius=3, size=n),
                             ("selected", "active", box("#2b7fca", radius=3, size=n, mark=tick)),
                             ("selected", box(ACCENT, radius=3, size=n, mark=tick)),
                             ("active", box(CARD, ACCENT, radius=3, size=n)),
                             ("focus", box(CARD, ACCENT, radius=3, size=n)), sticky="")
        style.layout("TCheckbutton", [("Checkbutton.padding", {"sticky": "nswe", "children": [
            ("Modern.check", {"side": "left", "sticky": ""}),
            ("Checkbutton.label", {"side": "left", "sticky": "nswe"})]})])
        style.configure("TCheckbutton", padding=px(3))

        n = px(10)                             # 滚动条：无箭头，圆头滑块
        thumb = [box(c, back=CARD, radius=4, size=n, border=CARD) for c in ("#c3cad2", "#98a3af")]
        for way, along in (("Vertical", "ns"), ("Horizontal", "we")):
            el = f"Modern.{way}.thumb"
            style.element_create(el, "image", thumb[0], ("pressed", thumb[1]), ("active", thumb[1]),
                                 border=n // 2 - 1, sticky="nswe")
            style.layout(f"{way}.TScrollbar", [(f"{way}.Scrollbar.trough", {"sticky": along, "children": [
                (el, {"expand": "1", "sticky": "nswe"})]})])
        style.configure("TScrollbar", troughcolor=CARD, bordercolor=CARD, lightcolor=CARD, darkcolor=CARD,
                        background=CARD)

    def _icons(self):
        """列表图标用代码绘制，不依赖资源文件和 emoji 字体。"""
        u = self.scale

        def canvas():
            return tk.PhotoImage(master=self.root, width=round(20 * u), height=round(16 * u))

        def draw(rects):
            img = canvas()
            for color, x1, y1, x2, y2 in rects:
                x, y = round(x1 * u), round(y1 * u)
                img.put(color, to=(x, y, max(x + 1, round(x2 * u)), max(y + 1, round(y2 * u))))
            return img

        def chevron(down):
            """展开箭头：两条 45 度线段，边缘与白底混合抗锯齿，其余像素透明。"""
            img = canvas()
            for y in range(img.height()):
                for x in range(img.width()):
                    a, b = (x + .5) / u - 8, (y + .5) / u - 8
                    if down:
                        a, b = b, a
                    a, b = a - 2, abs(b)           # 尖端移到原点，线段沿 (-1, 1) 方向，长 4
                    t = min(4.0, max(0.0, (b - a) / 2))
                    v = min(1.0, .5 + (.7 - math.hypot(a + t, b - t)) * u)
                    if v > 0.05:
                        img.put("#%02x%02x%02x" % tuple(round(255 + (c - 255) * v) for c in (95, 107, 118)), (x, y))
            return img
        self.icon_dir = draw((("#d9a02b", 1, 2, 7, 5), ("#d9a02b", 1, 4, 15, 14), ("#f7cf66", 2, 6, 14, 13)))
        self.icon_file = draw((("#7d8590", 3, 1, 13, 15), ("#ffffff", 4, 2, 12, 14), ("#aeb6bf", 6, 5, 10, 6),
                               ("#aeb6bf", 6, 8, 10, 9), ("#aeb6bf", 6, 11, 10, 12)))
        self.icon_server = draw((("#4a6785", 1, 2, 15, 7), ("#4a6785", 1, 9, 15, 14), ("#8fd694", 3, 4, 5, 5),
                                 ("#8fd694", 3, 11, 5, 12), ("#c3d0dd", 8, 4, 13, 5), ("#c3d0dd", 8, 11, 13, 12)))
        # 目录树的展开箭头。Treeview 用 user1 表示已展开、user2 表示没有子项
        self.arrows = chevron(False), chevron(True), canvas()
        style = ttk.Style(self.root)
        style.element_create("Nav.indicator", "image", self.arrows[0], ("user2", self.arrows[2]),
                             ("user1", self.arrows[1]))
        style.layout("Nav.Treeview.Item", [("Treeitem.padding", {"sticky": "nswe", "children": [
            ("Nav.indicator", {"side": "left", "sticky": ""}), ("Treeitem.image", {"side": "left", "sticky": ""}),
            ("Treeitem.text", {"side": "left", "sticky": ""})]})])

    def _tree(self, parent, **kw):
        card = ttk.Frame(parent, style="Card.TFrame", padding=max(1, self.px(1)))
        card.pack(fill="both", expand=True)
        t = ttk.Treeview(card, **kw)
        sb = ttk.Scrollbar(card, orient="vertical", command=t.yview)
        t.configure(yscrollcommand=auto_scroll(sb, t, side="right", fill="y"))
        t.pack(side="left", fill="both", expand=True)
        return t

    def _build(self):
        root, pad, gap = self.root, self.gap, self.px(6)

        nav = ttk.Frame(root, padding=(pad, pad, pad, 0))
        nav.pack(fill="x")
        self.b_back = ttk.Button(nav, text="←", command=self.go_back, style="Tool.TButton")
        self.b_fwd = ttk.Button(nav, text="→", command=self.go_forward, style="Tool.TButton")
        self.b_up = ttk.Button(nav, text="↑", command=self.go_up, style="Tool.TButton")
        self.b_refresh = ttk.Button(nav, text="刷新", command=self.refresh, style="Tool.TButton")
        for b in (self.b_back, self.b_fwd, self.b_up, self.b_refresh):
            b.pack(side="left", padx=(0, gap))
        self.v_filter = tk.StringVar()
        self.v_filter.trace_add("write", lambda *_: self._render())
        ttk.Entry(nav, textvariable=self.v_filter, width=20).pack(side="right")
        ttk.Label(nav, text="筛选").pack(side="right", padx=(pad, gap))
        self.v_path = tk.StringVar()
        self.e_path = ttk.Entry(nav, textvariable=self.v_path)
        self.e_path.pack(side="left", fill="x", expand=True)
        self.e_path.bind("<Return>", self._on_address)

        bar = ttk.Frame(root, padding=(pad, gap, pad, 0))
        bar.pack(fill="x")
        actions = (("上传文件", self.upload_files, "dir"), ("上传文件夹", self.upload_folder, "dir"),
                   ("下载", self.download_sel, "sel"), ("新建文件夹", self.new_folder, "dir"),
                   ("新建文件", self.new_file, "dir"), ("复制", self.copy_sel, "sel"),
                   ("剪切", self.cut_sel, "sel"), ("粘贴", self.paste_here, "clip"),
                   ("重命名", self.rename_sel, "one"), ("删除", self.delete_sel, "sel"),
                   ("权限", self.chmod_sel, "sel"), ("终端", self.open_terminal, "dir"))
        self.buttons = []
        for text, cmd, need in actions:
            if text in ("新建文件夹", "复制", "重命名", "终端"):       # 分组
                tk.Frame(bar, bg=LINE, width=max(1, self.px(1))).pack(side="left", fill="y", padx=gap, pady=gap)
            b = ttk.Button(bar, text=text, command=cmd, style="Tool.TButton")
            b.pack(side="left", padx=(0, self.px(2)))
            self.buttons.append((b, need))
        self.v_hidden = tk.BooleanVar(value=self.cfg["show_hidden"])
        ttk.Checkbutton(bar, text=" 隐藏文件", variable=self.v_hidden, command=self._render).pack(side="right")

        self.v_status = tk.StringVar()
        ttk.Label(root, textvariable=self.v_status, style="Status.TLabel", padding=(pad, 2, pad, gap)).pack(side="bottom", fill="x")
        # 左侧目录树占满高度，右侧上为文件列表、下为任务
        main = self.panes = ttk.PanedWindow(root, orient="horizontal")
        main.pack(fill="both", expand=True, padx=pad, pady=gap)

        lf = ttk.Frame(main, width=round(self.cfg["tree_width"] * self.scale))
        lf.pack_propagate(False)           # 宽度由配置决定，不随滚动条显隐变化
        self.dirs = self._tree(lf, show="tree", selectmode="browse", height=8, style="Nav.Treeview")
        self.dirs.tag_configure("server", font=("Microsoft YaHei UI", 10, "bold"))
        self.dirs.bind("<<TreeviewOpen>>", self._on_dir_open)
        self.dirs.bind("<ButtonRelease-1>", self._on_dir_click)
        self.dirs.bind("<Return>", lambda _e: self._go_node(self.dirs.focus()))
        main.add(lf, weight=0)
        outer = ttk.PanedWindow(main, orient="vertical")
        main.add(outer, weight=1)

        rf = ttk.Frame(outer)
        self.list = self._tree(rf, columns=[c[0] for c in self.COLS[1:]], selectmode="extended", height=8)
        for key, title, width in self.COLS:
            anchor = "e" if key == "size" else "w"
            self.list.heading(key, text=title, anchor=anchor, command=lambda k=key: self._sort_by(k))
            self.list.column(key, width=self.px(width), anchor=anchor, stretch=(key == "#0"))
        self.list.tag_configure("cut", foreground="#888")
        self.list.tag_configure("bad", foreground="#cf222e")
        for seq, fn in (("<Double-1>", self._on_double), ("<Button-3>", self._on_menu),
                        ("<ButtonPress-1>", self._drag_press), ("<B1-Motion>", self._drag_move),
                        ("<ButtonRelease-1>", self._drag_release), ("<Escape>", lambda _e: self._drag_end()),
                        ("<<TreeviewSelect>>", lambda _e: self._update_controls()),
                        ("<Return>", lambda _e: self.open_sel()), ("<BackSpace>", lambda _e: self.go_up()),
                        ("<Delete>", lambda _e: self.delete_sel()), ("<F2>", lambda _e: self.rename_sel()),
                        ("<Control-c>", lambda _e: self.copy_sel()), ("<Control-x>", lambda _e: self.cut_sel()),
                        ("<Control-v>", lambda _e: self.paste_here()), ("<Control-a>", self._select_all)):
            self.list.bind(seq, fn)
        outer.add(rf, weight=1)
        self.drop = self.target = self.drag = None
        if os.name == "nt":
            try:
                self.target = DropTarget()
            except (OSError, AttributeError) as e:
                self.events.put((lambda x: self.status(f"拖拽下载不可用：{x}"), e))
            try:
                self.drop = FileDrop(self.list, lambda paths: self.events.put((self._on_drop, paths)))
            except (OSError, AttributeError) as e:
                self.events.put((lambda x: self.status(f"拖拽上传不可用：{x}"), e))
        for seq, fn in (("<F5>", self.refresh), ("<Alt-Left>", self.go_back), ("<Alt-Right>", self.go_forward),
                        ("<Alt-Up>", self.go_up)):
            root.bind(seq, lambda _e, f=fn: f())

        tf = ttk.Frame(outer)
        head = ttk.Frame(tf)
        head.pack(fill="x")
        ttk.Label(head, text="任务", style="Section.TLabel").pack(side="left")
        ttk.Button(head, text="清除已结束", command=self.clear_tasks).pack(side="right")
        ttk.Button(head, text="停止选中", command=self.stop_tasks).pack(side="right", padx=gap)
        body = ttk.Frame(tf)
        body.pack(fill="both", expand=True, pady=(gap, 0))
        self.task_list = self._tree(body, columns=[c[0] for c in self.TASK_COLS], show="headings", height=4)
        for key, title, width in self.TASK_COLS:
            self.task_list.heading(key, text=title, anchor="w")
            self.task_list.column(key, width=self.px(width), stretch=(key == "message"))
        self.task_list.tag_configure("ok", foreground="#1a7f37")
        self.task_list.tag_configure("bad", foreground="#cf222e")
        self.task_list.tag_configure("run", foreground="#0969da")
        self.task_list.bind("<Double-1>", self._show_task)
        self.task_detail = {}
        outer.add(tf, weight=0)

        m = self.menu = tk.Menu(root, tearoff=0)
        self.menu_needs = []
        for item in (("打开", self.open_sel, "one"), ("下载", self.download_sel, "sel"), None,
                     ("复制", self.copy_sel, "sel"), ("剪切", self.cut_sel, "sel"),
                     ("粘贴", self.paste_here, "clip"), None,
                     ("重命名", self.rename_sel, "one"), ("删除", self.delete_sel, "sel"),
                     ("权限", self.chmod_sel, "sel"), ("复制路径", self.copy_path, "dir"), None,
                     ("新建文件夹", self.new_folder, "dir"), ("新建文件", self.new_file, "dir"),
                     ("刷新", self.refresh, "dir")):
            if item is None:
                m.add_separator()
            else:
                m.add_command(label=item[0], command=item[1])
                self.menu_needs.append((m.index("end"), item[2]))

    # ---- 通用 ----
    def status(self, text):
        self.v_status.set(text)

    def error(self, title, e):
        messagebox.showerror(title, str(e), parent=self.root)

    def bg(self, fn, then, fail=None):
        """在后台线程执行 fn()，结果回到界面线程交给 then(结果) / fail(异常)。"""
        def work():
            try:
                r = fn()
            except Exception as e:
                self.events.put((fail or (lambda x: self.error("操作失败", x)), e))
            else:
                self.events.put((then, r))
        threading.Thread(target=work, daemon=True).start()

    def _poll(self):
        try:
            while True:
                fn, arg = self.events.get_nowait()
                try:
                    fn(arg)
                except Exception as e:     # 单个回调出错不能停掉事件循环
                    self.status(f"界面更新出错：{type(e).__name__}: {e}")
                if self.destroyed:
                    return
        except queue.Empty:
            pass
        for iid, job in self.jobs.items():
            if self.task_list.set(iid, "status") == "进行中":
                self.task_list.set(iid, "progress", self._progress(job))
                self.task_list.set(iid, "message", job.current)
        self.root.after(100, self._poll)

    def server(self, key=None):
        return self.servers[key or self.host.key]

    def selection(self):
        return [self.entries[i] for i in self.list.selection() if i in self.entries]

    def _allowed(self, need):
        if not self.path:
            return False
        n = len(self.list.selection())
        return {"dir": True, "sel": n > 0, "one": n == 1,
                "clip": self.clip is not None and self.clip[0] in self.servers}[need]

    def _update_controls(self):
        for b, need in self.buttons:
            b.configure(state="normal" if self._allowed(need) else "disabled")
        self.b_back.configure(state="normal" if self.back else "disabled")
        self.b_fwd.configure(state="normal" if self.forward else "disabled")
        self.b_up.configure(state="normal" if self.path not in ("", "/") else "disabled")
        if self.path:
            sel = self.selection()
            text = f"{len(self.entries)} 个项目"
            if sel:
                text += f"    选中 {len(sel)} 个"
                sizes = [e.attrs.size or 0 for e in sel if e.attrs.is_file]
                if sizes:
                    text += f"    {fmt_size(sum(sizes))}"
            self.status(text)

    # ---- 服务器与目录树 ----
    def reload_hosts(self):
        try:
            hosts = load_hosts()
        except RfError as e:
            self.status(str(e))
            return
        keys = {h.key for h in hosts}
        for h in hosts:
            if h.key in self.servers:
                continue
            self.servers[h.key] = Server(h)
            self._add_node("", h.key, "/", h.label)
        for key in [k for k in self.servers if k not in keys]:
            if self.host and self.host.key == key:
                continue                   # 正在浏览的服务器不因记录被删而中断
            self._drop_node(self.node_of[(key, "/")])
            self.servers.pop(key).close()
        if not hosts:
            self.status("没有已保存的服务器")

    def _add_node(self, parent, key, path, text):
        iid = self.dirs.insert(parent, "end", text=" " + text, tags=() if parent else ("server",),
                               image=self.icon_dir if parent else self.icon_server)
        self.dirs.insert(iid, "end")       # 占位子项，让节点可展开
        self.nodes[iid], self.node_of[(key, path)] = (key, path), iid
        return iid

    def _drop_node(self, iid):
        for c in self.dirs.get_children(iid):
            self._drop_node(c)
        info = self.nodes.pop(iid, None)
        if info:
            self.node_of.pop(info, None)
            self.loaded.discard(iid)
        self.dirs.delete(iid)

    def _fill_node(self, key, path, entries):
        """用列目录结果更新树节点；已有子节点保留，展开状态不丢。"""
        iid = self.node_of.get((key, path))
        if iid is None:
            return
        names = sorted((e.name for e in entries if e.attrs.is_dir), key=lambda n: show(n).lower())
        want = {rjoin(path, n) for n in names}
        for c in self.dirs.get_children(iid):
            if c not in self.nodes or self.nodes[c][1] not in want:
                self._drop_node(c)
        for i, n in enumerate(names):
            p = rjoin(path, n)
            c = self.node_of.get((key, p)) or self._add_node(iid, key, p, show(n))
            self.dirs.move(c, iid, i)
        self.loaded.add(iid)

    def _reveal(self, key, path):
        """在树中展开并选中当前目录，缺少的中间节点补上。"""
        iid = self.node_of.get((key, "/"))
        if iid is None:
            return
        cur = "/"
        for part in [x for x in path.split("/") if x]:
            self.dirs.item(iid, open=True)
            cur = rjoin(cur, part)
            iid = self.node_of.get((key, cur)) or self._add_node(iid, key, cur, show(part))
        self.dirs.selection_set(iid)
        self.dirs.focus(iid)
        self.dirs.see(iid)
        self._load_parents(key, path)

    def _load_parents(self, key, path):
        """补全沿途各级的同级目录；无权限读取的层级只去掉占位子项。"""
        todo = []
        while path != "/":
            path = posixpath.dirname(path)
            if self.node_of.get((key, path)) not in self.loaded:
                todo.append(path)
        if not todo:
            return
        srv = self.servers[key]

        def work():
            out = []
            for p in todo:
                try:
                    out.append((p, srv.sftp().listdir(p)))
                except SftpError:
                    out.append((p, None))
            return out

        def ok(result):
            for p, entries in result:
                iid = self.node_of.get((key, p))
                if entries is not None:
                    self._fill_node(key, p, entries)
                elif iid:
                    for c in self.dirs.get_children(iid):
                        if c not in self.nodes:
                            self.dirs.delete(c)
            for sel in self.dirs.selection():
                self.dirs.see(sel)
        self.bg(work, ok, lambda _e: None)     # 断线会在下一次导航时报告

    def _on_dir_open(self, _e):
        iid = self.dirs.focus()
        if iid not in self.nodes or iid in self.loaded:
            return
        key, path = self.nodes[iid]
        srv = self.servers[key]

        def fail(e):
            if self.dirs.exists(iid):
                self.dirs.item(iid, open=False)
            self.status(f"{show(path)}：{e}")
        self.status("正在读取…")
        self.bg(lambda: srv.sftp().listdir(path),
                lambda r: (self._fill_node(key, path, r), self._update_controls()), fail)

    def _on_dir_click(self, e):
        if "indicator" not in self.dirs.identify_element(e.x, e.y):
            self._go_node(self.dirs.identify_row(e.y))
        elif self.host:                    # 点箭头只展开或收起，高亮仍留在当前目录
            iid = self.node_of.get((self.host.key, self.path))
            if iid:
                self.dirs.selection_set(iid)

    def _go_node(self, iid):
        if iid not in self.nodes:
            return
        key, path = self.nodes[iid]
        if path == "/" and (self.host is None or self.host.key != key):
            path = self.cfg["last_paths"].get(key, ".")     # 首次进入：上次目录，没有则家目录
        self.navigate(path, key)

    # ---- 导航 ----
    def navigate(self, path, key=None, history=True, select=None):
        key = key or (self.host.key if self.host else None)
        if key is None:
            return
        srv = self.servers[key]
        self.gen += 1
        gen = self.gen
        self.loading = True
        first = self.host is None or self.host.key != key
        self.status(f"正在连接 {srv.host.label}…" if first else "正在读取…")

        def work():
            s = srv.sftp()
            try:
                real = s.realpath(path)
                return real, s.listdir(real, follow=True)
            except SftpError:
                if not first or path == ".":
                    raise
                real = s.realpath(".")     # 上次的目录已不存在：回到家目录
                return real, s.listdir(real, follow=True)

        def ok(r):
            if gen != self.gen:
                return
            self.loading = False
            real, entries = r
            if history and self.path and (self.host.key, self.path) != (key, real):
                self.back.append((self.host.key, self.path))
                self.forward.clear()
            changed = (self.host.key if self.host else None, self.path) != (key, real)
            self.host, self.path = srv.host, real
            self.cfg["last_paths"][key] = real
            self.all_entries = entries
            self.v_path.set(show(real))
            self.root.title(f"{srv.host.name} - {APP_TITLE}")
            self._fill_node(key, real, entries)
            self._reveal(key, real)
            if changed:
                self.v_filter.set("")
            self._render(select, keep=not changed)
            if self.stale:
                self.auto_refresh()

        def fail(e):
            if gen != self.gen:
                return
            self.loading = False
            self.v_path.set(show(self.path))
            self._update_controls()
            self.status(f"{srv.host.label if first else show(path)}：{e}")
            if self.stale:
                self.auto_refresh()        # 仍停在原目录，补上推迟的刷新
            self.error("无法打开", e)
        self.bg(work, ok, fail)

    def _on_address(self, _e):
        text = self.v_path.get().strip()
        if self.host and text:
            if text == show(self.path):
                text = self.path
            elif text == "~" or text.startswith("~/"):
                text = "." + text[1:]      # SFTP 起始目录即家目录
            elif not text.startswith("/"):
                text = rjoin(self.path, text)
            self.navigate(text)
            self.list.focus_set()

    def auto_refresh(self, select=None):
        """操作完成后的自动刷新；不打断用户正在进行的导航，推迟到它完成之后。"""
        self.stale = self.loading
        if not self.loading and self.path:
            self.navigate(self.path, history=False, select=select)

    def refresh(self):
        self.reload_hosts()
        if self.path:
            self.navigate(self.path, history=False)

    def _hist(self, src, dst):
        if src:
            if self.path:
                dst.append((self.host.key, self.path))
            key, path = src.pop()
            if key in self.servers:
                self.navigate(path, key, history=False)
            self._update_controls()

    def go_back(self):
        self._hist(self.back, self.forward)

    def go_forward(self):
        self._hist(self.forward, self.back)

    def go_up(self):
        if self.path not in ("", "/"):
            self.navigate(posixpath.dirname(self.path), select={posixpath.basename(self.path)})

    # ---- 列表 ----
    def _sort_by(self, col):
        self.sort_desc = not self.sort_desc if col == self.sort_col else False
        self.sort_col = col
        self._render()

    def _sort_key(self, e):
        a = e.attrs
        name = [int(x) if x.isdigit() and x.isascii() else x for x in re.split(r"([0-9]+)", show(e.name).lower())]
        return ({"mtime": a.mtime or 0, "size": a.size or 0, "type": file_type(e), "mode": a.mode or 0,
                 "owner": e.owner}.get(self.sort_col, 0), name)

    def _render(self, select=None, keep=True):
        if not self.path:
            return
        if select is None:
            select = {e.name for e in self.selection()} if keep else set()
        flt, hidden = self.v_filter.get().strip().lower(), self.v_hidden.get()
        items = [e for e in self.all_entries if (hidden or not e.name.startswith("."))
                 and not e.name.endswith(PART_SUFFIX) and flt in show(e.name).lower()]
        items.sort(key=self._sort_key, reverse=self.sort_desc)
        items.sort(key=lambda e: not e.opens_as_dir)       # 文件夹始终在前
        cut = {p for p, _d in self.clip[2]} if self.clip and self.clip[1] and self.clip[0] == self.host.key else ()
        self.list.delete(*self.list.get_children())
        self.entries = {}
        chosen = []
        for e in items:
            a = e.attrs
            tags = ("cut",) if rjoin(self.path, e.name) in cut else ("bad",) if a.is_link and not e.target else ()
            iid = self.list.insert("", "end", text=show(e.name), tags=tags,
                                   image=self.icon_dir if e.opens_as_dir else self.icon_file, values=(
                time.strftime("%Y-%m-%d %H:%M", time.localtime(a.mtime)) if a.mtime is not None else "",
                file_type(e), fmt_size(a.size) if a.is_file else "",
                stat.filemode(a.mode) if a.mode is not None else "", e.owner))
            self.entries[iid] = e
            if e.name in select:
                chosen.append(iid)
        if chosen:
            self.list.selection_set(chosen)
            self.list.focus(chosen[0])
            self.list.see(chosen[0])
        for key, title, _w in self.COLS:
            mark = (" ▼" if self.sort_desc else " ▲") if key == self.sort_col else ""
            self.list.heading(key, text=title + mark)
        self._update_controls()

    def _select_all(self, _e):
        self.list.selection_set(self.list.get_children())
        return "break"

    def _on_double(self, e):
        if self.list.identify_row(e.y):
            self.open_sel()
            return "break"

    def _on_menu(self, e):
        iid = self.list.identify_row(e.y)
        if iid and iid not in self.list.selection():
            self.list.selection_set(iid)
        elif not iid:
            self.list.selection_set(())
        self.list.focus_set()
        self._update_controls()
        for idx, need in self.menu_needs:
            self.menu.entryconfigure(idx, state="normal" if self._allowed(need) else "disabled")
        self.menu.tk_popup(e.x_root, e.y_root)

    def open_sel(self):
        sel = self.selection()
        if len(sel) != 1:
            return
        e = sel[0]
        path = rjoin(self.path, e.name)
        if e.opens_as_dir:
            self.navigate(path)
            return
        srv = self.server()
        self.status("正在读取…")

        def ok(doc):
            self._update_controls()
            self.editors.append(Editor(self, srv, path, doc))

        def fail(ex):
            self._update_controls()
            if isinstance(ex, (ConnLost, SftpError)):
                self.error("无法打开", ex)
            elif messagebox.askyesno("无法打开", f"{show(e.name)}：{ex}\n下载到本机？", parent=self.root):
                self._download([e])
        self.bg(lambda: TextDoc(read_small(srv.sftp(), path)), ok, fail)

    # ---- 快速操作 ----
    def _quick(self, fn, select=None):
        """在当前目录执行一个即时操作，完成后刷新（用户已离开该目录则不打扰）。"""
        srv, where = self.server(), (self.host.key, self.path)

        def finish():
            if self.host and (self.host.key, self.path) == where:
                self.auto_refresh(select)

        def fail(e):
            self.error("操作失败", e)
            finish()
        self.bg(lambda: fn(srv.sftp()), lambda _r: finish(), fail)

    def _ask_name(self, title, initial=""):
        name = NameDialog(self, title, initial).result
        if name is None:
            return None
        try:
            return check_name(name.strip())
        except (RfError, ValueError) as e:
            self.error(title, e)
            return None

    def new_folder(self):
        name = self._ask_name("新建文件夹")
        if name:
            path = rjoin(self.path, name)

            def fn(s):
                if s.exists(path):
                    raise RfError("已有同名项")
                s.mkdir(path)
            self._quick(fn, {name})

    def new_file(self):
        name = self._ask_name("新建文件")
        if name:
            path = rjoin(self.path, name)

            def fn(s):
                if s.exists(path):
                    raise RfError("已有同名项")
                s.close_handle(s.open(path, F_WRITE | F_CREAT | F_EXCL))
            self._quick(fn, {name})

    def rename_sel(self):
        sel = self.selection()
        if len(sel) != 1:
            return
        old = sel[0].name
        src = rjoin(self.path, old)
        try:
            check_not_protected(src)
        except RfError as e:
            self.error("重命名", e)
            return
        name = self._ask_name("重命名", show(old))
        if name and name != show(old):
            dst = rjoin(self.path, name)
            self._quick(lambda s: s.rename(src, dst), {name})

    def chmod_sel(self):
        sel = [e for e in self.selection() if not e.attrs.is_link or e.target]
        if not sel:
            return
        a = sel[0].target or sel[0].attrs
        mode = ModeDialog(self, stat.S_IMODE(a.mode or 0)).result
        if mode is not None:
            paths = [rjoin(self.path, e.name) for e in sel]

            def fn(s):
                for p in paths:
                    try:
                        s.setstat(p, mode=mode)
                    except SftpError as e:
                        raise RfError(f"{show(p)}：{e}")
            self._quick(fn)

    def copy_path(self):
        paths = [rjoin(self.path, e.name) for e in self.selection()] or [self.path]
        self.root.clipboard_clear()
        self.root.clipboard_append("\n".join(show(p) for p in paths))

    def open_terminal(self):
        if not self.path:
            return
        h = self.host
        try:
            args = [a for a in ssh_args(h) if a not in ("-T",)]
            args[1:1] = ["-t"]
            args += [f"{h.user}@{h.ip}", f"cd {shlex.quote(self.path)}; exec \"${{SHELL:-/bin/sh}}\" -l"]
            subprocess.Popen(args, creationflags=CREATE_NEW_CONSOLE, close_fds=True)
        except (RfError, OSError, ValueError) as e:
            self.error("打开终端失败", e)

    # ---- 剪贴板 ----
    def _clip(self, move):
        sel = self.selection()
        if sel:
            self.clip = (self.host.key, move, [(rjoin(self.path, e.name), e.attrs.is_dir) for e in sel])
            self._render()

    def copy_sel(self):
        self._clip(False)

    def cut_sel(self):
        self._clip(True)

    def paste_here(self):
        if not self._allowed("clip"):
            return
        key, move, items = self.clip
        src, dst, rdir = self.server(key), self.server(), self.path
        if move:
            if not self._confirm("移动", f"{src.host.label}\n{self._path_list(items)}\n\n"
                                         f"移动到：\n{dst.host.label}\n{show(rdir)}"):
                return                     # 剪贴板保留，可换个目录再粘贴
            self.clip = None
        title = f"{'移动' if move else '复制'} {self._title([p for p, _d in items])}"
        if src is dst:
            self._add_task(title, {key}, lambda job: paste(dst, items, rdir, move, job))
        else:
            self._add_task(title, {key, dst.host.key} if move else {dst.host.key},
                           lambda job: transfer(src, items, dst, rdir, move, job),
                           f"{src.host.name} → {dst.host.name}")
        self._update_controls()

    # ---- 传输与删除 ----
    @staticmethod
    def _title(paths):
        name = show(posixpath.basename(paths[0].replace("\\", "/").rstrip("/")))
        return name if len(paths) == 1 else f"{name} 等 {len(paths)} 项"

    @staticmethod
    def _path_list(items):
        return "\n".join(show(p) for p, _d in items[:10]) + (f"\n… 共 {len(items)} 项" if len(items) > 10 else "")

    def _confirm(self, title, text):
        """删除、移动前的确认，默认选「否」。"""
        return messagebox.askyesno(title, text, icon="warning", default="no", parent=self.root)

    def _ask_overwrite(self, names):
        """返回 True 覆盖 / False 跳过 / None 取消；没有重名时直接返回 False。"""
        if not names:
            return False
        text = "\n".join(show(n) for n in names[:8]) + ("\n…" if len(names) > 8 else "")
        return messagebox.askyesnocancel("已有同名项", f"{text}\n\n覆盖已有文件？（否 = 跳过）", parent=self.root)

    def _upload(self, paths):
        if not paths or not self.path:
            return
        names = [os.path.basename(p.rstrip("\\/")) for p in paths]
        if not all(names):
            self.error("上传", "不能上传整个磁盘")
            return
        if len(set(names)) < len(names):   # 从搜索结果拖入时可能来自不同目录，覆盖模式下会互相覆盖
            self.error("上传", "所选项目中有重名，请分次上传")
            return
        have = {e.name for e in self.all_entries}
        over = self._ask_overwrite([n for n in names if n in have])
        if over is None:
            return
        self._remember_local(os.path.dirname(paths[0]))
        srv, rdir = self.server(), self.path
        self._add_task(f"上传 {self._title(paths)}", {srv.host.key}, lambda job: upload(srv, paths, rdir, job, over))

    def _on_drop(self, paths):
        """拖入的文件上传到当前目录；有对话框打开时忽略。"""
        if self.root.grab_current() or (os.name == "nt" and self.root.attributes("-disabled")):
            return
        if not self.path:
            self.status("请先打开服务器目录")
            return
        self._upload(paths)

    def upload_files(self):
        self._upload(list(filedialog.askopenfilenames(parent=self.root, initialdir=self.cfg["local_dir"] or None)))

    def upload_folder(self):
        d = filedialog.askdirectory(parent=self.root, initialdir=self.cfg["local_dir"] or None, mustexist=True)
        if d:
            self._upload([os.path.normpath(d)])

    def _remember_local(self, d):
        self.cfg["local_dir"] = d

    def download_sel(self):
        self._download(self.selection())

    def _download(self, sel):
        if not sel:
            return
        what = self._download_items(sel)
        d = filedialog.askdirectory(parent=self.root, initialdir=self.cfg["local_dir"] or None, mustexist=True)
        if d:
            d = os.path.normpath(d)
            self._remember_local(d)
            self._download_to(d, *what)

    def _download_items(self, sel):
        used = set()
        return (self.server(), [(rjoin(self.path, e.name), e.opens_as_dir, (e.target or e.attrs).size) for e in sel],
                [local_name(e.name, used) for e in sel])

    def _download_to(self, d, srv, items, names):
        over = self._ask_overwrite([n for n in names if os.path.lexists(os.path.join(d, n))])
        if over is None:
            return
        self._add_task(f"下载 {self._title([p for p, _d, _s in items])}", (),
                       lambda job: download(srv, items, d, job, over), f"{srv.host.name} → {d}")

    # ---- 拖出下载 ----
    def _drag_press(self, e):
        self.drag = None
        iid = self.list.identify_row(e.y)
        if self.target is None or not iid or self.list.identify_region(e.x, e.y) not in ("tree", "cell"):
            return None
        # 按在已选中的项上时先保留多选，松手仍未拖动才改为只选这一项
        keep = not e.state & 0x5 and iid in self.list.selection()      # 0x5：Shift、Ctrl
        self.drag = {"iid": iid, "x": e.x, "y": e.y, "keep": keep, "what": None}
        if not keep:
            return None
        self.list.focus_set()
        self.list.focus(iid)
        return "break"

    def _drag_move(self, e):
        g = self.drag
        if not g:
            return
        if g["what"] is None:
            if max(abs(e.x - g["x"]), abs(e.y - g["y"])) < self.px(6):
                return
            if g["iid"] not in self.list.selection():
                self.drag = None
                return
            g["what"] = self._download_items(self.selection())
        self.list.configure(cursor="plus" if self.target.under_cursor() else "no" if os.name == "nt" else "circle")

    def _drag_end(self):
        g, self.drag = self.drag, None
        self.list.configure(cursor="")
        return g

    def _drag_release(self, _e):
        g = self._drag_end()
        if not g:
            return
        if g["what"] is None:
            if g["keep"] and self.list.exists(g["iid"]):
                self.list.selection_set(g["iid"])
            return
        chain = self.target.under_cursor()
        if chain:
            self.bg(lambda: self.target.folder(chain), lambda d: self._download_to(d, *g["what"]),
                    lambda x: self.error("下载", x))

    def delete_sel(self):
        sel = self.selection()
        if not sel:
            return
        items = [(rjoin(self.path, e.name), e.attrs.is_dir) for e in sel]
        try:
            for p, _d in items:
                check_not_protected(p)
        except RfError as e:
            self.error("删除", e)
            return
        if not self._confirm("永久删除", f"{self.host.label}\n\n{self._path_list(items)}\n\n永久删除？"):
            return
        srv = self.server()
        self._add_task(f"删除 {self._title([p for p, _d in items])}", {srv.host.key},
                       lambda job: delete(srv, items, job))

    # ---- 任务 ----
    def _add_task(self, title, affected, fn, where=None):
        """任务串行执行。affected 为内容会变化的服务器 key，结束时若正在浏览其中之一则刷新。"""
        iid = self.task_list.insert("", "end", values=(f"{title}    [{where or self.host.name}]", "等待中", "", ""))
        self.task_list.see(iid)
        job = self.jobs[iid] = Job()
        self.tasks.put((iid, job, fn, affected))

    def _task_loop(self):
        while True:
            iid, job, fn, affected = self.tasks.get()
            err = None
            try:
                job.check()
                self.events.put((lambda i: self.task_list.set(i, "status", "进行中"), iid))
                fn(job)
            except Cancelled:
                err = "已停止"
            except Exception as e:         # 任务线程不能因单个任务异常退出
                err = str(e) if isinstance(e, (RfError, OSError)) else f"{type(e).__name__}: {e}"
            self.events.put((self._task_done, (iid, job, affected, err)))

    @staticmethod
    def _progress(job):
        parts = [f"{job.done} 项"] if job.done else []
        if job.total:
            parts.append(f"{min(100, job.bytes * 100 // job.total)}%  {fmt_size(job.bytes)} / {fmt_size(job.total)}")
        elif job.bytes:
            parts.append(fmt_size(job.bytes))
        return "    ".join(parts)

    def _task_done(self, arg):
        iid, job, affected, err = arg
        self.jobs.pop(iid, None)
        bad = err or job.errors
        status = "已停止" if err == "已停止" else "失败" if err else "部分失败" if job.errors and job.done \
            else "失败" if job.errors else "完成"
        notes = [err] if err and err != "已停止" else []
        if job.errors:
            notes.append(f"{len(job.errors)} 项失败：{job.errors[0]}")
        if job.skipped:
            notes.append(f"跳过 {len(job.skipped)} 项：{job.skipped[0]}")
        for col, v in (("status", status), ("progress", self._progress(job)), ("message", "；".join(notes))):
            self.task_list.set(iid, col, v)
        self.task_list.item(iid, tags=("bad" if bad else "ok",))
        lines = [err] if err else []
        for title, items in (("失败", job.errors), ("跳过", job.skipped)):
            lines += [f"{title}（{len(items)}）", *items[:2000]] if items else []
        self.task_detail[iid] = "\n".join(lines)
        if self.host and self.host.key in affected:
            self.auto_refresh()

    def _show_task(self, e):
        iid = self.task_list.identify_row(e.y)
        text = self.task_detail.get(iid)
        if not text:
            return
        top = tk.Toplevel(self.root)
        top.title(self.task_list.set(iid, "name"))
        top.geometry(f"{self.px(760)}x{self.px(420)}")
        t = tk.Text(top, wrap="char", font="TkFixedFont")
        sb = ttk.Scrollbar(top, orient="vertical", command=t.yview)
        t.configure(yscrollcommand=auto_scroll(sb, t, side="right", fill="y"))
        t.pack(side="left", fill="both", expand=True)
        t.insert("1.0", text)
        t.configure(state="disabled")

    def stop_tasks(self):
        for iid in self.task_list.selection():
            if iid in self.jobs:
                self.jobs[iid].token.set()

    def clear_tasks(self):
        for iid in self.task_list.get_children():
            if iid not in self.jobs:
                self.task_list.delete(iid)
                self.task_detail.pop(iid, None)

    # ---- 退出 ----
    def on_close(self):
        for ed in list(self.editors):
            if not ed.close():
                return
        if self.jobs and not messagebox.askyesno("退出", f"还有 {len(self.jobs)} 个任务未完成，停止并退出？",
                                                 parent=self.root):
            return
        for job in self.jobs.values():
            job.token.set()
        self.cfg["tree_width"] = round(self.panes.sashpos(0) / self.scale)
        self.root.withdraw()
        self._shutdown(time.monotonic() + 5)

    def _shutdown(self, deadline):
        """给任务几秒清理服务器上的临时文件，再断开连接。"""
        try:
            while True:
                fn, arg = self.events.get_nowait()
                if fn == self._task_done:
                    self.jobs.pop(arg[0], None)
        except queue.Empty:
            pass
        if self.jobs and time.monotonic() < deadline:
            self.root.after(100, lambda: self._shutdown(deadline))
            return
        try:
            self.cfg.update(width=int(self.root.winfo_width() / self.scale),
                            height=int(self.root.winfo_height() / self.scale),
                            show_hidden=bool(self.v_hidden.get()))
            # 路径含非 UTF-8 字节时无法写入 JSON 文件，不记忆
            self.cfg["last_paths"] = {k: p for k, p in self.cfg["last_paths"].items() if show(p) == p}
            save_config(self.cfg)
        except (OSError, ValueError, tk.TclError):
            pass
        self.destroyed = True
        for s in self.servers.values():
            s.close()
        self.root.destroy()

    def run(self):
        self.root.mainloop()


def center(top, root):
    """把对话框放到主窗口中央。"""
    top.update_idletasks()
    x = root.winfo_rootx() + (root.winfo_width() - top.winfo_reqwidth()) // 2
    y = root.winfo_rooty() + (root.winfo_height() - top.winfo_reqheight()) // 3
    top.geometry(f"+{max(0, x)}+{max(0, y)}")


class NameDialog:
    """名称输入框：result 为输入内容，取消为 None。"""

    def __init__(self, app, title, initial=""):
        self.result = None
        top = self.top = tk.Toplevel(app.root)
        top.title(title)
        top.transient(app.root)
        top.resizable(False, False)
        frm = ttk.Frame(top, padding=app.px(16))
        frm.pack()
        ttk.Label(frm, text="名称").pack(anchor="w")
        self.v_name = tk.StringVar(value=initial)
        e = ttk.Entry(frm, textvariable=self.v_name, width=44)
        e.pack(fill="x", pady=(app.px(6), app.px(16)))
        ttk.Button(frm, text="取消", command=top.destroy).pack(side="right")
        ttk.Button(frm, text="确定", command=self.ok, style="Accent.TButton").pack(side="right", padx=app.px(6))
        top.bind("<Return>", lambda _e: self.ok())
        top.bind("<Escape>", lambda _e: top.destroy())
        center(top, app.root)
        top.grab_set()
        e.focus_set()
        e.selection_range(0, "end")
        e.icursor("end")
        top.wait_window()

    def ok(self):
        self.result = self.v_name.get()
        self.top.destroy()


class ModeDialog:
    """权限对话框：result 为新权限位，取消为 None。"""

    def __init__(self, app, mode):
        self.result = None
        top = self.top = tk.Toplevel(app.root)
        top.title("权限")
        top.transient(app.root)
        top.resizable(False, False)
        frm = ttk.Frame(top, padding=app.px(12))
        frm.pack()
        self.special = mode & 0o7000
        self.bits = {}
        for c, text in enumerate(("读", "写", "执行")):
            ttk.Label(frm, text=text).grid(row=0, column=c + 1, padx=app.px(8))
        for r, text in enumerate(("属主", "属组", "其他")):
            ttk.Label(frm, text=text).grid(row=r + 1, column=0, sticky="w", padx=(0, app.px(8)))
            for c in range(3):
                bit = 1 << (8 - r * 3 - c)
                v = self.bits[bit] = tk.BooleanVar(value=bool(mode & bit))
                ttk.Checkbutton(frm, variable=v, command=self._from_bits).grid(row=r + 1, column=c + 1, pady=2)
        self.v_oct = tk.StringVar(value=f"{mode:03o}")
        ttk.Label(frm, text="数值").grid(row=4, column=0, sticky="w", pady=(app.px(8), 0))
        e = ttk.Entry(frm, textvariable=self.v_oct, width=8)
        e.grid(row=4, column=1, columnspan=3, sticky="we", pady=(app.px(8), 0))
        e.bind("<KeyRelease>", self._from_oct)
        btns = ttk.Frame(frm)
        btns.grid(row=5, column=0, columnspan=4, sticky="e", pady=(app.px(12), 0))
        self.b_ok = ttk.Button(btns, text="确定", command=self.ok, style="Accent.TButton")
        self.b_ok.pack(side="left", padx=app.px(6))
        ttk.Button(btns, text="取消", command=top.destroy).pack(side="left")
        top.bind("<Return>", lambda _e: self.ok())
        top.bind("<Escape>", lambda _e: top.destroy())
        center(top, app.root)
        top.grab_set()
        e.focus_set()
        top.wait_window()

    def _value(self):
        t = self.v_oct.get().strip()
        return int(t, 8) if re.fullmatch(r"[0-7]{3,4}", t) else None

    def _from_bits(self):
        self.v_oct.set(f"{self.special | sum(b for b, v in self.bits.items() if v.get()):03o}")
        self.b_ok.configure(state="normal")

    def _from_oct(self, _e=None):
        m = self._value()
        self.b_ok.configure(state="disabled" if m is None else "normal")
        if m is not None:
            self.special = m & 0o7000
            for b, v in self.bits.items():
                v.set(bool(m & b))

    def ok(self):
        m = self._value()
        if m is not None:
            self.result = m
            self.top.destroy()


class Editor:
    """文本编辑窗口：Ctrl+S 保存回服务器；保存前核对服务器上的内容，被他人改过时先确认。"""

    def __init__(self, app, srv, path, doc):
        self.app, self.srv, self.path, self.doc = app, srv, path, doc
        self.saving = False
        top = self.top = tk.Toplevel(app.root)
        top.geometry(f"{app.px(900)}x{app.px(640)}")
        bar = ttk.Frame(top, padding=app.px(6))
        bar.pack(fill="x")
        self.b_save = ttk.Button(bar, text="保存", command=self.save, style="Accent.TButton")
        self.b_save.pack(side="left")
        self.v_info = tk.StringVar(value=f"{doc.encoding}    {'CRLF' if doc.crlf else 'LF'}")
        ttk.Label(bar, textvariable=self.v_info).pack(side="right")
        body = ttk.Frame(top)
        body.pack(fill="both", expand=True)
        t = self.text = tk.Text(body, wrap="none", undo=True, maxundo=1000, font="TkFixedFont")
        ys = ttk.Scrollbar(body, orient="vertical", command=t.yview)
        xs = ttk.Scrollbar(body, orient="horizontal", command=t.xview)
        t.configure(yscrollcommand=ys.set, xscrollcommand=xs.set)
        xs.pack(side="bottom", fill="x")
        ys.pack(side="right", fill="y")
        t.pack(side="left", fill="both", expand=True)
        t.insert("1.0", doc.text)
        t.edit_reset()
        t.edit_modified(False)
        t.mark_set("insert", "1.0")
        t.bind("<<Modified>>", lambda _e: self._title())
        t.bind("<Control-s>", lambda _e: (self.save(), "break")[1])
        top.protocol("WM_DELETE_WINDOW", self.close)
        self._title()
        t.focus_set()

    def _title(self):
        mark = "* " if self.text.edit_modified() else ""
        self.top.title(f"{mark}{show(self.path)} - {self.srv.host.name}")

    def save(self, force=False):
        if self.saving or not (force or self.text.edit_modified()):
            return
        text = self.text.get("1.0", "end-1c")
        try:
            data = self.doc.encode(text)
        except UnicodeEncodeError:
            messagebox.showerror("保存失败", f"内容含有 {self.doc.encoding} 无法表示的字符", parent=self.top)
            return
        self.saving = True
        self.b_save.configure(state="disabled")
        self.text.edit_modified(False)     # 保存期间的新改动会重新置位
        self.v_info.set("正在保存…")
        old = self.doc.raw

        def work():
            s = self.srv.sftp()
            if not force and read_small(s, self.path) != old:
                return False
            write_small(s, self.path, data)
            return True

        def end(info):
            self.saving = False
            if self.top.winfo_exists():
                self.b_save.configure(state="normal")
                self.v_info.set(info)

        def ok(saved):
            if saved:
                self.doc.raw = data
                end(time.strftime("已保存 %H:%M:%S"))
                if self.app.host and self.app.host.key == self.srv.host.key \
                        and self.app.path == posixpath.dirname(self.path):
                    self.app.auto_refresh()
                return
            end("未保存")
            self.text.edit_modified(True)
            if messagebox.askyesno("文件已变化", "服务器上的文件已被修改，覆盖？", icon="warning",
                                   default="no", parent=self.top):
                self.save(force=True)

        def fail(e):
            end("保存失败")
            self.text.edit_modified(True)
            messagebox.showerror("保存失败", str(e), parent=self.top)
        self.app.bg(work, ok, fail)

    def close(self):
        """返回是否已关闭。"""
        if self.saving:
            return False
        if self.text.edit_modified() and not messagebox.askyesno(
                "未保存", f"{show(self.path)}\n放弃未保存的修改？", default="no", parent=self.top):
            return False
        self.app.editors.remove(self)
        self.top.destroy()
        return True


# ---------------------------------------------------------------------------
# 自测：不连任何服务器。找得到 sftp-server 时用它在本机临时目录里验证完整文件操作
# ---------------------------------------------------------------------------

def find_sftp_server():
    cands = ["/usr/lib/openssh/sftp-server", "/usr/libexec/openssh/sftp-server", "/usr/libexec/sftp-server"]
    if os.name != "nt":                    # Windows 版 sftp-server 的路径形式不同，且没有 cp/mv
        for p in cands:
            if os.path.isfile(p):
                return p
    return None


def selftest():
    failures = []

    def check(name, cond):
        print(("PASS " if cond else "FAIL ") + name)
        if not cond:
            failures.append(name)

    def raises(fn, exc=RfError):
        try:
            fn()
        except exc:
            return True
        return False

    tmp = os.path.realpath(tempfile.mkdtemp(prefix="rf_test_"))
    try:
        # 1. 服务器记录与配置
        hp = os.path.join(tmp, "hosts.json")
        with open(hp, "w", encoding="utf-8") as f:
            json.dump({"hosts": {
                "10.0.0.1:22": {"ip": "10.0.0.1", "port": 22, "user": "root", "alias": "web",
                                "remark": "澳大利亚(我的)", "legacy": True},
                "10.0.0.2": {"port": "2222", "user": "admin"},
                "a": {"ip": "-oProxyCommand=x", "port": 22, "user": "root"},
                "b": {"ip": "1.1.1.1", "port": 22, "user": "-x"}, "c": None}}, f)
        hs = load_hosts(hp)
        check("读取服务器记录，跳过非法条目", [h.key for h in hs] == ["admin@10.0.0.2:2222", "root@10.0.0.1:22"])
        check("备注优先显示", [h.label for h in hs] == ["admin@10.0.0.2:2222", "澳大利亚(我的)（root@10.0.0.1:22）"])
        check("旧服务器才放开 ssh-rsa", [h.legacy for h in hs] == [False, True]
              and legacy_args(False) == [] and "HostKeyAlgorithms=+ssh-rsa" in legacy_args(True))
        check("无记录文件", load_hosts(hp + ".none") == [])
        cp = os.path.join(tmp, "cfg", "config.json")
        cfg = load_config(cp)
        cfg["last_paths"]["k"] = "/srv"
        save_config(cfg, cp)
        check("配置往返", load_config(cp) == cfg)

        # 2. 文件名
        check("本机文件名清洗", [local_name(x) for x in ("a:b", "..", "con.txt", "x. ", "..\\e", "a/b")]
              == ["a_b", "_", "_con.txt", "x", ".._e", "a_b"])
        used = set()
        check("大小写重名", [local_name(x, used) for x in ("A.txt", "a.txt")] == ["A.txt", "a (2).txt"])
        check("副本命名", (copy_name("a.txt", False, {"a.txt"}), copy_name("d.x", True, {"d.x", "d.x - 副本"}))
              == ("a - 副本.txt", "d.x - 副本 (2)"))
        check("系统目录保护", all(raises(lambda p=p: check_not_protected(p)) for p in ("/", "/etc", "/usr/", "//var"))
              and not raises(lambda: check_not_protected("/srv/app")))
        check("名称校验", all(raises(lambda n=n: check_name(n)) for n in ("", ".", "..", "a/b")))
        check("显示名替换控制字符", show("a\n\u202eb") == "a\ufffd\ufffdb" and show("\udcff") == "\ufffd")

        # 3. 文本往返
        for name, raw in (("utf8", "中文\n".encode()), ("bom", b"\xef\xbb\xbfa\r\nb\r\n"),
                          ("gbk", "中文\r\n".encode("gbk")), ("mixed", b"a\r\nb\n"), ("empty", b"")):
            d = TextDoc(raw)
            check(f"文本往返 {name}", d.encode(d.text) == raw)
        check("二进制识别", raises(lambda: TextDoc(b"a\x00b")))
        check("错误说明", "免密" in explain_ssh("x: Permission denied (publickey).")
              and "指纹" in explain_ssh("Host key verification failed."))
        check("启动失败可读", raises(lambda: Sftp([os.path.join(tmp, "nope")]), ConnLost))
        noisy = [sys.executable, "-c", "print('welcome to server'); input()"]
        check("非 SFTP 输出可识别", raises(lambda: Sftp(noisy), ConnLost))

        # 4. 拖放：投递一条真实的 WM_DROPFILES 消息
        if os.name == "nt" and tk is not None:
            want = ["C:\\a b\\中文.txt", "D:\\dir"]
            check("接收资源管理器拖放", _selftest_drop(want) == want)
        else:
            print("SKIP 拖放（仅 Windows）")
        if os.name == "nt":
            t = DropTarget()
            check("识别桌面文件夹", os.path.isdir(t.desktop()))
            check("枚举资源管理器窗口", t.explorer_folder(set()) == "")

        # 5. 完整文件操作
        exe = find_sftp_server()
        if not exe:
            print("SKIP 文件操作（本机没有可用的 sftp-server）")
        else:
            _selftest_ops(exe, tmp, check, raises)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("ALL PASS" if not failures else f"{len(failures)} FAILED")
    return 1 if failures else 0


def _selftest_drop(paths):
    import ctypes
    from ctypes import wintypes as w
    k32, u32 = ctypes.WinDLL("kernel32"), ctypes.WinDLL("user32")
    k32.GlobalAlloc.argtypes, k32.GlobalAlloc.restype = [w.UINT, ctypes.c_size_t], ctypes.c_void_p
    k32.GlobalLock.argtypes, k32.GlobalLock.restype = [ctypes.c_void_p], ctypes.c_void_p
    k32.GlobalUnlock.argtypes = [ctypes.c_void_p]
    u32.PostMessageW.argtypes = [w.HWND, w.UINT, w.WPARAM, w.LPARAM]
    # DROPFILES 结构：路径偏移 20、坐标、fNC、fWide=1，其后为双 NUL 结尾的 UTF-16 路径表
    data = struct.pack("<IiiII", 20, 0, 0, 0, 1) + ("\0".join(paths) + "\0\0").encode("utf-16-le")
    got = queue.Queue()
    root = tk.Tk()
    try:
        tree = ttk.Treeview(root)
        tree.pack()
        root.update()
        drop = FileDrop(tree, got.put)
        h = k32.GlobalAlloc(0x42, len(data))
        ctypes.memmove(k32.GlobalLock(h), data, len(data))
        k32.GlobalUnlock(h)
        u32.PostMessageW(drop.hwnd, WM_DROPFILES, h, 0)
        end = time.monotonic() + 5
        while got.empty() and time.monotonic() < end:
            root.update()
            time.sleep(0.01)
        return None if got.empty() else got.get()
    finally:
        root.destroy()


def _selftest_ops(exe, tmp, check, raises):
    class LocalServer(Server):
        def _sftp_argv(self):
            return [exe]

        def _shell_argv(self):
            return ["sh", "-s"]

    def put(p, data=b"x"):
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb") as f:
            f.write(data)

    def get(p):
        with open(p, "rb") as f:
            return f.read()

    srv = LocalServer(Host("127.0.0.1", 22, "t"))
    loc, rem, back = (os.path.join(tmp, x) for x in ("loc", "rem", "back"))
    for d in (loc, rem, back):
        os.mkdir(d)
    try:
        big = os.urandom(5 * 1024 * 1024 + 123)
        put(f"{loc}/d/big.bin", big)
        put(f"{loc}/d/sub/空 格'\"$x.txt", b"hello")
        put(f"{loc}/d/empty", b"")
        os.mkdir(f"{loc}/d/emptydir")
        os.symlink(loc, f"{loc}/d/loop")
        os.utime(f"{loc}/d/big.bin", (1600000000, 1600000000))
        j = Job()
        upload(srv, [f"{loc}/d"], rem, j)
        check("上传目录", get(f"{rem}/d/big.bin") == big and get(f"{rem}/d/sub/空 格'\"$x.txt") == b"hello"
              and os.path.isdir(f"{rem}/d/emptydir") and not j.errors and j.done == 3)
        check("上传保留修改时间、跳过目录链接", int(os.stat(f"{rem}/d/big.bin").st_mtime) == 1600000000
              and len(j.skipped) == 1 and not os.path.lexists(f"{rem}/d/loop"))
        check("进度", j.bytes == j.total == len(big) + 5)

        put(f"{loc}/f.txt", b"new")
        put(f"{rem}/real.txt", b"old")
        os.chmod(f"{rem}/real.txt", 0o640)
        os.symlink("real.txt", f"{rem}/f.txt")
        j = Job()
        upload(srv, [f"{loc}/f.txt"], rem, j)
        check("同名默认跳过", get(f"{rem}/real.txt") == b"old" and len(j.skipped) == 1)
        upload(srv, [f"{loc}/f.txt"], rem, Job(), overwrite=True)
        check("覆盖保留权限和链接", get(f"{rem}/real.txt") == b"new" and os.path.islink(f"{rem}/f.txt")
              and stat.S_IMODE(os.stat(f"{rem}/real.txt").st_mode) == 0o640)

        os.symlink("/", f"{rem}/d/root")
        os.mkfifo(f"{rem}/d/fifo")
        j = Job()
        download(srv, [(f"{rem}/d", True, None)], back, j)
        check("下载目录", get(f"{back}/d/big.bin") == big and get(f"{back}/d/empty") == b""
              and int(os.stat(f"{back}/d/big.bin").st_mtime) == 1600000000 and not j.errors)
        check("下载跳过目录链接和管道", len(j.skipped) == 2 and not os.path.lexists(f"{back}/d/root"))
        j = Job()
        download(srv, [(f"{rem}/d/empty", False, 0), (f"{rem}/none", False, 0)], f"{back}/d", j)
        check("下载同名跳过、失败如实汇总", len(j.skipped) == 1 and len(j.errors) == 1)
        if os.path.exists("/proc/version"):
            buf = bytearray()
            srv.sftp().read_to("/proc/version", buf.extend)
            check("大小为 0 的虚拟文件", bytes(buf) == get("/proc/version"))

        j = Job()
        real_add = j.add_bytes
        j.add_bytes = lambda n: (real_add(n), j.token.set())
        cancelled = raises(lambda: upload(srv, [f"{loc}/d/big.bin"], f"{rem}/d/emptydir", j), Cancelled)
        check("取消上传并清理临时文件", cancelled and os.listdir(f"{rem}/d/emptydir") == [])

        j = Job()
        paste(srv, [(f"{rem}/d/sub", True), (f"{rem}/real.txt", False)], rem, False, j)
        paste(srv, [(f"{rem}/real.txt", False)], rem, False, j)
        check("复制与重名副本", os.path.exists(f"{rem}/sub/空 格'\"$x.txt") and get(f"{rem}/real - 副本.txt") == b"new"
              and os.path.exists(f"{rem}/real - 副本 (2).txt") and not j.errors)
        j = Job()
        paste(srv, [(f"{rem}/d", True)], f"{rem}/d/sub", True, j)
        paste(srv, [(f"{rem}/d/sub", True)], rem, True, j)
        check("禁止移入自身、移动不覆盖", len(j.errors) == 2 and os.path.isdir(f"{rem}/d/sub"))
        paste(srv, [(f"{rem}/sub", True)], f"{rem}/d/emptydir", True, Job())
        check("移动", os.path.isdir(f"{rem}/d/emptydir/sub") and not os.path.exists(f"{rem}/sub"))
        job = Job()
        t0 = time.monotonic()
        threading.Timer(0.5, job.token.set).start()
        check("取消远端命令", raises(lambda: srv.shell("sleep 30", job.token), Cancelled) and time.monotonic() - t0 < 5)

        s = srv.sftp()
        check("重命名不覆盖", raises(lambda: s.rename(f"{rem}/real.txt", f"{rem}/f.txt")))
        raw = b"\xff\xfe name"
        put(os.path.join(os.fsencode(rem), raw))
        names = {e.name: e for e in s.listdir(rem, follow=True)}
        check("非 UTF-8 文件名往返", _s(raw) in names)
        check("链接目标识别", names["f.txt"].attrs.is_link and names["f.txt"].target.is_file)
        write_small(s, f"{rem}/f.txt", b"n")
        check("编辑保存（变短）", read_small(s, f"{rem}/f.txt") == b"n" and os.path.islink(f"{rem}/f.txt"))
        check("错误文案", raises(lambda: s.listdir(f"{rem}/none"), SftpError))

        keep = os.path.join(tmp, "keep")
        put(f"{keep}/k")
        os.symlink(keep, f"{rem}/d/link")
        for i in range(150):
            put(f"{rem}/d/many/{i}")
        j = Job()
        delete(srv, [(f"{rem}/d", True), (_s(os.path.join(os.fsencode(rem), raw)), False)], j)
        check("递归删除不进入链接", not os.path.exists(f"{rem}/d") and os.path.exists(f"{keep}/k") and not j.errors)
        check("拒绝删除系统目录", raises(lambda: delete(srv, [("/etc", True)], Job())))

        _selftest_transfer(LocalServer, tmp, srv, put, get, check, raises)

        s.proc.kill()
        check("断线报错", raises(lambda: [s.realpath(".") for _ in range(50)], ConnLost))
        check("断线后自动重连", srv.sftp().realpath(rem) == rem)
    finally:
        srv.close()


def _selftest_transfer(LocalServer, tmp, a, put, get, check, raises):
    x, y = os.path.join(tmp, "x"), os.path.join(tmp, "y")
    big = os.urandom(5 * 1024 * 1024 + 7)

    def build():
        for d in (x, y):
            shutil.rmtree(d, ignore_errors=True)
            os.mkdir(d)
        put(f"{x}/d/sub/big", big)
        put(f"{x}/d/key", b"k")
        put(f"{x}/d/empty", b"")
        os.chmod(f"{x}/d/key", 0o600)
        os.symlink("key", f"{x}/d/link")
        os.symlink("/", f"{x}/d/root")
        os.chmod(f"{x}/d/sub", 0o555)
        os.utime(f"{x}/d", (1600000000, 1600000000))

    def mode(p):
        return stat.S_IMODE(os.stat(p).st_mode)

    def unlock():
        for d in (x, y):
            for base, _ds, _fs in os.walk(d):
                os.chmod(base, 0o755)
    b = LocalServer(Host("127.0.0.2", 22, "t"))
    try:
        build()
        j = Job()
        transfer(a, [(f"{x}/d", True)], b, y, False, j)
        check("跨服务器复制目录", get(f"{y}/d/sub/big") == big and get(f"{y}/d/empty") == b"" and not j.errors
              and os.path.exists(f"{x}/d/sub/big") and j.done == 5 and j.bytes == len(big) + 1)
        check("跨服务器保留权限、时间、链接", mode(f"{y}/d/key") == 0o600 and mode(f"{y}/d/sub") == 0o555
              and int(os.stat(f"{y}/d").st_mtime) == 1600000000
              and os.readlink(f"{y}/d/link") == "key" and os.readlink(f"{y}/d/root") == "/")
        j = Job()
        transfer(a, [(f"{x}/d/key", False)], b, f"{y}/d", False, j)
        transfer(a, [(f"{x}/d/key", False)], b, f"{y}/d", True, j)
        check("跨服务器重名：复制改名、移动拒绝", get(f"{y}/d/key - 副本") == b"k" and len(j.errors) == 1
              and os.path.exists(f"{x}/d/key"))
        j = Job()
        transfer(a, [(f"{x}/d", True)], b, f"{x}/d", False, j)
        check("识别同一台机器，禁止复制进自身", len(j.errors) == 1 and len(os.listdir(f"{x}/d")) == 5)

        unlock()
        build()
        os.chmod(f"{x}/d/sub", 0o755)
        j = Job()
        transfer(a, [(f"{x}/d", True)], b, y, True, j)
        check("跨服务器移动", get(f"{y}/d/sub/big") == big and not os.path.exists(f"{x}/d") and not j.errors)

        unlock()
        build()
        os.mkfifo(f"{x}/d/fifo")
        j = Job()
        transfer(a, [(f"{x}/d", True)], b, y, True, j)
        check("移动不完整时保留全部源文件", get(f"{x}/d/sub/big") == big and os.path.exists(f"{x}/d/key") and j.errors)

        j = Job()
        real_add = j.add_bytes
        j.add_bytes = lambda n: (real_add(n), j.token.set())
        cancelled = raises(lambda: transfer(a, [(f"{x}/d/sub/big", False)], b, y, True, j), Cancelled)
        check("取消跨服务器移动：源保留、临时文件清理", cancelled and get(f"{x}/d/sub/big") == big and os.listdir(y) == ["d"])
        j = Job()
        j.add_bytes = lambda n: b.sftp("transfer").proc.kill() if b.sftp("transfer").alive else None
        check("目标断线：源保留并报错", raises(lambda: transfer(a, [(f"{x}/d/sub/big", False)], b, y, True, j), ConnLost)
              and get(f"{x}/d/sub/big") == big)
    finally:
        unlock()
        b.close()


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
