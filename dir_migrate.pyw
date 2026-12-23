#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
DirMigrate —— 把 C 盘的大目录（典型：整个用户目录 C:\\Users\\<用户名>）永久迁移到其他磁盘，给 C 盘腾空间。

用法（在需要迁移的那台 Windows 电脑上运行）：
  双击运行（GUI，会提示以管理员身份重新启动）   dir_migrate.pyw
  自测（只用临时目录，不碰任何真实目录）        python dir_migrate.pyw --selftest

原理：「复制 + 目录联接（junction）」
  1. robocopy 把 C:\\Users\\mzh 完整复制到 D:\\Users\\mzh（保留 ACL/所有者/时间戳，目录联接原样复制）；
  2. 把原目录改名为 C:\\Users\\mzh.dirmigrate_bak_<时间>（改名失败 = 有程序占用，原样停止）；
  3. 从备份再增量同步一遍（/MIR），然后逐个文件核对大小与修改时间，
     robocopy 处理不了的「应用执行别名」等重解析点由本工具按原始数据复制；
  4. 在原位置创建目录联接 C:\\Users\\mzh -> D:\\Users\\mzh。
     注册表 ProfileImagePath 不改，所有程序仍按 C:\\Users\\mzh 访问，数据实际在 D 盘；
  5. 用户登录确认正常后，在界面点「删除旧备份」才真正释放 C 盘空间。
  任何一步失败都会回滚到原状；也支持「还原到原位置」。

要求：管理员权限；被迁移的用户必须已注销（不能迁移当前登录用户自己的目录，需用另一个管理员账户操作）；
目标盘为本机固定 NTFS 磁盘。迁移记录与日志在 %ProgramData%\\DirMigrate。
只依赖 Python 3.8+ 标准库 + tkinter + Windows 自带 robocopy。
"""

import ctypes
import datetime
import json
import os
import queue
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from ctypes import wintypes

try:
    import winreg
except ImportError:  # 非 Windows
    winreg = None

APP_TITLE = "目录迁移（C 盘瘦身）"
BAK_TAG = ".dirmigrate_bak_"
OLD_TAG = ".dirmigrate_old_"
RESTORE_TAG = ".dirmigrate_restore"
PROBE_TAG = ".dirmigrate_probe"
SPACE_MARGIN = 1 << 30  # 目标盘至少多留 1 GB

FILE_ATTRIBUTE_READONLY = 0x1
FILE_ATTRIBUTE_DIRECTORY = 0x10
FILE_ATTRIBUTE_NORMAL = 0x80
FILE_ATTRIBUTE_REPARSE_POINT = 0x400
FILE_ATTRIBUTE_ENCRYPTED = 0x4000
IO_REPARSE_TAG_MOUNT_POINT = 0xA0000003
IO_REPARSE_TAG_SYMLINK = 0xA000000C
NAME_SURROGATE_BIT = 0x20000000
# robocopy 无法复制、需要按原始重解析数据复制的类型：应用执行别名、WSL 符号链接/套接字/FIFO 等
RAW_TAGS = {0x8000001B, 0xA000001D, 0x80000023, 0x80000024, 0x80000025, 0x80000026}

CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

STATE_TEXT = {
    "copying": "复制未完成（原目录未改动）",
    "switching": "切换中断！需处理",
    "migrated": "已迁移，旧备份待删除",
    "migrated_clean": "已迁移",
    "restoring": "还原中断！需处理",
    "restored": "已还原，旧副本待删除",
    "restored_clean": "已还原",
    "abandoned": "已放弃",
}

OPTS = {"allow_same_volume": False}  # 仅自测放开同盘限制


def home_dir():
    base = os.environ.get("DIRMIGRATE_HOME") or os.path.join(
        os.environ.get("ProgramData", r"C:\ProgramData"), "DirMigrate")
    os.makedirs(os.path.join(base, "logs"), exist_ok=True)
    return base


def now_ts():
    return datetime.datetime.now().strftime("%Y%m%d_%H%M%S")


def now_text():
    return datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def fmt_size(n):
    n = float(n)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or unit == "TB":
            return ("%.0f %s" if unit == "B" else "%.2f %s") % (n, unit)
        n /= 1024


# ---------------------------------------------------------------- 路径与 Win32

def ext(p):
    """转成 \\\\?\\ 长路径形式，避免用户目录里超过 260 字符的路径出错。"""
    if p.startswith("\\\\?\\"):
        return p
    p = os.path.abspath(p)
    if p.startswith("\\\\"):
        return "\\\\?\\UNC\\" + p[2:]
    return "\\\\?\\" + p


def strip_ext(p):
    for pre in ("\\\\?\\UNC\\", "\\??\\UNC\\"):
        if p.startswith(pre):
            return "\\\\" + p[len(pre):]
    for pre in ("\\\\?\\", "\\??\\"):
        if p.startswith(pre):
            return p[len(pre):]
    return p


def norm(p):
    return os.path.normcase(os.path.abspath(strip_ext(p))).rstrip("\\/")


def is_within(child, parent):
    c, p = norm(child), norm(parent)
    return c == p or c.startswith(p + "\\")


def lstat_or_none(p):
    try:
        return os.lstat(ext(p))
    except OSError:
        return None


def is_reparse(p):
    st = lstat_or_none(p)
    return bool(st and st.st_file_attributes & FILE_ATTRIBUTE_REPARSE_POINT)


def junction_target(p):
    """p 是目录联接时返回其目标（普通路径），否则 None。"""
    st = lstat_or_none(p)
    if not st or not (st.st_file_attributes & FILE_ATTRIBUTE_REPARSE_POINT):
        return None
    if getattr(st, "st_reparse_tag", 0) != IO_REPARSE_TAG_MOUNT_POINT:
        return None
    try:
        return strip_ext(os.readlink(ext(p)))
    except OSError:
        return None


def make_junction(link, target):
    import _winapi
    _winapi.CreateJunction(os.path.abspath(target), os.path.abspath(link))
    t = junction_target(link)
    if t is None or norm(t) != norm(target):
        raise OSError("目录联接创建后校验失败：%s -> %s" % (link, t))


def is_admin():
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


_K32 = None


def k32():
    global _K32
    if _K32 is None:
        k = ctypes.WinDLL("kernel32", use_last_error=True)
        k.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, wintypes.LPVOID,
                                  wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
        k.CreateFileW.restype = wintypes.HANDLE
        k.DeviceIoControl.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPVOID, wintypes.DWORD,
                                      wintypes.LPVOID, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD),
                                      wintypes.LPVOID]
        k.DeviceIoControl.restype = wintypes.BOOL
        k.CloseHandle.argtypes = [wintypes.HANDLE]
        k.SetFileAttributesW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD]
        k.SetFileAttributesW.restype = wintypes.BOOL
        k.GetDriveTypeW.argtypes = [wintypes.LPCWSTR]
        k.GetVolumeInformationW.argtypes = [wintypes.LPCWSTR, wintypes.LPWSTR, wintypes.DWORD,
                                            ctypes.POINTER(wintypes.DWORD), ctypes.POINTER(wintypes.DWORD),
                                            ctypes.POINTER(wintypes.DWORD), wintypes.LPWSTR, wintypes.DWORD]
        k.GetVolumeInformationW.restype = wintypes.BOOL
        _K32 = k
    return _K32


INVALID_HANDLE = wintypes.HANDLE(-1).value
FSCTL_GET_REPARSE_POINT = 0x000900A8
FSCTL_SET_REPARSE_POINT = 0x000900A4
OPEN_FLAGS = 0x00200000 | 0x02000000  # OPEN_REPARSE_POINT | BACKUP_SEMANTICS


def _open(path, access, share):
    h = k32().CreateFileW(ext(path), access, share, None, 3, OPEN_FLAGS, None)
    if h in (None, INVALID_HANDLE):
        raise ctypes.WinError(ctypes.get_last_error())
    return h


def get_reparse_data(path):
    h = _open(path, 0x80, 7)  # FILE_READ_ATTRIBUTES
    try:
        buf = ctypes.create_string_buffer(16 * 1024)
        n = wintypes.DWORD()
        if not k32().DeviceIoControl(h, FSCTL_GET_REPARSE_POINT, None, 0, buf, len(buf), ctypes.byref(n), None):
            raise ctypes.WinError(ctypes.get_last_error())
        return buf.raw[:n.value]
    finally:
        k32().CloseHandle(h)


def set_reparse_data(path, data):
    h = _open(path, 0x40000000, 0)  # GENERIC_WRITE
    try:
        buf = ctypes.create_string_buffer(data, len(data))
        n = wintypes.DWORD()
        if not k32().DeviceIoControl(h, FSCTL_SET_REPARSE_POINT, buf, len(data), None, 0, ctypes.byref(n), None):
            raise ctypes.WinError(ctypes.get_last_error())
    finally:
        k32().CloseHandle(h)


def clear_attrs(p):
    k32().SetFileAttributesW(ext(p), FILE_ATTRIBUTE_NORMAL)


def unlink_force(p):
    try:
        os.unlink(p)
    except PermissionError:
        clear_attrs(p)
        os.unlink(p)


def rmdir_force(p):
    try:
        os.rmdir(p)
    except PermissionError:
        clear_attrs(p)
        os.rmdir(p)


def volume_of(path):
    """返回 (盘符根, 文件系统名, 驱动器类型)。"""
    drive = os.path.splitdrive(os.path.abspath(path))[0]
    if not re.match(r"^[A-Za-z]:$", drive):
        return None, "", 0
    root = drive.upper() + "\\"
    fs = ctypes.create_unicode_buffer(64)
    ok = k32().GetVolumeInformationW(root, None, 0, None, None, None, fs, 64)
    return root, (fs.value if ok else ""), k32().GetDriveTypeW(root)


def nearest_existing(p):
    p = os.path.abspath(p)
    while not os.path.exists(p):
        parent = os.path.dirname(p)
        if parent == p:
            return None
        p = parent
    return p


def same_volume(a, b):
    ea, eb = nearest_existing(a), nearest_existing(b)
    if not ea or not eb:
        return False
    return os.stat(ea).st_dev == os.stat(eb).st_dev


def fixed_ntfs_drives():
    out = []
    for c in "CDEFGHIJKLMNOPQRSTUVWXYZ":
        root = c + ":\\"
        if os.path.exists(root):
            r, fs, typ = volume_of(root)
            if typ == 3 and fs.upper() == "NTFS":
                out.append(c + ":")
    return out


# ---------------------------------------------------------------- 用户配置文件

PROFILE_KEY = r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\ProfileList"


def list_profiles():
    out = []
    if winreg is None:
        return out
    try:
        key = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, PROFILE_KEY)
    except OSError:
        return out
    with key:
        i = 0
        while True:
            try:
                sid = winreg.EnumKey(key, i)
            except OSError:
                break
            i += 1
            if sid in ("S-1-5-18", "S-1-5-19", "S-1-5-20"):
                continue
            try:
                with winreg.OpenKey(key, sid) as sk:
                    path = os.path.expandvars(winreg.QueryValueEx(sk, "ProfileImagePath")[0])
            except OSError:
                continue
            loaded = False
            try:
                winreg.CloseKey(winreg.OpenKey(winreg.HKEY_USERS, sid))
                loaded = True
            except OSError:
                pass
            out.append({"sid": sid, "path": path, "loaded": loaded,
                        "name": os.path.basename(path.rstrip("\\"))})
    return out


def protected_dirs():
    env = os.environ
    sysdrive = env.get("SystemDrive", "C:") + "\\"
    users = os.path.dirname(env.get("PUBLIC", os.path.join(sysdrive, "Users", "Public")))
    cands = [sysdrive, env.get("SystemRoot", os.path.join(sysdrive, "Windows")),
             env.get("ProgramFiles"), env.get("ProgramFiles(x86)"), env.get("ProgramW6432"),
             env.get("ProgramData"), users,
             os.path.join(users, "Default"), os.path.join(users, "Default User"),
             os.path.join(users, "All Users"), os.path.join(users, "Public")]
    return [c for c in cands if c]


# ---------------------------------------------------------------- 目录扫描 / 校验

class Entry(object):
    __slots__ = ("kind", "isdir", "size", "mtime", "tag", "target", "attr")

    def __init__(self, kind, isdir, size=0, mtime=0, tag=0, target="", attr=0):
        self.kind, self.isdir, self.size, self.mtime = kind, isdir, size, mtime
        self.tag, self.target, self.attr = tag, target, attr


def is_cloud_tag(tag):
    return (tag & 0xFFFF0FFF) == 0x9000001A


def classify(path, st):
    attr = st.st_file_attributes
    isdir = bool(attr & FILE_ATTRIBUTE_DIRECTORY)
    if attr & FILE_ATTRIBUTE_REPARSE_POINT:
        tag = getattr(st, "st_reparse_tag", 0)
        if tag in (IO_REPARSE_TAG_MOUNT_POINT, IO_REPARSE_TAG_SYMLINK):
            try:
                target = os.path.normcase(strip_ext(os.readlink(path)))
            except OSError:
                target = "?"
            return Entry("link", isdir, tag=tag, target=target, attr=attr)
        if is_cloud_tag(tag):
            return Entry("cloud", isdir, tag=tag, attr=attr)
        if tag & NAME_SURROGATE_BIT or tag in RAW_TAGS:
            return Entry("raw", isdir, tag=tag, attr=attr)
        # 其他（如重复数据删除）按普通数据处理
    if isdir:
        return Entry("dir", True, attr=attr)
    return Entry("file", False, st.st_size, st.st_mtime_ns, attr=attr)


def list_dir(path):
    out = {}
    with os.scandir(path) as it:
        for e in it:
            out[e.name] = classify(e.path, e.stat(follow_symlinks=False))
    return out


class Stats(object):
    def __init__(self):
        self.files = self.dirs = self.bytes = self.links = self.raw = 0
        self.cloud, self.encrypted, self.unreadable, self.mismatch = [], [], [], []

    def summary(self):
        return "%d 个文件，%d 个文件夹，%s，联接/链接 %d 个，特殊重解析点 %d 个" % (
            self.files, self.dirs, fmt_size(self.bytes), self.links, self.raw)


def scan_tree(root, ctx):
    """统计源目录：大小、云占位文件、EFS 加密文件、无法读取的目录。不跟随任何重解析点。"""
    s = Stats()
    stack = [""]
    last = time.time()
    while stack:
        if ctx.cancelled():
            raise Cancelled()
        rel = stack.pop()
        try:
            items = list_dir(ext(os.path.join(root, rel)))
        except OSError as e:
            s.unreadable.append("%s（%s）" % (rel or ".", e.strerror or e))
            continue
        for name, it in items.items():
            r = os.path.join(rel, name)
            if it.kind == "dir":
                s.dirs += 1
                stack.append(r)
            elif it.kind == "file":
                s.files += 1
                s.bytes += it.size
                if it.attr & FILE_ATTRIBUTE_ENCRYPTED:
                    s.encrypted.append(r)
            elif it.kind == "link":
                s.links += 1
            elif it.kind == "raw":
                s.raw += 1
            elif it.kind == "cloud":
                s.cloud.append(r)
        if time.time() - last > 0.5:
            last = time.time()
            ctx.progress(None, "扫描中：%d 个文件，%s" % (s.files, fmt_size(s.bytes)))
    return s


def remove_any(p):
    """删除 p（文件、链接或目录树），绝不跟随重解析点。"""
    st = lstat_or_none(p)
    if st is None:
        return
    attr = st.st_file_attributes
    if attr & FILE_ATTRIBUTE_REPARSE_POINT:
        (rmdir_force if attr & FILE_ATTRIBUTE_DIRECTORY else unlink_force)(ext(p))
    elif attr & FILE_ATTRIBUTE_DIRECTORY:
        errs = safe_rmtree(p)
        if errs:
            raise OSError("删除失败：%s" % errs[0])
    else:
        unlink_force(ext(p))


def raw_copy(src, dst, isdir):
    data = get_reparse_data(src)
    remove_any(dst)
    if isdir:
        os.mkdir(ext(dst))
    else:
        open(ext(dst), "xb").close()
    try:
        set_reparse_data(dst, data)
    except OSError:
        remove_any(dst)
        raise


def compare_and_fix(a, b, ctx, fix=True):
    """逐目录比较 a（源）与 b（副本）；fix=True 时把 robocopy 复制不了的特殊重解析点按原始数据补齐。"""
    s = Stats()
    stack = [""]
    last = time.time()

    def bad(rel, why):
        s.mismatch.append("%s：%s" % (rel, why))

    while stack:
        rel = stack.pop()
        try:
            la = list_dir(ext(os.path.join(a, rel)))
        except OSError as e:
            s.unreadable.append("%s（%s）" % (rel or ".", e.strerror or e))
            continue
        try:
            lb = list_dir(ext(os.path.join(b, rel)))
        except OSError as e:
            bad(rel or ".", "副本目录无法读取（%s）" % (e.strerror or e))
            continue
        for name, ia in la.items():
            r = os.path.join(rel, name)
            ib = lb.get(name)
            if ia.kind == "raw":
                s.raw += 1
                if ib is not None and ib.kind == "raw" and ib.tag == ia.tag:
                    continue
                if not fix:
                    bad(r, "特殊重解析点未复制")
                    continue
                try:
                    raw_copy(os.path.join(a, r), os.path.join(b, r), ia.isdir)
                except OSError as e:
                    bad(r, "特殊重解析点复制失败（%s）" % e)
                continue
            if ib is None:
                bad(r, "副本中缺失")
                continue
            if ia.kind == "dir":
                s.dirs += 1
                if ib.kind != "dir":
                    bad(r, "副本中类型不同")
                else:
                    stack.append(r)
            elif ia.kind == "file":
                s.files += 1
                s.bytes += ia.size
                if ib.kind != "file" or ib.size != ia.size:
                    bad(r, "大小不同或类型不同")
                elif ib.mtime != ia.mtime:
                    bad(r, "修改时间不同")
            elif ia.kind == "link":
                s.links += 1
                if ib.kind != "link" or ib.tag != ia.tag or ib.target != ia.target:
                    bad(r, "联接/链接目标不同")
            else:
                bad(r, "云占位文件无法迁移")
        for name in lb:
            if name not in la:
                bad(os.path.join(rel, name), "副本中多出")
        if time.time() - last > 0.5:
            last = time.time()
            ctx.progress(None, "校验中：已核对 %d 个文件，%s" % (s.files, fmt_size(s.bytes)))
    return s


def safe_rmtree(root):
    """删除目录树。遇到联接/符号链接只删链接本身，绝不进入（旧备份里的联接可能指向迁移后的真实数据）。"""
    root = ext(root)
    st = os.lstat(root)
    if st.st_file_attributes & FILE_ATTRIBUTE_REPARSE_POINT:
        raise OSError("拒绝删除：%s 本身是联接/链接" % strip_ext(root))
    errors = []
    stack = [(root, False)]
    while stack:
        p, visited = stack.pop()
        if visited:
            try:
                rmdir_force(p)
            except OSError as e:
                errors.append("%s（%s）" % (strip_ext(p), e.strerror or e))
            continue
        stack.append((p, True))
        try:
            with os.scandir(p) as it:
                entries = list(it)
        except OSError as e:
            errors.append("%s（%s）" % (strip_ext(p), e.strerror or e))
            continue
        for e in entries:
            try:
                attr = e.stat(follow_symlinks=False).st_file_attributes
                if attr & FILE_ATTRIBUTE_REPARSE_POINT:
                    (rmdir_force if attr & FILE_ATTRIBUTE_DIRECTORY else unlink_force)(e.path)
                elif attr & FILE_ATTRIBUTE_DIRECTORY:
                    stack.append((e.path, False))
                else:
                    unlink_force(e.path)
            except OSError as ex:
                errors.append("%s（%s）" % (strip_ext(e.path), ex.strerror or ex))
    return errors


# ---------------------------------------------------------------- robocopy

RE_FILE_LINE = re.compile(r"\t\s*(\d+)\t([^\t]+)$")
RE_ERROR_LINE = re.compile(r"(ERROR|错误)\s+\d+\s+\(0x[0-9A-Fa-f]+\)")


def run_robocopy(src, dst, mirror, ctx, total_bytes=0, cancellable=True):
    log_path = os.path.join(home_dir(), "logs", "%s_robocopy.log" % now_ts())
    args = ["robocopy", src, dst, "/MIR" if mirror else "/E", "/SJ", "/SL", "/R:1", "/W:1",
            "/NP", "/BYTES", "/FP", "/NDL", "/NJH", "/MT:8", "/DCOPY:DAT", "/UNILOG:" + log_path]
    args += ["/B", "/COPY:DATSO"] if is_admin() else ["/COPY:DAT"]
    ctx.log("执行：" + subprocess.list2cmdline(args))
    proc = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW)
    copied, errors = 0, []
    pending, text = b"", ""
    fh = None

    def drain():
        nonlocal pending, text, copied, fh
        if fh is None:
            try:
                fh = open(log_path, "rb")
            except OSError:
                return
        data = pending + fh.read()
        if data.startswith(b"\xff\xfe"):
            data = data[2:]
        cut = len(data) - len(data) % 2
        pending = data[cut:]
        text += data[:cut].decode("utf-16-le", errors="replace")
        lines = text.split("\n")
        text = lines.pop()
        for ln in lines:
            ln = ln.rstrip("\r")
            m = RE_FILE_LINE.search(ln)
            if m and not m.group(2).endswith("\\"):
                copied += int(m.group(1))
            elif RE_ERROR_LINE.search(ln):
                errors.append(ln.strip())

    try:
        while proc.poll() is None:
            if cancellable and ctx.cancelled():
                proc.kill()
                proc.wait()
                raise Cancelled()
            time.sleep(0.3)
            drain()
            if total_bytes:
                ctx.progress(min(copied / float(total_bytes), 1.0),
                             "复制中：%s / %s" % (fmt_size(copied), fmt_size(total_bytes)))
            else:
                ctx.progress(None, "同步中：%s" % fmt_size(copied))
        drain()
    finally:
        if fh:
            fh.close()
    rc = proc.returncode
    ctx.log("robocopy 结束，退出码 %d，日志：%s" % (rc, log_path))
    if errors:
        ctx.log("robocopy 报告 %d 处错误（应用执行别名等会在校验阶段补齐，最终以逐文件校验为准），前几条：" % len(errors))
        for e in errors[:8]:
            ctx.log("  " + e)
    if rc >= 16:
        raise JobError("robocopy 严重错误（退出码 %d），详见日志 %s" % (rc, log_path))
    return rc


# ---------------------------------------------------------------- 迁移记录

def records_path():
    return os.path.join(home_dir(), "migrations.json")


def load_records():
    try:
        with open(records_path(), "r", encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, list) else []
    except (OSError, ValueError):
        return []


def save_record(rec):
    recs = load_records()
    rec["updated"] = now_text()
    for i, r in enumerate(recs):
        if r.get("id") == rec["id"]:
            recs[i] = rec
            break
    else:
        recs.append(rec)
    tmp = records_path() + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(recs, f, ensure_ascii=False, indent=2)
    os.replace(tmp, records_path())


def oplog(msg):
    try:
        with open(os.path.join(home_dir(), "operations.log"), "a", encoding="utf-8") as f:
            f.write("%s  %s\n" % (now_text(), msg))
    except OSError:
        pass


# ---------------------------------------------------------------- 作业

class Cancelled(Exception):
    pass


class JobError(Exception):
    pass


class Ctx(object):
    """工作线程与界面的桥梁；自测时 post=None，直接打印、自动确认。"""

    def __init__(self, post=None):
        self.post = post
        self.cancel_event = threading.Event()
        self.can_cancel = True

    def log(self, msg):
        oplog(msg)
        if self.post:
            self.post(("log", msg))

    def progress(self, frac, text):
        if self.post:
            self.post(("progress", frac, text))

    def cancelled(self):
        return self.can_cancel and self.cancel_event.is_set()

    def ask(self, title, text):
        if not self.post:
            return True
        ev, holder = threading.Event(), []
        self.post(("ask", title, text, ev, holder))
        ev.wait()
        return bool(holder and holder[0])

    def set_cancellable(self, flag):
        self.can_cancel = flag
        if self.post:
            self.post(("cancellable", flag))


def profile_problems(src, errors, warnings):
    me = norm(os.environ.get("USERPROFILE", ""))
    for p in list_profiles():
        if is_within(p["path"], src):  # src 就是或包含某个用户目录
            if norm(p["path"]) == me:
                errors.append("「%s」是当前登录用户自己的目录，无法在登录状态下迁移。请用另一个管理员账户登录后再运行本工具。" % p["path"])
            elif p["loaded"]:
                errors.append("用户「%s」仍处于登录状态（或其配置文件被加载）。请先注销该用户；若已注销仍提示，重启电脑后直接登录操作账户再试。" % p["name"])
        elif is_within(src, p["path"]) and p["loaded"]:
            warnings.append("该目录位于已登录用户「%s」的目录内，请先关闭所有可能使用它的程序。" % p["name"])


def precheck_migrate(src, dst, ctx, probe=False):
    """返回 (errors, warnings, stats, resume_record)。"""
    errors, warnings = [], []
    src, dst = os.path.abspath(src.strip().strip('"')), os.path.abspath(dst.strip().strip('"'))
    if not re.match(r"^[A-Za-z]:\\", src) or not re.match(r"^[A-Za-z]:\\", dst):
        errors.append("源目录和目标目录都必须是本机盘符路径（如 C:\\Users\\xxx、D:\\Users\\xxx）。")
        return errors, warnings, None, None
    st = lstat_or_none(src)
    if st is None or not (st.st_file_attributes & FILE_ATTRIBUTE_DIRECTORY):
        errors.append("源目录不存在：%s" % src)
        return errors, warnings, None, None
    if st.st_file_attributes & FILE_ATTRIBUTE_REPARSE_POINT:
        t = junction_target(src)
        errors.append("源目录本身已经是联接/链接%s，无需再迁移。" % ("（指向 %s）" % t if t else ""))
        return errors, warnings, None, None
    if norm(src) == norm(os.path.splitdrive(src)[0] + "\\"):
        errors.append("不能迁移整个磁盘根目录。")
    for p in protected_dirs():
        if norm(src) == norm(p) or is_within(p, src):
            errors.append("「%s」是系统目录（或包含系统目录），不允许迁移。" % src)
            break
    for p in (sys.executable, os.path.abspath(__file__), home_dir()):
        if is_within(p, src):
            errors.append("源目录包含本工具或 Python 自身（%s），请把工具放到别处运行。" % p)
            break
    if is_within(dst, src) or is_within(src, dst):
        errors.append("目标目录不能与源目录相同或互相包含。")
    profile_problems(src, errors, warnings)

    root, fs, typ = volume_of(dst)
    if not root or not os.path.exists(root):
        errors.append("目标盘 %s 不存在。" % (root or dst))
    else:
        if fs.upper() != "NTFS":
            errors.append("目标盘 %s 的文件系统是 %s，必须是 NTFS（需要支持权限和目录联接）。" % (root, fs or "未知"))
        if typ != 3:
            errors.append("目标盘 %s 不是本机固定磁盘（移动硬盘/U 盘/网络盘拔掉后用户将无法登录）。" % root)
        if not OPTS["allow_same_volume"] and same_volume(src, dst):
            errors.append("目标目录与源目录在同一个磁盘上，迁移没有意义。")

    resume = None
    for r in load_records():
        if r.get("state") == "copying" and norm(r["src"]) == norm(src) and norm(r["dst"]) == norm(dst):
            resume = r
    if os.path.lexists(dst):
        if is_reparse(dst) or not os.path.isdir(dst):
            errors.append("目标路径已存在且不是普通文件夹：%s" % dst)
        elif os.listdir(dst) and not resume:
            errors.append("目标文件夹已存在且不为空：%s。为防止覆盖已有数据，请换一个目标或先手动处理。" % dst)
    if errors:
        return errors, warnings, None, resume

    ctx.log("扫描源目录：%s" % src)
    s = scan_tree(src, ctx)
    ctx.log("源目录：" + s.summary())
    if s.unreadable:
        errors.append("有 %d 个文件夹无法读取（权限不足），无法保证完整迁移，例如：\n  %s" % (
            len(s.unreadable), "\n  ".join(s.unreadable[:5])))
    if s.cloud:
        errors.append("发现 %d 个 OneDrive 等云盘的「按需」占位文件，从其他账户无法读取它们。请先在该用户下把 OneDrive 文件夹移到其他盘（OneDrive 设置→同步和备份→更改位置）或设为「始终保留在此设备上」，例如：\n  %s" % (
            len(s.cloud), "\n  ".join(s.cloud[:5])))
    if s.encrypted:
        errors.append("发现 %d 个 EFS 加密文件，其他账户无法读取，请先在该用户下取消加密，例如：\n  %s" % (
            len(s.encrypted), "\n  ".join(s.encrypted[:5])))
    if root and os.path.exists(root) and not resume:
        free = shutil.disk_usage(nearest_existing(dst)).free
        need = s.bytes + SPACE_MARGIN
        if free < need:
            errors.append("目标盘剩余 %s，不足以容纳 %s（另需预留 1 GB）。" % (fmt_size(free), fmt_size(s.bytes)))
    if probe and not errors:
        tmp = src + PROBE_TAG
        try:
            os.rename(src, tmp)
        except OSError as e:
            errors.append("源目录正被程序占用，无法改名（%s）。请关闭相关程序或注销该用户；仍不行就重启电脑后先别登录该用户再试。" % (e.strerror or e))
        else:
            try:
                os.rename(tmp, src)
            except OSError as e:
                raise JobError("严重：探测改名后无法改回！请立即手动把 %s 改名回 %s（%s）" % (tmp, src, e))
    warnings.append("目标盘必须开机就能使用：不能是移动硬盘；若启用了 BitLocker，必须开启自动解锁，否则该用户无法登录。")
    return errors, warnings, s, resume


def job_migrate(src, dst, ctx):
    src, dst = os.path.abspath(src.strip().strip('"')), os.path.abspath(dst.strip().strip('"'))
    errors, warnings, s, resume = precheck_migrate(src, dst, ctx, probe=True)
    if errors:
        raise JobError("预检未通过：\n- " + "\n- ".join(errors))
    for w in warnings:
        ctx.log("提示：" + w)
    if not ctx.ask("确认迁移", "将把\n  %s\n迁移到\n  %s\n\n%s\n\n%s\n\n迁移期间不要登录该用户、不要关机。确定开始？" % (
            src, dst, s.summary(), "\n".join("· " + w for w in warnings))):
        raise Cancelled()
    rec = resume or {"id": uuid.uuid4().hex[:12], "src": src, "dst": dst, "backup": "",
                     "created": now_text(), "note": ""}
    rec["state"], rec["size"] = "copying", s.bytes
    save_record(rec)
    ctx.log("【1/4】复制到目标（原目录不动，可随时停止，下次接着复制）……")
    parent = os.path.dirname(dst)
    if parent:
        os.makedirs(parent, exist_ok=True)
    run_robocopy(src, dst, mirror=False, ctx=ctx, total_bytes=s.bytes)

    ctx.set_cancellable(False)
    backup = "%s%s%s" % (src, BAK_TAG, now_ts())
    ctx.log("【2/4】把原目录改名为备份：%s" % backup)
    try:
        os.rename(src, backup)
    except OSError as e:
        rec["note"] = "改名失败：%s" % (e.strerror or e)
        save_record(rec)
        raise JobError("原目录被占用，无法改名（%s）。已复制的数据保留在目标中，关闭占用程序后再点「开始迁移」会继续。" % (e.strerror or e))
    rec["state"], rec["backup"] = "switching", backup
    save_record(rec)
    try:
        ctx.log("【3/4】从备份增量同步并逐文件校验……")
        run_robocopy(backup, dst, mirror=True, ctx=ctx, cancellable=False)
        v = compare_and_fix(backup, dst, ctx)
        ctx.log("校验：" + v.summary())
        problems = v.mismatch + ["无法读取：" + u for u in v.unreadable]
        if problems:
            raise JobError("校验发现 %d 处不一致，例如：\n  %s" % (len(problems), "\n  ".join(problems[:10])))
        ctx.log("【4/4】创建目录联接：%s -> %s" % (src, dst))
        make_junction(src, dst)
    except Exception as e:
        ctx.log("出错，开始回滚：%s" % e)
        rollback_switch(rec, ctx)
        raise JobError("迁移失败，已回滚为原状（原目录完好，目标中的副本保留，可再次迁移续传）。\n原因：%s" % e)
    rec["state"], rec["note"] = "migrated", ""
    save_record(rec)
    ctx.log("迁移完成！请登录该用户检查一切正常后，再回来选中记录点「删除旧备份」释放 C 盘空间。")
    return "迁移完成。\n\n现在 %s 是指向 %s 的目录联接。\n\n请登录该用户确认正常后，回到本工具选中这条记录点「删除旧备份」，才会真正释放 %s 空间。" % (
        src, dst, fmt_size(s.bytes))


def rollback_switch(rec, ctx):
    src, backup = rec["src"], rec["backup"]
    if junction_target(src) is not None:
        os.rmdir(ext(src))
    if not os.path.lexists(src) and os.path.isdir(backup):
        os.rename(backup, src)
        rec["state"], rec["backup"] = "copying", ""
        rec["note"] = "上次迁移已回滚"
        save_record(rec)
        ctx.log("已回滚：%s 恢复为原目录" % src)
    else:
        raise JobError("回滚失败，请手动检查 %s 与 %s" % (src, backup))


def check_record_user(rec, errors):
    me = norm(os.environ.get("USERPROFILE", ""))
    for p in list_profiles():
        if is_within(p["path"], rec["src"]) or norm(p["path"]) == norm(rec["src"]):
            if norm(p["path"]) == me:
                errors.append("这是当前登录用户自己的目录，请用另一个管理员账户操作。")
            elif p["loaded"]:
                errors.append("用户「%s」仍处于登录状态，请先注销。" % p["name"])


def job_restore(rec, ctx):
    src, dst = rec["src"], rec["dst"]
    errors = []
    t = junction_target(src)
    if rec.get("state") not in ("migrated", "migrated_clean"):
        errors.append("只有「已迁移」的记录可以还原。")
    elif t is None or norm(t) != norm(dst):
        errors.append("%s 当前不是指向 %s 的目录联接，状态已变化，请手动检查。" % (src, dst))
    if not os.path.isdir(dst):
        errors.append("数据目录不存在：%s" % dst)
    check_record_user(rec, errors)
    if errors:
        raise JobError("无法还原：\n- " + "\n- ".join(errors))
    old_backup = rec.get("backup") if rec.get("state") == "migrated" else ""
    if old_backup and os.path.isdir(old_backup) and not is_reparse(old_backup):
        tmp = old_backup
        ctx.log("使用 C 盘上的旧备份做增量还原：%s" % tmp)
        size_note = "（旧备份还在，只需增量同步）"
    else:
        tmp = src + RESTORE_TAG
        if os.path.lexists(tmp):
            raise JobError("临时目录已存在，请先手动处理：%s" % tmp)
        s = scan_tree(dst, ctx)
        free = shutil.disk_usage(nearest_existing(src)).free
        if free < s.bytes + SPACE_MARGIN:
            raise JobError("%s 剩余 %s，不足以放回 %s。" % (os.path.splitdrive(src)[0], fmt_size(free), fmt_size(s.bytes)))
        size_note = "（需要复制 %s 回原盘）" % fmt_size(s.bytes)
    if not ctx.ask("确认还原", "将把 %s 的数据搬回 %s %s。\n期间不要登录该用户。确定？" % (dst, src, size_note)):
        raise Cancelled()
    ctx.log("【1/3】复制数据回原盘……")
    run_robocopy(dst, tmp, mirror=True, ctx=ctx)
    ctx.set_cancellable(False)
    rec["state"], rec["restore_tmp"] = "restoring", tmp
    save_record(rec)
    ctx.log("【2/3】移除目录联接并做最后同步、校验……")
    os.rmdir(ext(src))
    try:
        run_robocopy(dst, tmp, mirror=True, ctx=ctx, cancellable=False)
        v = compare_and_fix(dst, tmp, ctx)
        ctx.log("校验：" + v.summary())
        problems = v.mismatch + ["无法读取：" + u for u in v.unreadable]
        if problems:
            raise JobError("校验发现 %d 处不一致，例如：\n  %s" % (len(problems), "\n  ".join(problems[:10])))
        os.rename(tmp, src)
    except Exception as e:
        ctx.log("出错，恢复目录联接：%s" % e)
        if not os.path.lexists(src):
            make_junction(src, dst)
        rec["state"] = "migrated"
        rec["backup"] = tmp if tmp == old_backup else rec.get("backup", "")
        rec["note"] = "还原失败已恢复联接" + ("；临时目录 %s 可删除" % tmp if tmp != old_backup else "")
        save_record(rec)
        raise JobError("还原失败，已恢复为迁移后的状态。\n原因：%s" % e)
    ctx.log("【3/3】把 %s 改名为旧副本……" % dst)
    old = "%s%s%s" % (dst, OLD_TAG, now_ts())
    try:
        os.rename(dst, old)
    except OSError as e:
        ctx.log("改名失败（%s），旧副本仍在 %s" % (e.strerror or e, dst))
        old = dst
    rec["state"], rec["backup"], rec["note"] = "restored", old, ""
    rec.pop("restore_tmp", None)
    save_record(rec)
    return "已还原，%s 重新成为普通目录。\n确认正常后，可选中记录点「删除旧备份」删除 %s。" % (src, old)


def job_cleanup(rec, ctx):
    state, src, dst = rec.get("state"), rec["src"], rec["dst"]
    if state == "migrated":
        target, why = rec.get("backup", ""), "迁移前的旧备份"
        t = junction_target(src)
        if t is None or norm(t) != norm(dst) or not os.path.isdir(dst):
            raise JobError("%s 当前不是指向 %s 的有效联接，为安全起见不删除备份。" % (src, dst))
        new_state = "migrated_clean"
    elif state == "restored":
        target, why = rec.get("backup", ""), "还原后留下的旧副本"
        if is_reparse(src) or not os.path.isdir(src):
            raise JobError("%s 当前不是普通目录，为安全起见不删除旧副本。" % src)
        new_state = "restored_clean"
    elif state == "copying":
        target, why = dst, "未完成的复制副本"
        if is_reparse(src) or not os.path.isdir(src):
            raise JobError("%s 当前不是普通目录，为安全起见不删除副本。" % src)
        new_state = "abandoned"
    else:
        raise JobError("该记录当前状态（%s）没有可删除的内容。" % STATE_TEXT.get(state, state))
    if not target or not os.path.lexists(target):
        rec["state"] = new_state
        save_record(rec)
        return "要删除的目录已不存在，记录已更新。"
    if is_reparse(target) or norm(target) in (norm(src), norm(dst) if state != "copying" else ""):
        raise JobError("目标异常，拒绝删除：%s" % target)
    if not ctx.ask("确认删除", "将永久删除%s：\n  %s\n\n删除后不可恢复（不进回收站）。确定？" % (why, target)):
        raise Cancelled()
    ctx.set_cancellable(False)
    ctx.log("删除 %s ……" % target)
    ctx.progress(None, "删除中……")
    errs = safe_rmtree(target)
    if errs:
        rec["note"] = "删除时 %d 项失败" % len(errs)
        save_record(rec)
        raise JobError("有 %d 项删除失败（其余已删除），例如：\n  %s" % (len(errs), "\n  ".join(errs[:8])))
    rec["state"], rec["note"] = new_state, ""
    save_record(rec)
    return "已删除：%s" % target


def job_recover(rec, ctx):
    """处理上次中断（程序崩溃/断电）的记录。"""
    src, dst = rec["src"], rec["dst"]
    state = rec.get("state")
    if state == "switching":
        t = junction_target(src)
        if t is not None and norm(t) == norm(dst):
            rec["state"] = "migrated"
            save_record(rec)
            return "联接已经建好，记录更新为「已迁移」。请登录该用户确认正常。"
        if not os.path.lexists(src) and os.path.isdir(rec.get("backup", "")):
            if not ctx.ask("恢复原状", "上次迁移在切换阶段中断。\n将把备份\n  %s\n改回原名\n  %s\n确定？" % (rec["backup"], src)):
                raise Cancelled()
            rollback_switch(rec, ctx)
            return "已恢复为迁移前的状态，可以重新迁移（会续传）。"
    elif state == "restoring":
        tmp = rec.get("restore_tmp", "")
        if not os.path.lexists(src):
            if not ctx.ask("恢复联接", "上次还原中断。将重新创建联接 %s -> %s 恢复为迁移后的状态。确定？" % (src, dst)):
                raise Cancelled()
            make_junction(src, dst)
            rec["state"] = "migrated"
            rec["backup"] = tmp if tmp and BAK_TAG in tmp else rec.get("backup", "")
            rec["note"] = ("临时目录 %s 可手动删除" % tmp) if tmp and RESTORE_TAG in tmp and os.path.exists(tmp) else ""
            save_record(rec)
            return "已恢复为迁移后的状态。"
        if os.path.isdir(src) and not is_reparse(src):
            rec["state"], rec["backup"] = "restored", dst
            save_record(rec)
            return "原位置已是普通目录，记录更新为「已还原」，%s 为旧副本。" % dst
    raise JobError("当前状态无法自动处理，请手动检查：\n源：%s\n目标：%s\n备份：%s" % (src, dst, rec.get("backup")))


# ---------------------------------------------------------------- 界面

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


class App(object):
    def __init__(self, root):
        import tkinter as tk
        from tkinter import ttk
        self.tk, self.ttk, self.root = tk, ttk, root
        self.q = queue.Queue()
        self.ctx = None
        self.profiles = []
        root.title(APP_TITLE)
        self.scale = max(1.0, root.winfo_fpixels("1i") / 96.0)
        self._setup_style()
        pad = {"padx": self.px(8), "pady": self.px(3)}
        short = root.winfo_screenheight() < self.px(700)
        outer = {"padx": self.gap, "pady": self.px(2 if short else 5)}

        top = ttk.Frame(root)
        top.pack(fill="x", **outer)
        if is_admin():
            ttk.Label(top, text="✔ 已以管理员身份运行", foreground="#2e7d32").pack(side="left")
        else:
            ttk.Label(top, text="✘ 未以管理员身份运行，无法迁移", foreground="#c62828").pack(side="left")
            ttk.Button(top, text="以管理员身份重新运行", command=self.relaunch_admin).pack(side="left", padx=self.px(8))

        form = ttk.LabelFrame(root, text="迁移设置")
        form.pack(fill="x", **outer)
        form.columnconfigure(1, weight=1)
        ttk.Label(form, text="选择用户：").grid(row=0, column=0, sticky="e", **pad)
        self.cb_profile = ttk.Combobox(form, state="readonly")
        self.cb_profile.grid(row=0, column=1, columnspan=2, sticky="we", **pad)
        self.cb_profile.bind("<<ComboboxSelected>>", self.on_profile)
        ttk.Label(form, text="源目录：").grid(row=1, column=0, sticky="e", **pad)
        self.var_src = tk.StringVar()
        ttk.Label(form, textvariable=self.var_src, anchor="w").grid(row=1, column=1, sticky="we", **pad)
        ttk.Button(form, text="浏览…", command=self.browse_src).grid(row=1, column=2, **pad)
        ttk.Label(form, text="迁移到：").grid(row=2, column=0, sticky="e", **pad)
        self.var_dst = tk.StringVar()
        ttk.Label(form, textvariable=self.var_dst, anchor="w").grid(row=2, column=1, sticky="we", **pad)
        ttk.Button(form, text="浏览…", command=self.browse_dst).grid(row=2, column=2, **pad)
        btns = ttk.Frame(form)
        btns.grid(row=3, column=0, columnspan=3, sticky="ew", **pad)
        self.btn_check = ttk.Button(btns, text="检查", command=self.on_check)
        self.btn_check.pack(side="left")
        self.btn_go = ttk.Button(btns, text="开始迁移", style="Primary.TButton", command=self.on_migrate)
        self.btn_go.pack(side="left", padx=(self.px(8), 0))
        self.btn_stop = ttk.Button(btns, text="停止", command=self.on_stop, state="disabled")
        self.btn_stop.pack(side="left", padx=(self.px(8), 0))

        if short:
            pf = ttk.Frame(btns)
            pf.pack(side="left", fill="x", expand=True, padx=self.gap)
        else:
            pf = ttk.Frame(root)
            pf.pack(fill="x", **outer)
        self.pbar = ttk.Progressbar(pf, mode="determinate", maximum=1000)
        self.pbar.pack(fill="x")
        self.var_status = tk.StringVar(value="就绪")
        ttk.Label(pf, textvariable=self.var_status).pack(anchor="w")

        panes = ttk.PanedWindow(root, orient="vertical")
        panes.pack(fill="both", expand=True, **outer)
        rf = ttk.Frame(panes)
        ttk.Label(rf, text="迁移记录", style="Section.TLabel").pack(anchor="w")
        panes.add(rf, weight=3)
        cols = ("time", "src", "dst", "state", "backup")
        rc = card_frame(rf)
        self.tree = ttk.Treeview(rc, columns=cols, show="headings", height=2, selectmode="browse")
        for c, t, w in zip(cols, ("时间", "原目录", "新位置", "状态", "旧备份 / 待删除"), (130, 190, 190, 170, 260)):
            self.tree.heading(c, text=t, anchor="w")
            self.tree.column(c, width=self.px(w), anchor="w")
        rb = ttk.Frame(rf)
        rb.pack(side="bottom", fill="x", pady=(self.px(6), 0))
        self.btn_cleanup = ttk.Button(rb, text="删除旧备份 / 未完成副本", style="Danger.TButton", command=self.on_cleanup)
        self.btn_cleanup.pack(side="left")
        self.btn_restore = ttk.Button(rb, text="还原到原位置", command=self.on_restore)
        self.btn_restore.pack(side="left", padx=(self.px(8), 0))
        self.btn_recover = ttk.Button(rb, text="处理中断", command=self.on_recover)
        self.btn_recover.pack(side="left", padx=(self.px(8), 0))
        ttk.Button(rb, text="打开日志目录", command=lambda: os.startfile(home_dir())).pack(side="right")

        rc.pack(fill="both", expand=True)
        scroll = ttk.Scrollbar(rc, command=self.tree.yview)
        self.tree.configure(yscrollcommand=auto_scroll(scroll, self.tree, side="right", fill="y"))
        self.tree.pack(fill="both", expand=True)
        lf = ttk.Frame(panes)
        ttk.Label(lf, text="操作日志", style="Section.TLabel").pack(anchor="w")
        lc = card_frame(lf)
        lc.pack(fill="both", expand=True)
        panes.add(lf, weight=2)
        self.txt = tk.Text(lc, height=3, wrap="word", spacing3=self.px(3))
        sb = ttk.Scrollbar(lc, command=self.txt.yview)
        self.txt.configure(yscrollcommand=auto_scroll(sb, self.txt, side="right", fill="y"))
        self.txt.pack(fill="both", expand=True)

        self.action_buttons = [self.btn_check, self.btn_go, self.btn_cleanup, self.btn_restore, self.btn_recover]
        self.load_profiles()
        self.refresh_records()
        self.set_busy(False)
        root.after(100, self.poll)
        root.after(300, self.warn_interrupted)

    def px(self, v):
        return int(v * self.scale)

    def _setup_style(self):
        from tkinter import font as tkfont
        # 保持单文件可移植，样式由本文件内的 apply_theme 提供。
        root = self.root
        px = self.px
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        limit_w, limit_h = sw - px(32), sh - px(100)
        root.minsize(min(px(880), limit_w), min(px(730), limit_h))
        width = min(px(1260), limit_w)
        height = min(px(900), limit_h)
        root.geometry(f"{width}x{height}+{(sw-width)//2}+{max(0, (sh-height-px(50))//2)}")
        compact = limit_h < px(760)
        self.gap = px(10 if compact else 16)
        for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
            tkfont.nametofont(name).configure(family="Microsoft YaHei UI", size=10)
        tkfont.nametofont("TkFixedFont").configure(family="Consolas", size=10)
        apply_theme(root, self.scale, compact)

    # -- 辅助
    def log(self, msg):
        self.txt.insert("end", "[%s] %s\n" % (datetime.datetime.now().strftime("%H:%M:%S"), msg))
        self.txt.see("end")

    def relaunch_admin(self):
        exe = sys.executable
        if exe.lower().endswith("python.exe") and os.path.exists(exe[:-10] + "pythonw.exe"):
            exe = exe[:-10] + "pythonw.exe"
        r = ctypes.windll.shell32.ShellExecuteW(None, "runas", exe, '"%s"' % os.path.abspath(__file__), None, 1)
        if r > 32:
            self.root.destroy()

    def load_profiles(self):
        self.profiles = list_profiles()
        me = norm(os.environ.get("USERPROFILE", ""))
        vals = []
        for p in self.profiles:
            flag = "（当前登录，不能迁移）" if norm(p["path"]) == me else ("（已登录）" if p["loaded"] else "")
            if is_reparse(p["path"]):
                t = junction_target(p["path"])
                flag += "（已迁移到 %s）" % t if t else "（已是链接）"
            vals.append("%s  —  %s %s" % (p["name"], p["path"], flag))
        self.cb_profile["values"] = vals

    def default_dst(self, src):
        drive = os.path.splitdrive(src)[0].upper()
        cands = [d for d in fixed_ntfs_drives() if d != drive]
        if not cands:
            return ""
        pick = "D:" if "D:" in cands else cands[0]
        return pick + os.path.splitdrive(os.path.abspath(src))[1]

    def on_profile(self, _evt=None):
        i = self.cb_profile.current()
        if 0 <= i < len(self.profiles):
            src = self.profiles[i]["path"]
            self.var_src.set(src)
            self.var_dst.set(self.default_dst(src))

    def browse_src(self):
        from tkinter import filedialog
        d = filedialog.askdirectory(title="选择要迁移的目录")
        if d:
            d = os.path.normpath(d)
            self.var_src.set(d)
            self.var_dst.set(self.default_dst(d))

    def browse_dst(self):
        from tkinter import filedialog
        d = filedialog.askdirectory(title="选择目标的上级文件夹（会在其中建立同名文件夹）")
        if d:
            name = os.path.basename(self.var_src.get().rstrip("\\/")) or "migrated"
            self.var_dst.set(os.path.join(os.path.normpath(d), name))

    def refresh_records(self):
        self.tree.delete(*self.tree.get_children())
        for r in reversed(load_records()):
            pending = r.get("backup", "") if r.get("state") in ("migrated", "restored", "switching") else (
                r["dst"] if r.get("state") == "copying" else "")
            state = STATE_TEXT.get(r.get("state"), r.get("state"))
            if r.get("note"):
                state += "；" + r["note"]
            self.tree.insert("", "end", iid=r["id"], values=(r.get("updated", r.get("created", "")), r["src"],
                                                             r["dst"], state, pending))

    def selected_record(self):
        sel = self.tree.selection()
        if not sel:
            from tkinter import messagebox
            messagebox.showinfo(APP_TITLE, "请先在「迁移记录」里选中一条。")
            return None
        for r in load_records():
            if r["id"] == sel[0]:
                return r
        return None

    def warn_interrupted(self):
        bad = [r for r in load_records() if r.get("state") in ("switching", "restoring")]
        if bad:
            from tkinter import messagebox
            messagebox.showwarning(APP_TITLE, "检测到 %d 条上次中断的操作（如 %s）。\n请在「迁移记录」里选中它，点「处理中断」恢复。" % (
                len(bad), bad[0]["src"]))

    def set_busy(self, busy):
        admin = is_admin()
        for b in self.action_buttons:
            need_admin = b is not self.btn_check
            b.configure(state="disabled" if busy or (need_admin and not admin) else "normal")
        self.btn_stop.configure(state="normal" if busy else "disabled")

    # -- 作业调度
    def start(self, title, fn, *args):
        if self.ctx is not None:
            return
        self.ctx = Ctx(self.q.put)
        self.set_busy(True)
        self.pbar.configure(value=0)
        self.log("==== %s ====" % title)
        ctx = self.ctx

        def worker():
            try:
                msg = fn(*(args + (ctx,)))
                self.q.put(("done", True, msg))
            except Cancelled:
                self.q.put(("done", None, "已取消。"))
            except JobError as e:
                self.q.put(("done", False, str(e)))
            except Exception as e:  # 防止单个异常让界面卡在忙碌状态
                import traceback
                oplog(traceback.format_exc())
                self.q.put(("done", False, "意外错误：%r" % e))

        threading.Thread(target=worker, daemon=True).start()

    def on_check(self):
        def job(src, dst, ctx):
            errors, warnings, s, resume = precheck_migrate(src, dst, ctx)
            lines = []
            if s:
                lines.append("源目录：" + s.summary())
            if resume:
                lines.append("目标中已有上次未完成的复制，开始迁移时会续传。")
            lines += ["✘ " + e for e in errors] + ["· " + w for w in warnings]
            for ln in lines:
                ctx.log(ln)
            if errors:
                raise JobError("检查未通过：\n\n" + "\n\n".join(lines))
            return "检查通过，可以开始迁移。\n\n" + "\n\n".join(lines)
        self.start("检查", job, self.var_src.get(), self.var_dst.get())

    def on_migrate(self):
        if not self.var_src.get().strip() or not self.var_dst.get().strip():
            return
        self.start("迁移", job_migrate, self.var_src.get(), self.var_dst.get())

    def on_restore(self):
        r = self.selected_record()
        if r:
            self.start("还原", job_restore, r)

    def on_cleanup(self):
        r = self.selected_record()
        if r:
            self.start("删除旧备份", job_cleanup, r)

    def on_recover(self):
        r = self.selected_record()
        if r:
            self.start("处理中断", job_recover, r)

    def on_stop(self):
        if self.ctx:
            if self.ctx.can_cancel:
                self.ctx.cancel_event.set()
                self.log("正在停止……")
            else:
                self.log("当前处于切换阶段，为保证数据安全不能中途停止，请等待完成。")

    def poll(self):
        from tkinter import messagebox
        try:
            while True:
                m = self.q.get_nowait()
                kind = m[0]
                if kind == "log":
                    self.log(m[1])
                elif kind == "progress":
                    frac, text = m[1], m[2]
                    if frac is None:
                        self.pbar.configure(mode="indeterminate")
                        self.pbar.step(10)
                    else:
                        self.pbar.configure(mode="determinate", value=int(frac * 1000))
                    self.var_status.set(text)
                elif kind == "ask":
                    _, title, text, ev, holder = m
                    holder.append(messagebox.askyesno(title, text, icon="warning"))
                    ev.set()
                elif kind == "cancellable":
                    self.btn_stop.configure(state="normal" if m[1] else "disabled")
                elif kind == "done":
                    ok, msg = m[1], m[2]
                    self.ctx = None
                    self.set_busy(False)
                    self.pbar.configure(mode="determinate", value=1000 if ok else 0)
                    self.var_status.set({True: "完成", False: "失败", None: "已取消"}[ok])
                    self.log(msg)
                    self.refresh_records()
                    self.load_profiles()
                    if ok:
                        messagebox.showinfo(APP_TITLE, msg)
                    elif ok is False:
                        messagebox.showerror(APP_TITLE, msg)
        except queue.Empty:
            pass
        self.root.after(100, self.poll)


# ---------------------------------------------------------------- 自测

def selftest():
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    tmp = tempfile.mkdtemp(prefix="dirmigrate_test_")
    os.environ["DIRMIGRATE_HOME"] = os.path.join(tmp, "home")
    OPTS["allow_same_volume"] = True
    ctx = Ctx(None)
    ok = True

    def check(cond, msg):
        nonlocal ok
        print(("  OK   " if cond else "  FAIL ") + msg)
        ok = ok and bool(cond)

    try:
        src = os.path.join(tmp, "Users", "测试用户")
        dst = os.path.join(tmp, "D", "Users", "测试用户")
        os.makedirs(os.path.join(src, "AppData", "Roaming", "app"))
        os.makedirs(os.path.join(src, "空目录"))
        with open(os.path.join(src, "AppData", "Roaming", "app", "cfg.txt"), "w", encoding="utf-8") as f:
            f.write("配置")
        ro = os.path.join(src, "只读.txt")
        with open(ro, "wb") as f:
            f.write(os.urandom(5000))
        os.chmod(ro, stat.S_IREAD)
        hid = os.path.join(src, "hidden.dat")
        with open(hid, "wb") as f:
            f.write(b"x" * 123)
        k32().SetFileAttributesW(hid, 0x2)
        deep = os.path.join(src, *(["很长的目录名称" * 4] * 8))
        os.makedirs(ext(deep))
        with open(ext(os.path.join(deep, "长路径文件.txt")), "w") as f:
            f.write("long")
        # 用户目录里的兼容联接：绝对路径指向自身子目录
        make_junction(os.path.join(src, "Application Data"), os.path.join(src, "AppData", "Roaming"))
        # 应用执行别名（若本机有）
        alias_dir = os.path.expandvars(r"%LOCALAPPDATA%\Microsoft\WindowsApps")
        alias = None
        if os.path.isdir(alias_dir):
            for e in os.scandir(alias_dir):
                st = e.stat(follow_symlinks=False)
                if getattr(st, "st_reparse_tag", 0) == 0x8000001B:
                    os.makedirs(os.path.join(src, "WindowsApps"))
                    alias = os.path.join(src, "WindowsApps", e.name)
                    try:
                        raw_copy(e.path, alias, False)
                    except OSError as ex:
                        print("  SKIP 无法创建应用执行别名测试文件：%s" % ex)
                        alias = None
                    break

        print("[1] 预检")
        errs, warns, s, _ = precheck_migrate(src, dst, ctx, probe=True)
        check(not errs, "预检通过 %s" % (errs or ""))
        check(s and s.files >= 4 and s.links == 1, "扫描统计：%s" % (s.summary() if s else ""))
        os.makedirs(os.path.join(tmp, "busy", "x"))
        with open(os.path.join(tmp, "busy", "x", "f.txt"), "w") as f:
            f.write("1")
        holder = open(os.path.join(tmp, "busy", "x", "f.txt"), "r")
        errs2, _, _, _ = precheck_migrate(os.path.join(tmp, "busy"), os.path.join(tmp, "D", "busy"), ctx, probe=True)
        holder.close()
        check(any("占用" in e for e in errs2), "被占用的目录预检拦截")
        os.makedirs(os.path.join(tmp, "D", "nonempty"))
        open(os.path.join(tmp, "D", "nonempty", "a"), "w").close()
        errs3, _, _, _ = precheck_migrate(src, os.path.join(tmp, "D", "nonempty"), ctx)
        check(any("不为空" in e for e in errs3), "目标非空预检拦截")
        errs4, _, _, _ = precheck_migrate(os.environ.get("SystemRoot", r"C:\Windows"), dst, ctx)
        check(errs4, "系统目录预检拦截")

        print("[2] 迁移")
        job_migrate(src, dst, ctx)
        rec = [r for r in load_records() if norm(r["src"]) == norm(src)][-1]
        check(rec["state"] == "migrated", "记录状态 migrated")
        check(norm(junction_target(src) or "") == norm(dst), "原位置变为指向目标的联接")
        with open(os.path.join(src, "Application Data", "app", "cfg.txt"), encoding="utf-8") as f:
            check(f.read() == "配置", "经原路径+内部联接读取文件正常")
        check(os.path.exists(ext(os.path.join(deep.replace(src, dst), "长路径文件.txt"))), "长路径文件已复制")
        check(os.path.isdir(rec["backup"]), "旧备份存在")
        if alias:
            st = os.lstat(os.path.join(dst, "WindowsApps", os.path.basename(alias)))
            check(getattr(st, "st_reparse_tag", 0) == 0x8000001B, "应用执行别名按原样迁移")
        check(not compare_and_fix(rec["backup"], dst, ctx, fix=False).mismatch, "备份与目标逐文件一致")

        print("[3] 删除旧备份（不得跟随备份里的联接删到真实数据）")
        job_cleanup(rec, ctx)
        rec = [r for r in load_records() if r["id"] == rec["id"]][0]
        check(rec["state"] == "migrated_clean" and not os.path.exists(rec["backup"]), "旧备份已删除")
        check(os.path.exists(os.path.join(dst, "AppData", "Roaming", "app", "cfg.txt")), "真实数据完好")

        print("[4] 还原")
        with open(os.path.join(src, "迁移后新建.txt"), "w") as f:
            f.write("new")
        job_restore(rec, ctx)
        rec = [r for r in load_records() if r["id"] == rec["id"]][0]
        check(rec["state"] == "restored" and not is_reparse(src), "原位置恢复为普通目录")
        check(os.path.exists(os.path.join(src, "迁移后新建.txt")), "迁移后新建的文件已带回")
        check(os.path.isdir(rec["backup"]) and OLD_TAG in rec["backup"], "目标改名为旧副本")
        job_cleanup(rec, ctx)
        check(not os.path.exists(rec["backup"]), "旧副本已删除")

        print("[5] 切换失败回滚")
        src2 = os.path.join(tmp, "Users", "u2")
        dst2 = os.path.join(tmp, "D", "Users", "u2")
        os.makedirs(os.path.join(src2, "a"))
        with open(os.path.join(src2, "a", "f.txt"), "w") as f:
            f.write("data")
        real = make_junction
        globals()["make_junction"] = lambda link, target: (_ for _ in ()).throw(OSError("模拟失败"))
        try:
            job_migrate(src2, dst2, ctx)
            check(False, "应当失败")
        except JobError:
            pass
        finally:
            globals()["make_junction"] = real
        rec2 = [r for r in load_records() if norm(r["src"]) == norm(src2)][-1]
        check(os.path.isdir(src2) and not is_reparse(src2) and rec2["state"] == "copying", "回滚为原目录，记录可续传")
        job_migrate(src2, dst2, ctx)
        check(norm(junction_target(src2) or "") == norm(dst2), "续传后迁移成功")
    finally:
        safe_rmtree(tmp)
    print("自测%s" % ("全部通过" if ok else "存在失败"))
    return 0 if ok else 1


def main():
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    import tkinter as tk
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
