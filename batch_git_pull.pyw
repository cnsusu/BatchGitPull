#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
BatchGitPull —— 批量对「总项目文件夹」下的多个 git 仓库执行 git pull。
总项目文件夹可以在本机，也可以在 Linux 服务器上（通过 SSH 免密登录操作）。

用法：
  双击运行（GUI）          batch_git_pull.pyw
  GUI 并指定目录           pythonw batch_git_pull.pyw <目录 | ssh://账号@IP:端口/目录>
  命令行模式（无界面）     python batch_git_pull.pyw --cli <目录 | ssh://…> [--only a,b,c] [--merge] [--jobs N]
  自测                     python batch_git_pull.pyw --selftest

批量只做 git pull；界面上可对单个仓库「提交并推送 / 推送」（先提交，再拉取合并远端，最后推送）。
界面左侧是目录列表（只是本地记录，移除不删任何文件），右侧可在当前目录下 git clone 新项目。
从不执行 stash / checkout / force push，失败如实报告。
reset / clean 只用于「放弃本地修改」：由用户选中仓库、在清单对话框里确认后才执行。

服务器模式：首次连接用密码登录一次，把本机专用公钥写入服务器 ~/.ssh/authorized_keys，
之后全部用密钥登录（与 ssh_key_manage.pyw 共用同一把密钥 ~/.ssh/id_ed25519_sshkm）。
密码只在内存中使用一次，通过 SSH_ASKPASS 交给 ssh，不落盘、不写日志、不出现在命令行。
服务器上只需要 sh 和 git。
"""

import argparse
import json
import os
import posixpath
import queue
import re
import shlex
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import traceback
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace

ASKPASS_ENV = "BGP_ASKPASS_PW"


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
    from tkinter import filedialog, messagebox, ttk
    from tkinter import font as tkfont
except ImportError:  # 仅 CLI / 自测时允许没有 Tk
    tk = None

# ---------------------------------------------------------------------------
# 常量
# ---------------------------------------------------------------------------

APP_NAME = "BatchGitPull"
APP_TITLE = "批量仓库管理"         # 窗口标题显示名
PULL_TIMEOUT = 120
CLONE_TIMEOUT = 900
FETCH_TIMEOUT = 60
CHECK_TIMEOUT = 15
CHECK_INTERVALS = (0, 5, 10, 30, 60)   # 自动检查间隔（分钟），0 = 关闭
DEFAULT_CHECK_MINUTES = 10
FOCUS_RECHECK_SECONDS = 15             # 窗口重新获得焦点时，距上次检查超过该秒数就刷新本地状态
MAX_DIRS = 100
MAX_JOBS = 8
DEFAULT_JOBS = 4
DETACHED_LABEL = "(游离 HEAD)"
BRANCH_UNKNOWN = "(读取失败)"

ST_IDLE = "未执行"
ST_WAIT = "等待中"
ST_RUN = "进行中"
ST_UPDATED = "已更新"
ST_UPTODATE = "已是最新"
ST_FAIL = "失败"
ST_TIMEOUT = "超时"
ST_CANCEL = "已取消"
ST_PUSHED = "已推送"
ST_CONFLICT = "有冲突"
ST_CLONED = "已克隆"
BAD_STATUSES = (ST_FAIL, ST_TIMEOUT, ST_CONFLICT)

# 「提交推送」列的动作
ACT_COMMIT_PUSH = "提交并推送"
ACT_PUSH = "推送"
ACT_RESOLVE = "编辑冲突"
ACT_DISCARD = "放弃本地修改"

CREATE_NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

# 失败原因分类表：按顺序匹配（不区分大小写的子串），命中第一条即停
ERROR_RULES = [
    (("would be overwritten by merge", "Please commit your changes or stash them",
      "cannot pull with rebase"),
     "本地有未提交的修改与远端改动冲突，请先提交或贮藏"),
    (("untracked working tree files would be overwritten",),
     "本地未跟踪文件会被远端文件覆盖，请先移走或删除"),
    (("Not possible to fast-forward", "Diverging branches", "Need to specify how to reconcile"),
     "本地与远端已分叉（本地有未推送提交），需手动合并或变基"),
    (("Automatic merge failed", "CONFLICT ("),
     "合并产生冲突，仓库处于合并中状态，需手动解决"),
    (("You have not concluded your merge", "unmerged files"),
     "上次合并未完成，需先解决冲突并提交"),
    (("Authentication failed", "could not read Username", "could not read Password",
      "terminal prompts disabled", "HTTP 401", "error: 401"),
     "认证失败：凭证缺失或已失效，请先用 TortoiseGit/命令行手动拉取一次以更新凭证"),
    (("HTTP 403", "error: 403", "Permission denied"),
     "无权限访问该仓库"),
    (("Repository not found", "does not appear to be a git repository"),
     "远端仓库不存在或地址错误"),
    (("Could not resolve host",),
     "网络错误：无法解析域名"),
    (("Failed to connect", "Connection timed out", "Connection refused", "Connection was reset",
      "unable to access", "SSL", "RPC failed", "early EOF"),
     "网络错误：无法连接远端或传输中断"),
    (("couldn't find remote ref", "no such ref was fetched"),
     "远端对应分支不存在（可能已被删除）"),
    (("There is no tracking information",),
     "当前分支未设置上游分支"),
    (("You are not currently on a branch",),
     "处于游离 HEAD，未在任何分支上"),
    (("index.lock", "Another git process seems to be running"),
     "仓库被其他 git 进程占用（或残留 index.lock）"),
    (("dubious ownership",),
     "仓库目录所有者不受信任（需配置 safe.directory）"),
    (("[remote rejected]", "pre-receive hook declined", "protected branch"),
     "远端拒绝了推送（受保护分支或服务端钩子）"),
    (("Updates were rejected", "[rejected]", "non-fast-forward", "fetch first"),
     "推送被拒绝：远端在此期间有了新提交，请重试"),
    (("nothing to commit", "no changes added to commit"),
     "没有可提交的改动"),
    (("Please tell me who you are", "unable to auto-detect email address"),
     "未配置提交者身份（git config user.name / user.email）"),
    (("git: not found", "git: command not found"),
     "服务器上未安装 git（或不在 PATH 中）"),
    (("already exists and is not an empty directory",),
     "目标目录已存在且不为空"),
    (("not found in upstream",),
     "远端不存在该分支"),
    (("Host key verification failed",),
     "SSH 主机指纹未确认：请先在该机器上手动连接一次 git 服务器"),
]

MSG_MERGE_PENDING = "上次合并未完成，需先解决冲突并提交"
MSG_REBASE_PENDING = "上次变基未完成，需先完成或中止变基"
MSG_DETACHED = "处于游离 HEAD，未在任何分支上"
MSG_NO_UPSTREAM = "当前分支未设置上游分支"
MSG_PUSH_REJECTED = "推送被拒绝：远端在此期间有了新提交，请重试"

_CRED_RE = re.compile(r"([A-Za-z][A-Za-z0-9+.\-]*://)[^/@\s'\"]+@")


# ---------------------------------------------------------------------------
# 数据结构
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Repo:
    name: str
    path: str
    branch: str
    # 执行后端：None = 本机；远程仓库为 ShellBackend（SSH 会话池）。不参与比较/哈希
    backend: object = field(default=None, compare=False, repr=False)


@dataclass
class PullResult:
    status: str
    message: str
    detail: str
    seconds: float


@dataclass
class SyncInfo:
    """仓库同步状态（git fetch + git status 的结果）。"""
    ok: bool = False            # git status 成功
    cancelled: bool = False
    error: str = ""             # git status 失败原因
    fetched: bool = False       # 本次是否成功获取了远端
    fetch_error: str = ""       # 获取远端失败原因（此时「待拉取」基于上次获取的结果）
    branch: str = ""
    detached: bool = False
    upstream: str = ""
    upstream_gone: bool = False
    ahead: int = 0              # 本地未推送的提交数
    behind: int = 0             # 远端有而本地没有的提交数
    changed: int = 0            # 已跟踪文件的未提交改动（含已暂存）
    untracked: int = 0
    conflicts: int = 0
    merging: bool = False       # 合并进行中（MERGE_HEAD 存在）
    detail: str = ""
    checked_at: float = 0.0


@dataclass
class Change:
    """工作区的一项改动（提交对话框里的一行）。"""
    path: str
    xy: str                     # porcelain v2 的 XY；未跟踪为 "??"
    label: str
    untracked: bool = False
    conflict: bool = False

    @property
    def staged(self):
        # 已暂存的改动必定进入本次提交（git commit 提交整个暂存区）
        return not self.untracked and not self.conflict and self.xy[:1] != "."

    @property
    def needs_add(self):
        # 只有已暂存、工作区无额外改动的项（如已暂存的删除）不需要再 git add
        return self.untracked or self.conflict or self.xy[1:2] != "."


@dataclass
class ChangeSet:
    ok: bool = True
    error: str = ""
    changes: list = None
    merging: bool = False
    merge_msg: str = ""


@dataclass
class ScanResult:
    repos: list
    ignored: int
    root_is_repo: bool
    root: str = ""              # 扫描目录的绝对路径（服务器上为 pwd 结果）


@dataclass
class GitOutput:
    cmd: list
    rc: int
    out: str
    err: str
    timed_out: bool
    timeout: float
    host: str = ""              # 远程执行时为 user@ip，用于详情显示

    @property
    def text(self):
        return (self.out + ("\n" if self.out and self.err else "") + self.err).strip()

    def render(self):
        if self.host:
            lines = [f"$ [{self.host}] " + redact(shell_join(self.cmd))]
        else:
            lines = ["$ " + redact(subprocess.list2cmdline(self.cmd))]
        if self.text:
            lines.append(self.text)
        if self.timed_out:
            lines.append(f"[超时 {self.timeout:.0f}s，已终止]")
        else:
            lines.append(f"[退出码 {self.rc}]")
        return "\n".join(lines)


class ScanError(Exception):
    pass


# ---------------------------------------------------------------------------
# 进程控制
# ---------------------------------------------------------------------------

def kill_tree(proc):
    """终止进程及其子进程（git 会派生 git-remote-https 等子进程）。"""
    if proc.poll() is not None:
        return
    if os.name == "nt":
        try:
            subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"],
                           stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, creationflags=CREATE_NO_WINDOW, timeout=10)
        except Exception:
            pass
    try:
        proc.kill()
    except Exception:
        pass


class CancelToken:
    """停止信号 + 正在运行的 git 进程登记表。"""

    def __init__(self):
        self._event = threading.Event()
        self._lock = threading.Lock()
        self._procs = set()

    @property
    def cancelled(self):
        return self._event.is_set()

    def register(self, proc):
        with self._lock:
            self._procs.add(proc)
            cancelled = self._event.is_set()
        if cancelled:
            kill_tree(proc)

    def unregister(self, proc):
        with self._lock:
            self._procs.discard(proc)

    def cancel(self):
        self._event.set()
        with self._lock:
            procs = list(self._procs)
        # 杀进程放到后台线程，避免阻塞界面
        for p in procs:
            threading.Thread(target=kill_tree, args=(p,), daemon=True).start()


def git_env():
    env = os.environ.copy()
    env.update({
        "GIT_TERMINAL_PROMPT": "0",   # 凭证缺失时立即失败，不等待输入
        "GCM_INTERACTIVE": "never",   # Git Credential Manager 不弹窗
        "LC_ALL": "C",                # 输出英文，便于错误分类
        "LANG": "C",
        "LANGUAGE": "C",
    })
    return env


def _decode(data):
    return (data or b"").decode("utf-8", errors="replace")


def redact(text):
    """URL 中的凭证段脱敏：https://user:token@host -> https://***@host"""
    return _CRED_RE.sub(r"\1***@", text or "")


def run_git(repo_path, args, timeout, token=None):
    cmd = ["git", "-C", repo_path, "-c", "core.quotepath=false", *args]
    if token is not None and token.cancelled:
        return GitOutput(cmd, -1, "", "", False, timeout)
    try:
        proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=git_env(),
                                creationflags=CREATE_NO_WINDOW)
    except OSError as e:
        return GitOutput(cmd, 127, "", f"无法启动 git：{e}（请确认已安装 Git 并加入 PATH）",
                         False, timeout)
    if token is not None:
        token.register(proc)
    timed_out = False
    try:
        try:
            out, err = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            kill_tree(proc)
            try:
                out, err = proc.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                out, err = b"", b""
    finally:
        if token is not None:
            token.unregister(proc)
    rc = proc.returncode if proc.returncode is not None else -1
    return GitOutput(cmd, rc, redact(_decode(out)), redact(_decode(err)), timed_out, timeout)


def shell_join(args):
    return " ".join(shlex.quote(str(a)) for a in args)


def remote_path_arg(path):
    """服务器路径转成 sh 参数：~ 开头展开为 "$HOME"，其余整体单引号转义。"""
    if path == "~":
        return '"$HOME"'
    if path.startswith("~/"):
        return '"$HOME"/' + shlex.quote(path[2:])
    return shlex.quote(path)


# ---------------------------------------------------------------------------
# 执行后端：本机 / 常驻 sh 会话（SSH 服务器）
# 拉取、检查、提交推送等逻辑只通过后端执行 git 与读写少量文件，本地与远程共用一套流程。
# ---------------------------------------------------------------------------

class BackendError(Exception):
    pass


class LocalBackend:
    remote = False
    host = ""
    server = None

    def run_git(self, path, args, timeout, token=None):
        return run_git(path, args, timeout, token)

    def join(self, *parts):
        return os.path.join(*parts)

    def exists(self, path, token=None):
        return os.path.exists(path)

    def read_text(self, path, token=None):
        try:
            with open(path, encoding="utf-8", errors="replace") as f:
                return f.read()
        except OSError:
            return None

    def make_temp(self, files, token=None):
        """files: {文件名: bytes}；返回 (临时目录, {文件名: 路径})。"""
        tmp = tempfile.mkdtemp(prefix="bgp_commit_")
        paths = {}
        for name, data in files.items():
            p = os.path.join(tmp, name)
            with open(p, "wb") as f:
                f.write(data)
            paths[name] = p
        return tmp, paths

    def remove_temp(self, d):
        _rmtree(d)

    def scan(self, root):
        return _scan_local(root)

    def close(self):
        pass


LOCAL = LocalBackend()


def backend_of(repo):
    return repo.backend or LOCAL


class SessionDead(Exception):
    """会话在命令发出前就已不可用（命令未执行，可安全换一个会话重试）。"""


class ShellSession:
    """一个常驻 sh 进程（经 ssh 登录到服务器，自测时为本机 sh），顺序执行命令。

    每条命令写成 `{ 命令\\n} </dev/null` 发到 sh 的 stdin，随后在 stdout / stderr 各打印一行
    带随机标记的结束符（stdout 的结束符带退出码），两个读线程据此切分每条命令的输出。
    Windows 自带 OpenSSH 不支持连接复用（ControlMaster），每条 git 命令都新建 ssh 连接太慢，
    因此用常驻会话。超时或取消时整个会话作废（杀掉 ssh），下次自动新建。"""

    def __init__(self, argv, env=None):
        self.mark = ("BGP" + os.urandom(8).hex()).encode("ascii")
        self._out_re = re.compile(rb"\n" + self.mark + rb" (\d+)\n")
        self._err_mark = b"\n" + self.mark + b"\n"
        self.dead = False
        self.cond = threading.Condition()
        self.bufs = [bytearray(), bytearray()]
        self.eof = [False, False]
        try:
            self.proc = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, env=env,
                                         creationflags=CREATE_NO_WINDOW)
        except OSError as e:
            raise BackendError(f"无法启动 {os.path.basename(argv[0])}：{e}")
        for i, stream in enumerate((self.proc.stdout, self.proc.stderr)):
            threading.Thread(target=self._reader, args=(i, stream), daemon=True).start()

    def _reader(self, i, stream):
        while True:
            try:
                chunk = stream.read1(65536)
            except (OSError, ValueError):
                chunk = b""
            with self.cond:
                if not chunk:
                    self.eof[i] = True
                    self.cond.notify_all()
                    return
                self.bufs[i] += chunk
                self.cond.notify_all()

    def alive(self):
        return not self.dead and self.proc.poll() is None

    def close(self):
        """正常关闭：关 stdin 让 sh 退出；2 秒内没退出再强杀（后台进行，不阻塞调用方）。"""
        self.dead = True

        def _close():
            try:
                self.proc.stdin.close()
            except Exception:
                pass
            try:
                self.proc.wait(2)
            except Exception:
                kill_tree(self.proc)
        threading.Thread(target=_close, daemon=True).start()

    def run(self, script, timeout, token=None):
        """执行一段 sh 脚本（不得读 stdin、不得 exit），返回 (rc, out, err, timed_out)。
        会话已不可用时抛 SessionDead（命令未发出）；执行中断时 rc = -1。"""
        if not self.alive():
            raise SessionDead()
        m = self.mark.decode("ascii")
        payload = ("{ " + script + "\n} </dev/null\n"
                   f"printf '\\n{m} %d\\n' \"$?\"\nprintf '\\n{m}\\n' >&2\n").encode("utf-8")
        with self.cond:   # 丢弃上一条命令之后的残留（如登录时 .bashrc 的输出）
            self.bufs[0].clear()
            self.bufs[1].clear()
        try:
            self.proc.stdin.write(payload)
            self.proc.stdin.flush()
        except (OSError, ValueError):
            self.dead = True
            raise SessionDead()
        if token is not None:
            token.register(self.proc)
        deadline = time.monotonic() + timeout
        timed_out = False
        try:
            with self.cond:
                while True:
                    mo = self._out_re.search(self.bufs[0])
                    ei = self.bufs[1].find(self._err_mark)
                    if mo and ei >= 0:
                        # 先取出结果：匹配对象引用的是可变缓冲区本身，删除后 group() 会读到错位数据
                        rc = int(mo.group(1))
                        out = bytes(self.bufs[0][:mo.start()])
                        err = bytes(self.bufs[1][:ei])
                        del self.bufs[0][:mo.end()]
                        del self.bufs[1][:ei + len(self._err_mark)]
                        return rc, out, err, False
                    if self.eof[0] or self.eof[1]:
                        # 进程已退出：再等片刻把另一路的剩余输出（如 ssh 的报错）读完
                        end = time.monotonic() + 1.0
                        while not all(self.eof) and time.monotonic() < end:
                            self.cond.wait(0.1)
                        break
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        timed_out = True
                        break
                    self.cond.wait(min(remaining, 1.0))
                out, err = bytes(self.bufs[0]), bytes(self.bufs[1])
        finally:
            if token is not None:
                token.unregister(self.proc)
        # 超时、被取消或连接中断：会话里可能还有命令在跑，整个会话作废
        self.dead = True
        kill_tree(self.proc)
        return -1, out, err, timed_out


class ShellBackend:
    """在常驻 sh 会话里执行命令的后端（SSH 服务器）。会话池最多 max_sessions 个连接
    （sshd 的 MaxStartups 默认只允许少量并发未认证连接），工作线程按需借用、用完归还。"""

    remote = True
    PREAMBLE = ("export LC_ALL=C LANG=C LANGUAGE=C GIT_TERMINAL_PROMPT=0 GCM_INTERACTIVE=never "
                "GIT_PAGER=cat PAGER=cat GIT_EDITOR=true")

    def __init__(self, argv, host, max_sessions=4, env=None, server=None, explain=None):
        self.argv = list(argv)
        self.host = host
        self.env = env
        self.server = server
        self._explain = explain or (lambda err, timed_out: _decode(err).strip() or "会话启动失败")
        self._idle = []
        self._lock = threading.Lock()
        self._sem = threading.BoundedSemaphore(max_sessions)
        self._closed = False

    def _new_session(self):
        s = ShellSession(self.argv, self.env)
        try:
            rc, out, err, to = s.run(self.PREAMBLE, CONNECT_TIMEOUT)
        except SessionDead:
            rc, out, err, to = -1, b"", b"", False
        if rc != 0:
            s.close()
            raise BackendError(self._explain(err, to))
        return s

    def _acquire(self):
        if self._closed:
            raise BackendError("SSH 连接已关闭")
        self._sem.acquire()
        try:
            with self._lock:
                while self._idle:
                    s = self._idle.pop()
                    if s.alive():
                        return s
                    s.close()
            return self._new_session()
        except BaseException:
            self._sem.release()
            raise

    def _release(self, s):
        with self._lock:
            keep = s.alive() and not self._closed
            if keep:
                self._idle.append(s)
        if not keep:
            s.close()
        self._sem.release()

    def sh(self, script, timeout, token=None):
        """返回 (rc, out_bytes, err_bytes, timed_out)；连不上服务器时抛 BackendError。"""
        for attempt in range(2):
            s = self._acquire()
            try:
                rc, out, err, to = s.run(script, timeout, token)
            except SessionDead:
                if attempt:
                    raise BackendError("SSH 连接中断")
                continue   # 闲置会话已断开（命令未发出）：换新会话重试一次
            finally:
                self._release(s)
            if rc == -1 and not to and not (token is not None and token.cancelled):
                err += "\nSSH 连接中断".encode("utf-8")
            return rc, out, err, to
        raise BackendError("SSH 连接中断")

    def run_git(self, path, args, timeout, token=None):
        cmd = ["git", "-C", path, "-c", "core.quotepath=false", *args]
        if token is not None and token.cancelled:
            return GitOutput(cmd, -1, "", "", False, timeout, self.host)
        try:
            rc, out, err, to = self.sh(shell_join(cmd), timeout, token)
        except BackendError as e:
            return GitOutput(cmd, 255, "", str(e), False, timeout, self.host)
        return GitOutput(cmd, rc, redact(_decode(out)), redact(_decode(err)), to, timeout, self.host)

    def join(self, *parts):
        return posixpath.join(*parts)

    def exists(self, path, token=None):
        try:
            rc, _o, _e, _t = self.sh("test -e " + shlex.quote(path), CHECK_TIMEOUT, token)
        except BackendError:
            return False
        return rc == 0

    def read_text(self, path, token=None):
        try:
            rc, out, _e, _t = self.sh("cat -- " + shlex.quote(path), CHECK_TIMEOUT, token)
        except BackendError:
            return None
        return _decode(out) if rc == 0 else None

    def make_temp(self, files, token=None):
        """在服务器上建临时目录并写入文件（逐字节八进制转义后由 printf 写出，内容可含 NUL）。"""
        rc, out, err, _t = self.sh('mktemp -d "${TMPDIR:-/tmp}/bgp_commit.XXXXXX"', CHECK_TIMEOUT, token)
        d = _decode(out).strip()
        if rc != 0 or "bgp_commit." not in posixpath.basename(d):
            raise BackendError("无法在服务器上创建临时目录：" + (_decode(err).strip() or f"退出码 {rc}"))
        paths, lines = {}, []
        for name, data in files.items():
            p = posixpath.join(d, name)
            paths[name] = p
            lines.append(": > " + shlex.quote(p))
            for i in range(0, len(data), 2048):
                chunk = "".join("\\%03o" % b for b in data[i:i + 2048])
                lines.append(f"printf '{chunk}' >> {shlex.quote(p)}")
        rc, out, err, _t = self.sh(" &&\n".join(lines), PULL_TIMEOUT, token)
        if rc != 0:
            self.remove_temp(d)
            raise BackendError("写入服务器临时文件失败：" + (_decode(err).strip() or f"退出码 {rc}"))
        return d, paths

    def remove_temp(self, d):
        if "bgp_commit." in posixpath.basename(d or ""):   # 只删自己建的临时目录
            try:
                self.sh("rm -rf -- " + shlex.quote(d), CHECK_TIMEOUT)
            except BackendError:
                pass

    def scan(self, root):
        script = ("( cd " + remote_path_arg(root) + " 2>/dev/null || exit 3\n"
                  "command -v git >/dev/null 2>&1 || exit 4\n" + _REMOTE_SCAN + "exit 0 )")
        try:
            rc, out, err, to = self.sh(script, PULL_TIMEOUT)
        except BackendError as e:
            raise ScanError(str(e))
        if to:
            raise ScanError("扫描服务器目录超时")
        if rc == 3:
            raise ScanError(f"服务器上目录不存在或无权进入：{root}")
        if rc == 4:
            raise ScanError("服务器上没有安装 git（或 git 不在非交互 shell 的 PATH 中）")
        if rc != 0:
            raise ScanError("扫描服务器目录失败：" + (classify_error(_decode(err)) or f"退出码 {rc}"))
        return _parse_remote_scan(out, self)

    def close(self):
        with self._lock:
            self._closed = True
            idle, self._idle = self._idle, []
        for s in idle:
            s.close()


# 列出子目录并读取每个仓库的分支，一次往返完成。输出用 NUL 分隔：
#   pwd \0 [R \0 rc \0 分支 \0] { G \0 rc \0 分支 \0 目录名 \0 | I \0 目录名 \0 }*
_REMOTE_SCAN = r"""pwd
printf '\000'
if [ -e .git ]; then
  b=$(git symbolic-ref --short -q HEAD 2>/dev/null </dev/null); r=$?
  printf 'R\000%s\000%s\000' "$r" "$b"
fi
for d in * .[!.]* ..?*; do
  [ "$d" = .git ] && continue
  [ -d "$d" ] || continue
  if [ -e "$d/.git" ]; then
    b=$(git -C "$d" symbolic-ref --short -q HEAD 2>/dev/null </dev/null); r=$?
    printf 'G\000%s\000%s\000%s\000' "$r" "$b" "$d"
  else
    printf 'I\000%s\000' "$d"
  fi
done
"""


def _branch_from(rc, name):
    if rc == b"0" and name:
        return _decode(name)
    if rc == b"1":
        return DETACHED_LABEL
    return BRANCH_UNKNOWN


def _parse_remote_scan(data, backend):
    toks = data.split(b"\0")
    root = _decode(toks[0]).strip() if toks else ""
    if not root:
        raise ScanError("扫描服务器目录失败：无输出")
    found, ignored, root_branch = [], 0, None
    i = 1
    while i < len(toks):
        t = toks[i]
        if t == b"R" and i + 2 < len(toks):
            root_branch = _branch_from(toks[i + 1], toks[i + 2])
            i += 3
        elif t == b"G" and i + 3 < len(toks):
            found.append((_decode(toks[i + 3]), _branch_from(toks[i + 1], toks[i + 2])))
            i += 4
        elif t == b"I" and i + 1 < len(toks):
            ignored += 1
            i += 2
        else:
            i += 1
    found.sort(key=lambda x: x[0].lower())
    repos = [Repo(n, posixpath.join(root, n), b, backend) for n, b in found]
    if root_branch is not None:
        base = posixpath.basename(root.rstrip("/")) or root
        repos.insert(0, Repo(f"{base} (根目录)", root, root_branch, backend))
    return ScanResult(repos, ignored, root_branch is not None, root)


# ---------------------------------------------------------------------------
# 服务器位置：ssh://账号@IP:端口/目录（~ 开头表示相对家目录，如 ssh://root@1.2.3.4:22/~/projects）
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Server:
    ip: str
    port: int
    user: str

    @property
    def host(self):
        return f"{self.user}@{self.ip}"


_RE_SSH_LOC = re.compile(r"^ssh://([^@/\s]+)@(\[[^\]/\s]+\]|[^/:\s]+)(?::(\d+))?(/.*)?$", re.I)


def is_remote_location(text):
    return (text or "").strip().lower().startswith("ssh://")


def parse_location(text):
    """ssh://… 返回 (Server, 服务器路径)；格式不对抛 SshError；本地路径返回 None。"""
    text = (text or "").strip()
    if not is_remote_location(text):
        return None
    m = _RE_SSH_LOC.match(text)
    if not m:
        raise SshError("服务器地址格式应为 ssh://账号@IP:端口/目录")
    user, ip, port, path = m.group(1), m.group(2).strip("[]"), m.group(3) or "22", m.group(4) or "/~"
    ip, port, user, _ = validate(ip, port, user, None)
    if path == "/~" or path.startswith("/~/"):
        path = path[1:]
    return Server(ip, port, user), normalize_remote_path(path)


def normalize_remote_path(path):
    path = (path or "").strip() or "~"
    if any(c in path for c in "\0\r\n"):
        raise SshError("服务器目录含非法字符")
    if not (path.startswith("/") or path == "~" or path.startswith("~/")):
        raise SshError("服务器目录必须是绝对路径（/ 开头）或以 ~ 开头")
    while len(path) > 1 and path.endswith("/"):
        path = path[:-1]
    return path


def format_location(server, path):
    ip = f"[{server.ip}]" if ":" in server.ip else server.ip
    return f"ssh://{server.user}@{ip}:{server.port}" + (path if path.startswith("/") else "/" + path)


def location_name(loc):
    """窗口标题用的目录名。"""
    parsed = None
    try:
        parsed = parse_location(loc)
    except SshError:
        pass
    if parsed:
        server, path = parsed
        name = posixpath.basename(path.rstrip("/")) or path
        return f"{name}@{server.ip}"
    return os.path.basename(loc.rstrip("\\/")) or loc


# ---------------------------------------------------------------------------
# SSH 免密登录（合并自 ssh_key_manage.pyw，两者共用同一把密钥、服务器记录与 ~/.ssh/config 管理区）
# 首次连接用密码登录一次，把本机专用公钥写入服务器 ~/.ssh/authorized_keys，之后只用密钥登录。
# ---------------------------------------------------------------------------

KM_APP_NAME = "SshKeyManage"
KEY_NAME = "id_ed25519_sshkm"
LEGACY_KEY_NAME = "id_rsa_sshkm"   # 仅用于勾选「兼容旧服务器」的记录：OpenSSH 6.5 以下不支持 ed25519
# 只对这些服务器放开 ssh-rsa（SHA-1），不放开 ssh-dss；用旧选项名 KeyTypes，新旧 OpenSSH 都认
LEGACY_OPTS = (("HostKeyAlgorithms", "+ssh-rsa"), ("PubkeyAcceptedKeyTypes", "+ssh-rsa"))
MARK_BEGIN = "# >>> SshKeyManage BEGIN (managed by ssh_key_manage.pyw, do not edit) >>>"
MARK_END = "# <<< SshKeyManage END <<<"
SSH_TIMEOUT = 40
CONNECT_TIMEOUT = 30           # 建立常驻会话（含 ssh 握手）的超时
MAX_SSH_SESSIONS = 4           # 每台服务器同时保持的 ssh 连接数上限
KM_ST_OK = "免密正常"
CREATE_NEW_CONSOLE = getattr(subprocess, "CREATE_NEW_CONSOLE", 0)

RE_HOST = re.compile(r"^[A-Za-z0-9.:\-]{1,253}$")
RE_USER = re.compile(r"^[A-Za-z_][A-Za-z0-9_.\-]{0,31}\$?$")
RE_ALIAS = re.compile(r"^[A-Za-z0-9_.\-]{1,64}$")
RE_PUBKEY = re.compile(r"^(ssh-ed25519|ssh-rsa) ([A-Za-z0-9+/=]+)( [A-Za-z0-9_.@:\-]*)?$")


class SshError(Exception):
    def __init__(self, msg, raw=""):
        super().__init__(msg)
        self.raw = raw            # ssh 原始输出（不含密码），用于排查


class HostKeyChanged(SshError):
    def __init__(self, msg, raw="", fingerprint=""):
        super().__init__(msg, raw)
        self.fingerprint = fingerprint


class NeedPassword(SshError):
    """密钥登录被拒，需要用密码登录一次写入公钥。"""


def ssh_dir():
    return os.path.join(os.path.expanduser("~"), ".ssh")


def key_path(legacy=False):
    return os.path.join(ssh_dir(), LEGACY_KEY_NAME if legacy else KEY_NAME)


def legacy_args(legacy):
    return [x for k, v in LEGACY_OPTS for x in ("-o", f"{k}={v}")] if legacy else []


def ssh_config_path():
    return os.path.join(ssh_dir(), "config")


def km_store_path():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    return os.path.join(base, KM_APP_NAME, "hosts.json")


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
    raise SshError(f"找不到 {name}，请在「设置 → 系统 → 可选功能」安装 OpenSSH 客户端")


def console_python():
    """askpass 需要能写 stdout 的解释器，pythonw 换成同目录的 python.exe。"""
    exe = sys.executable
    d, b = os.path.split(exe)
    if b.lower() == "pythonw.exe":
        cand = os.path.join(d, "python.exe")
        if os.path.isfile(cand):
            return cand
    return exe


def run_cmd(args, input_bytes=None, timeout=SSH_TIMEOUT, env=None):
    """返回 (退出码, 合并输出)；超时退出码为 None。"""
    try:
        p = subprocess.run(args, input=input_bytes,
                           stdin=None if input_bytes is not None else subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout, env=env, creationflags=CREATE_NO_WINDOW)
        return p.returncode, _decode(p.stdout).replace("\r\n", "\n")
    except subprocess.TimeoutExpired as e:
        return None, _decode(e.output).replace("\r\n", "\n") + f"\n(超过 {timeout} 秒未完成)"
    except OSError as e:
        return -1, f"无法启动 {args[0]}：{e}"


# ---- 本机文件权限：Windows OpenSSH 要求私钥 / ~/.ssh/config 不能被其他用户访问 ----

FIXED_MARK = "SSHKM_FIXED_ACL "
_sid_cache = []


def current_user_sid():
    if not _sid_cache:
        rc, out = run_cmd(["whoami", "/user", "/fo", "csv", "/nh"], timeout=15)
        m = re.search(r"S-1-5-[0-9\-]+", out or "")
        if not m:
            raise SshError("无法获取当前 Windows 用户 SID", out)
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
        raise SshError(f"构造权限描述失败（错误码 {ctypes.get_last_error()}）")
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
            raise SshError(f"修改文件权限失败（错误码 {rc}）：{path}")
    finally:
        k32.LocalFree(sd)


PERM_PATTERNS = (re.compile(r"Permissions for '([^']+)' are too open"),
                 re.compile(r"Bad permissions\..*? on file (.+?)\.?\s*$", re.M),
                 re.compile(r"Bad owner or permissions on (.+?)\s*$", re.M))


def _norm_local(p):
    return os.path.normcase(os.path.abspath(p.strip().strip("'\"").replace("\\\\", "\\").replace("/", "\\")
                                            if os.name == "nt" else p.strip()))


def perm_complaints(out):
    """ssh 输出中被指出权限过宽、且位于 ~/.ssh 下的文件。"""
    base = _norm_local(ssh_dir()) + os.sep
    found = []
    for pat in PERM_PATTERNS:
        for m in pat.finditer(out or ""):
            p = _norm_local(m.group(1))
            if p.startswith(base) and os.path.isfile(p) and p not in found:
                found.append(p)
    return found


def run_ssh(args, input_bytes=None, env=None):
    """运行 ssh；若因 ~/.ssh 下文件权限过宽被拒，自动收紧权限后重试一次。"""
    rc, out = run_cmd(args, input_bytes=input_bytes, env=env)
    fixed = []
    for p in perm_complaints(out):
        try:
            secure_file(p)
            fixed.append(p)
        except SshError:
            pass
    if fixed:
        rc, out = run_cmd(args, input_bytes=input_bytes, env=env)
        out = "".join(f"{FIXED_MARK}{p}\n" for p in fixed) + out
    return rc, out


def raw_tail(out, n=8):
    lines = [l.rstrip() for l in (out or "").splitlines()]
    lines = [l for l in lines if l.strip() and not l.startswith(("@", FIXED_MARK, "Warning: Permanently added"))
             and not l.startswith("SSHKM_")]
    return "\n".join(lines[-n:])


def key_comment():
    raw = f"{os.environ.get('USERNAME', 'user')}@{socket.gethostname()}-sshkm"
    return re.sub(r"[^A-Za-z0-9_.@\-]", "_", raw)


def ensure_key(legacy=False):
    """确保专用密钥存在，返回公钥行。"""
    priv = key_path(legacy)
    pub = priv + ".pub"
    keygen = find_tool("ssh-keygen")
    if not os.path.exists(priv):
        os.makedirs(ssh_dir(), exist_ok=True)
        rc, out = run_cmd([keygen, "-q", *(("-t", "rsa", "-b", "3072") if legacy else ("-t", "ed25519")), "-N", "", "-C", key_comment(), "-f", priv], timeout=30)
        if rc != 0 or not os.path.exists(priv):
            raise SshError(f"生成密钥失败：{out.strip()}")
    if not os.path.exists(pub):
        rc, out = run_cmd([keygen, "-y", "-P", "", "-f", priv], timeout=30)
        if rc != 0:
            raise SshError(f"无法从私钥导出公钥（私钥可能设置了口令）：{out.strip()}")
        with open(pub, "w", encoding="ascii", newline="\n") as f:
            f.write(out.strip() + "\n")
    try:
        secure_file(priv)   # 私钥必须只有当前用户可读，否则 Windows OpenSSH 拒用
    except (SshError, OSError):
        pass
    with open(pub, encoding="ascii", errors="replace") as f:
        line = f.read().strip()
    if not RE_PUBKEY.match(line):
        raise SshError(f"公钥格式异常：{pub}")
    return line


def pubkey_body(line):
    return line.split()[1]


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


SSH_ERROR_RULES = [
    (("REMOTE HOST IDENTIFICATION HAS CHANGED", "Host key verification failed"),
     "服务器主机指纹与本机记录不一致（服务器重装过，或存在中间人）"),
    (("no matching host key type",), "服务器 SSH 版本过旧，新版 OpenSSH 默认拒绝其主机密钥。请在「SSH 免密登录管理」里为它勾选「兼容旧服务器」并配置免密后重试"),
    (("Connection refused",), "连接被拒绝：端口不对，或服务器 sshd 没有运行"),
    (("timed out", "Operation timed out", "超过"), "连接超时：IP/端口不通，或被安全组/防火墙拦截"),
    (("Could not resolve hostname",), "无法解析主机名"),
    (("No route to host", "Network is unreachable"), "网络不可达"),
    (("kex_exchange_identification", "Connection reset", "Connection closed by"),
     "连接被服务器断开（端口可能不是 ssh，或 IP 被 fail2ban 等封禁）"),
    (("UNPROTECTED PRIVATE KEY FILE", "bad permissions", "Bad owner or permissions"),
     "本机 ~/.ssh 下的文件权限过宽，ssh 拒绝使用"),
]
RE_FINGERPRINT = re.compile(r"SHA256:[A-Za-z0-9+/=]+")


def ssh_classify(out, mode):
    for keys, msg in SSH_ERROR_RULES:
        if any(k.lower() in out.lower() for k in keys):
            return msg
    if "Permission denied" in out:
        if mode == "password":
            if "Permission denied (publickey)" in out:
                return "服务器禁用了密码登录，无法用密码写入公钥（需先在服务器上开启 PasswordAuthentication）"
            return "密码错误，或该账号不允许密码登录（Ubuntu 默认禁止 root 用密码登录）"
        return "密钥登录被拒绝：公钥未写入该账号，或服务器禁止该账号密钥登录"
    tail = [l for l in out.strip().splitlines() if l.strip() and not l.startswith("Warning: Permanently added")]
    return tail[-1].strip() if tail else "未知错误（无输出）"


def ssh_failure(out, mode):
    msg = ssh_classify(out, mode)
    raw = raw_tail(out)
    if "REMOTE HOST IDENTIFICATION HAS CHANGED" in out:
        m = RE_FINGERPRINT.search(out)
        return HostKeyChanged(msg, raw, m.group(0) if m else "")
    return SshError(msg, raw)


def km_legacy(server, path=None):
    """该服务器在共用记录里是否勾选了「兼容旧服务器」（只在 ssh_key_manage.pyw 里设置）。"""
    try:
        with open(path or km_store_path(), encoding="utf-8") as f:
            hosts = json.load(f).get("hosts") or {}
        return hosts.get(f"{server.ip}:{int(server.port)}", {}).get("legacy") is True
    except (OSError, ValueError, AttributeError, TypeError):
        return False


def ssh_common(server):
    return ["-T", "-p", str(server.port),
            "-o", "ConnectTimeout=10",
            "-o", "StrictHostKeyChecking=accept-new",
            "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=3",
            *legacy_args(km_legacy(server))]


def ssh_key_args(server):
    return ["-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes", "-i", key_path(km_legacy(server))]


def ssh_password(server, script, password):
    """用密码登录执行脚本。密码经 SSH_ASKPASS 的环境变量传入，不进命令行、不落盘。"""
    ssh = find_tool("ssh")
    tmp = tempfile.mkdtemp(prefix="bgp_askpass_")
    cmd = os.path.join(tmp, "askpass.cmd")
    try:
        line = f'@"{console_python()}" "{os.path.abspath(__file__)}" --askpass %*\r\n'
        with open(cmd, "w", encoding="mbcs" if os.name == "nt" else "utf-8", newline="") as f:
            f.write(line)
        env = dict(os.environ)
        env.update({"SSH_ASKPASS": cmd, "SSH_ASKPASS_REQUIRE": "force", "DISPLAY": ":0",
                    ASKPASS_ENV: password})
        args = [ssh, *ssh_common(server),
                "-o", "PubkeyAuthentication=no",
                "-o", "PreferredAuthentications=password,keyboard-interactive",
                "-o", "NumberOfPasswordPrompts=1",
                server.host, "sh -s"]
        return run_ssh(args, input_bytes=script.encode("utf-8"), env=env)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def ssh_probe(server):
    """只用专用密钥登录（BatchMode，绝不弹密码）。"""
    return run_ssh([find_tool("ssh"), *ssh_common(server), *ssh_key_args(server),
                    server.host, "echo BGP_OK"])


def known_hosts_name(server):
    return server.ip if int(server.port) == 22 else f"[{server.ip}]:{server.port}"


def clear_host_key(server):
    return run_cmd([find_tool("ssh-keygen"), "-R", known_hosts_name(server)], timeout=15)


def ssh_session_argv(server):
    """常驻会话的 ssh 命令行（只用密钥，不含密码）。"""
    return [find_tool("ssh"), *ssh_common(server), *ssh_key_args(server),
            "-o", "LogLevel=ERROR", server.host, "sh"]


def _explain_ssh(err, timed_out):
    text = _decode(err).replace("\r\n", "\n")
    if timed_out and not text.strip():
        return "SSH 连接失败：连接超时"
    return "SSH 连接失败：" + ssh_classify(text, "key")


def open_ssh_backend(server):
    return ShellBackend(ssh_session_argv(server), server.host, MAX_SSH_SESSIONS,
                        server=server, explain=_explain_ssh)


def open_ssh_terminal(server, path=None):
    """新控制台窗口里打开已登录的 ssh 终端；给了 path 时先进入该目录并显示 git status。"""
    legacy = km_legacy(server)
    args = [find_tool("ssh"), "-t", "-p", str(server.port), "-i", key_path(legacy), *legacy_args(legacy),
            "-o", "IdentitiesOnly=yes", "-o", "StrictHostKeyChecking=accept-new", server.host]
    if path:
        args.append(f"cd {remote_path_arg(path)} && git status; exec \"${{SHELL:-/bin/sh}}\" -l")
    subprocess.Popen(args, creationflags=CREATE_NEW_CONSOLE, close_fds=True)


# ---- ~/.ssh/config 自动管理区与服务器记录（格式与 ssh_key_manage.pyw 一致，两边可互相识别） ----

def render_block(hosts):
    """同一 IP 只有一条记录时，裸 IP 也作为 Host 名；同 IP 多端口时只用别名。"""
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


def validate(ip, port, user, alias):
    ip, user, alias = ip.strip(), user.strip(), (alias or "").strip() or ip.strip()
    if not RE_HOST.match(ip):
        raise SshError("IP/主机名格式不正确")
    try:
        port = int(str(port).strip())
    except ValueError:
        raise SshError("端口必须是数字")
    if not 1 <= port <= 65535:
        raise SshError("端口范围 1-65535")
    if not RE_USER.match(user):
        raise SshError("账号格式不正确")
    if not RE_ALIAS.match(alias):
        raise SshError("别名只能包含字母、数字、点、下划线、横线")
    return ip, port, user, alias


def km_host_key(ip, port):
    return f"{ip}:{int(port)}"


def km_alias_taken(alias, ip, others):
    return any(alias == o.get("alias") or (alias == o.get("ip") and o.get("ip") != ip) for o in others)


def km_default_alias(ip, port, others):
    cands = [] if any(o.get("ip") == ip for o in others) else [ip]
    cands.append(re.sub(r"[^A-Za-z0-9_.\-]", "-", f"{ip}-{port}"))
    for a in cands:
        if not km_alias_taken(a, ip, others):
            return a
    return cands[-1]


_km_lock = threading.Lock()


def km_record_ok(server, path=None):
    """在 SshKeyManage 的服务器记录（%APPDATA%\\SshKeyManage\\hosts.json，不含密码）里记下
    「免密已生效」，并同步 ~/.ssh/config 管理区（之后在终端里可直接 ssh 别名）。"""
    path = path or km_store_path()
    with _km_lock:
        data = {}
        try:
            with open(path, encoding="utf-8") as f:
                data = json.load(f)
        except Exception:
            pass
        if not isinstance(data, dict):
            data = {}
        raw = data.get("hosts") if isinstance(data.get("hosts"), dict) else {}
        hosts = {}   # 按 IP + 端口为键（旧版以 IP 为键，顺带迁移）
        for k, o in raw.items():
            if not isinstance(o, dict):
                continue
            try:
                hosts[km_host_key(o.get("ip") or k, o.get("port", 22))] = dict(o, ip=str(o.get("ip") or k))
            except (TypeError, ValueError):
                continue
        data["hosts"] = hosts
        key = km_host_key(server.ip, server.port)
        h = hosts.get(key, {})
        others = [o for k, o in hosts.items() if k != key]
        alias = h.get("alias")
        if not alias or km_alias_taken(alias, server.ip, others) or not RE_ALIAS.match(str(alias)):
            alias = km_default_alias(server.ip, server.port, others)
        h.update(ip=server.ip, port=server.port, user=server.user, alias=alias, deployed=True,
                 status=KM_ST_OK, message="免密登录已生效（BatchGitPull）", checked_at=int(time.time()))
        hosts[key] = h
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        os.replace(tmp, path)
        deployed = []
        for o in hosts.values():
            if not o.get("deployed"):
                continue
            try:
                v = validate(o["ip"], o.get("port", 22), o.get("user", ""), o.get("alias", ""))
            except SshError:
                continue
            deployed.append({"ip": v[0], "port": v[1], "user": v[2], "alias": v[3],
                             "legacy": o.get("legacy") is True})
        write_ssh_config(deployed)


def ssh_login(server, password=None):
    """确保专用密钥能登录 server，必要时用密码写入公钥；返回是否用了密码。
    失败抛 NeedPassword（需要密码）/ HostKeyChanged（指纹变化）/ SshError。"""
    pub = ensure_key(km_legacy(server))
    rc, out = ssh_probe(server)
    if rc == 0 and "BGP_OK" in out:
        _record_host(server)
        return False
    err = ssh_failure(out, "key")
    if isinstance(err, HostKeyChanged):
        raise err
    if "Permission denied" not in out:
        raise err   # 连不上服务器：输密码也没用
    if not password:
        raise NeedPassword("该服务器尚未配置免密登录，请输入密码完成首次登录", err.raw)
    rc, out = ssh_password(server, add_key_script(pub), password)
    if "SSHKM_ADDED" not in out and "SSHKM_EXISTS" not in out:
        raise ssh_failure(out, "password")
    warn = "SSHKM_WARN_HOME" in out
    rc, out = ssh_probe(server)
    if not (rc == 0 and "BGP_OK" in out):
        e2 = ssh_failure(out, "key")
        msg = f"公钥已写入但密钥登录验证失败：{e2}"
        if warn:
            msg += "（服务器家目录对组/其他用户可写，sshd 的 StrictModes 会拒绝密钥登录，可在服务器执行 chmod 755 ~）"
        raise SshError(msg, e2.raw)
    _record_host(server)
    return True


def _record_host(server):
    try:
        km_record_ok(server)
    except Exception:
        pass   # 记录失败不影响本次使用


# ---------------------------------------------------------------------------
# 扫描
# ---------------------------------------------------------------------------

def is_repo_dir(path):
    # .git 可能是目录，也可能是文件（worktree / submodule）
    return os.path.exists(os.path.join(path, ".git"))


def read_branch(path):
    r = run_git(path, ["symbolic-ref", "--short", "-q", "HEAD"], CHECK_TIMEOUT)
    if r.rc == 0 and r.out.strip():
        return r.out.strip()
    if r.rc == 1:
        return DETACHED_LABEL
    return BRANCH_UNKNOWN


def scan_dir(root, backend=None):
    return (backend or LOCAL).scan(root)


def _scan_local(root):
    root = os.path.abspath(root)
    if not os.path.isdir(root):
        raise ScanError(f"目录不存在：{root}")
    try:
        with os.scandir(root) as it:
            entries = list(it)
    except OSError as e:
        raise ScanError(f"无法读取目录：{root}（{e.strerror or e}）")

    candidates = []
    ignored = 0
    for e in sorted(entries, key=lambda x: x.name.lower()):
        try:
            if not e.is_dir() or e.name == ".git":
                continue
        except OSError:
            continue
        if is_repo_dir(e.path):
            candidates.append((e.name, e.path))
        else:
            ignored += 1

    root_is_repo = is_repo_dir(root)
    if root_is_repo:
        base = os.path.basename(root.rstrip("\\/")) or root
        candidates.insert(0, (f"{base} (根目录)", root))

    if candidates:
        with ThreadPoolExecutor(max_workers=8) as ex:
            branches = list(ex.map(lambda c: read_branch(c[1]), candidates))
    else:
        branches = []
    repos = [Repo(n, p, b) for (n, p), b in zip(candidates, branches)]
    return ScanResult(repos, ignored, root_is_repo, root)


def scan_repos(root):
    return scan_dir(root).repos


# ---------------------------------------------------------------------------
# 拉取
# ---------------------------------------------------------------------------

def classify_error(output):
    text = output or ""
    for ln in text.splitlines():   # 远程模式：SSH 连接本身失败/中断优先于 git 的报错
        if ln.strip().startswith(("SSH 连接失败", "SSH 连接中断", "SSH 连接已关闭")):
            return ln.strip()
    low = text.lower()
    for keywords, message in ERROR_RULES:
        for kw in keywords:
            if kw.lower() in low:
                return message
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.lower().startswith(("fatal:", "error:")):
            return ln
    return lines[-1] if lines else ""


def pull_repo(repo, ff_only=True, token=None):
    token = token or CancelToken()
    be = backend_of(repo)
    t0 = time.monotonic()
    logs = []

    def git(args, timeout=CHECK_TIMEOUT):
        r = be.run_git(repo.path, args, timeout, token)
        logs.append(r.render())
        return r

    def done(status, message):
        return PullResult(status, message, "\n\n".join(logs), time.monotonic() - t0)

    def stopped(r):
        if token.cancelled:
            return done(ST_CANCEL, "已取消")
        if r.timed_out:
            return done(ST_TIMEOUT, f"命令执行超过 {r.timeout:.0f} 秒，已终止")
        return None

    def failed(r):
        return done(ST_FAIL, classify_error(r.text) or f"git 退出码 {r.rc}")

    if token.cancelled:
        return done(ST_CANCEL, "已取消")

    # 1. 预检（只读）
    r = git(["rev-parse", "--absolute-git-dir"])
    if (x := stopped(r)):
        return x
    if r.rc != 0:
        return failed(r)
    git_dir = r.out.strip()
    if be.exists(be.join(git_dir, "MERGE_HEAD"), token):
        return done(ST_FAIL, MSG_MERGE_PENDING)
    if any(be.exists(be.join(git_dir, d), token) for d in ("rebase-merge", "rebase-apply")):
        return done(ST_FAIL, MSG_REBASE_PENDING)

    r = git(["symbolic-ref", "--short", "-q", "HEAD"])
    if (x := stopped(r)):
        return x
    if r.rc == 1:
        return done(ST_FAIL, MSG_DETACHED)
    if r.rc != 0:
        return failed(r)

    r = git(["rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{u}"])
    if (x := stopped(r)):
        return x
    if r.rc != 0:
        return done(ST_FAIL, MSG_NO_UPSTREAM)

    r = git(["rev-parse", "-q", "--verify", "HEAD"])
    if (x := stopped(r)):
        return x
    old = r.out.strip() if r.rc == 0 else ""

    # 2. 拉取
    r = git(["pull", "--ff-only"] if ff_only else ["pull", "--no-rebase"], PULL_TIMEOUT)
    if (x := stopped(r)):
        return x
    if r.rc != 0:
        return failed(r)

    # 3. 判定
    r = git(["rev-parse", "-q", "--verify", "HEAD"])
    new = r.out.strip() if r.rc == 0 else ""
    if new == old:
        return done(ST_UPTODATE, "")
    r = git(["rev-list", "--count", f"{old}..{new}" if old else new])
    try:
        n = int(r.out.strip())
    except ValueError:
        n = 0
    return done(ST_UPDATED, f"+{n} 个提交" if n else "已更新")


def pull_many(items, ff_only, jobs, token, on_start=None, on_result=None, work=None):
    """items: [(key, Repo)]；回调在工作线程中调用。work(repo, token) 可替换默认的拉取动作。"""
    jobs = max(1, min(MAX_JOBS, int(jobs)))

    def one(key, repo):
        if token.cancelled:
            res = PullResult(ST_CANCEL, "已取消", "", 0.0)
        else:
            if on_start:
                on_start(key)
            try:
                res = work(repo, token) if work else pull_repo(repo, ff_only, token)
            except Exception:
                res = PullResult(ST_FAIL, "内部错误（详见详情）", traceback.format_exc(), 0.0)
        if on_result:
            on_result(key, res)

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for key, repo in items:
            ex.submit(one, key, repo)


# ---------------------------------------------------------------------------
# 状态检查（只读工作区：git fetch 只更新远端跟踪分支，不动本地分支与工作区）
# ---------------------------------------------------------------------------

def parse_status_v2(text, info):
    """解析 `git status --porcelain=v2 --branch` 输出，填入 info。"""
    has_ab = False
    for ln in (text or "").splitlines():
        if ln.startswith("# branch.head "):
            head = ln[len("# branch.head "):].strip()
            info.detached = head == "(detached)"
            info.branch = DETACHED_LABEL if info.detached else head
        elif ln.startswith("# branch.upstream "):
            info.upstream = ln[len("# branch.upstream "):].strip()
        elif ln.startswith("# branch.ab "):
            has_ab = True
            for part in ln[len("# branch.ab "):].split():
                try:
                    if part.startswith("+"):
                        info.ahead = int(part[1:])
                    elif part.startswith("-"):
                        info.behind = int(part[1:])
                except ValueError:
                    pass
        elif ln.startswith(("1 ", "2 ")):
            info.changed += 1
        elif ln.startswith("u "):
            info.conflicts += 1
        elif ln.startswith("? "):
            info.untracked += 1
    # 配置了上游但远端跟踪分支不存在时，git 不输出 branch.ab
    info.upstream_gone = bool(info.upstream) and not has_ab
    return info


def _git_dir(be, repo_path, git):
    if not be.remote:
        d = os.path.join(repo_path, ".git")
        if os.path.isdir(d):
            return d
    r = git(["rev-parse", "--absolute-git-dir"])   # .git 为文件（worktree / submodule）
    return r.out.strip() if r.rc == 0 else ""


def check_repo(repo, fetch=True, token=None):
    token = token or CancelToken()
    be = backend_of(repo)
    info = SyncInfo()
    logs = []

    def git(args, timeout=CHECK_TIMEOUT):
        r = be.run_git(repo.path, args, timeout, token)
        logs.append(r.render())
        return r

    def status():
        # --no-optional-locks：不刷新 index，避免与用户同时进行的 git 操作争抢 index.lock
        return git(["--no-optional-locks", "status", "--porcelain=v2", "--branch"])

    def finish():
        info.detail = "\n\n".join(logs)
        info.checked_at = time.time()
        info.cancelled = token.cancelled
        return info

    r = status()
    if token.cancelled:
        return finish()
    if r.rc != 0 or r.timed_out:
        info.error = (f"命令执行超过 {r.timeout:.0f} 秒" if r.timed_out
                      else classify_error(r.text) or f"git 退出码 {r.rc}")
        return finish()
    parse_status_v2(r.out, info)
    gd = _git_dir(be, repo.path, git)
    info.merging = bool(gd) and be.exists(be.join(gd, "MERGE_HEAD"), token)

    # 只有设置了上游才有比较对象；不带参数的 fetch 取当前分支上游所在的 remote（与 pull 一致）
    if fetch and info.upstream:
        r = git(["-c", "gc.auto=0", "-c", "maintenance.auto=false", "fetch", "--quiet"],
                FETCH_TIMEOUT)
        if token.cancelled:
            return finish()
        if r.timed_out:
            info.fetch_error = f"获取远端超过 {r.timeout:.0f} 秒"
        elif r.rc != 0:
            info.fetch_error = classify_error(r.text) or f"git fetch 退出码 {r.rc}"
        else:
            info.fetched = True
            r = status()
            if token.cancelled:
                return finish()
            if r.rc == 0 and not r.timed_out:
                ok_info = SyncInfo()
                parse_status_v2(r.out, ok_info)
                for k in ("branch", "detached", "upstream", "upstream_gone", "ahead", "behind",
                          "changed", "untracked", "conflicts"):
                    setattr(info, k, getattr(ok_info, k))
    info.ok = True
    return finish()


def sync_parts(info):
    """把同步状态转成简短的中文片段列表；空列表表示已同步、无需处理。"""
    if info.error:
        return [f"检查失败：{info.error}"]
    parts = []
    if info.fetch_error:
        parts.append("远端获取失败")
    if info.detached:
        parts.append("游离 HEAD")
    elif not info.upstream:
        parts.append("无上游分支")
    elif info.upstream_gone:
        parts.append("上游分支已删除")
    if info.behind:
        parts.append(f"待拉取 {info.behind}")
    if info.ahead:
        parts.append(f"未推送 {info.ahead}")
    if info.conflicts:
        parts.append(f"冲突 {info.conflicts}")
    elif info.merging:
        parts.append("合并未提交")
    if info.changed:
        parts.append(f"未提交 {info.changed}")
    if info.untracked:
        parts.append(f"未跟踪 {info.untracked}")
    return parts


def sync_text(info):
    if info is None:
        return ""
    return " · ".join(sync_parts(info)) or "已同步"


def sync_action(info):
    """「提交推送」列应显示的动作；空串表示无需操作或无法操作。"""
    if info is None or not info.ok or info.error:
        return ""
    if info.conflicts:
        return ACT_RESOLVE
    if info.detached or not info.upstream or info.upstream_gone:
        return ""   # 没有可推送的上游
    if info.merging or info.changed or info.untracked:
        return ACT_COMMIT_PUSH
    if info.ahead:
        return ACT_PUSH
    return ""


def check_many(items, fetch, jobs, token, on_result=None):
    """items: [(key, Repo)]；回调在工作线程中调用。"""
    jobs = max(1, min(MAX_JOBS, int(jobs)))

    def one(key, repo):
        if token.cancelled:
            res = SyncInfo(cancelled=True)
        else:
            try:
                res = check_repo(repo, fetch, token)
            except Exception:
                res = SyncInfo(error="内部错误（详见详情）", detail=traceback.format_exc(),
                               checked_at=time.time())
        if on_result:
            on_result(key, res)

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        for key, repo in items:
            ex.submit(one, key, repo)


# ---------------------------------------------------------------------------
# 提交并推送（单个仓库，由用户在界面上逐个触发）
# 流程：git add 选中文件 → git commit → git pull --no-rebase（合并远端）→ git push。
# 合并冲突时停下，由用户解决后再次「提交并推送」（完成合并提交）。从不 force push。
# ---------------------------------------------------------------------------

_CHANGE_CODES = {"M": "修改", "A": "新增", "D": "删除", "R": "重命名", "C": "复制", "T": "类型变更"}


def _change_label(xy):
    x, y = xy[0], xy[1]
    label = _CHANGE_CODES.get(y if y != "." else x, xy)
    if x != "." and y != ".":
        label += "（部分暂存）"
    elif x != ".":
        label += "（已暂存）"
    return label


def parse_changes_z(text):
    """解析 `git status --porcelain=v2 -z` 输出为 Change 列表（路径不经转义，可含空格/中文）。"""
    changes = []
    toks = (text or "").split("\0")
    i = 0
    while i < len(toks):
        t = toks[i]
        i += 1
        if len(t) < 2 or t.startswith("#"):
            continue
        kind = t[0]
        if kind == "?":
            changes.append(Change(t[2:], "??", "未跟踪", untracked=True))
        elif kind == "1":
            parts = t.split(" ", 8)
            if len(parts) == 9:
                changes.append(Change(parts[8], parts[1], _change_label(parts[1])))
        elif kind == "2":
            parts = t.split(" ", 9)
            i += 1   # 下一个 token 是原路径
            if len(parts) == 10:
                changes.append(Change(parts[9], parts[1], _change_label(parts[1])))
        elif kind == "u":
            parts = t.split(" ", 10)
            if len(parts) == 11:
                changes.append(Change(parts[10], parts[1], "冲突", conflict=True))
    return changes


def _clean_merge_msg(text):
    lines = [ln for ln in (text or "").splitlines() if not ln.startswith("#")]
    return "\n".join(lines).strip()


def list_changes(repo, token=None):
    """读取工作区改动与合并状态，供提交对话框使用（只读）。"""
    cs = ChangeSet(changes=[])
    be = backend_of(repo)

    def git(args, timeout=CHECK_TIMEOUT):
        return be.run_git(repo.path, args, timeout, token)

    r = git(["--no-optional-locks", "status", "--porcelain=v2", "-z"])
    if r.rc != 0 or r.timed_out:
        cs.ok = False
        cs.error = (f"命令执行超过 {r.timeout:.0f} 秒" if r.timed_out
                    else classify_error(r.text) or f"git 退出码 {r.rc}")
        return cs
    cs.changes = parse_changes_z(r.out)
    gd = _git_dir(be, repo.path, git)
    if gd and be.exists(be.join(gd, "MERGE_HEAD"), token):
        cs.merging = True
        cs.merge_msg = _clean_merge_msg(be.read_text(be.join(gd, "MERGE_MSG"), token) or "")
    return cs


def commit_push_repo(repo, message=None, paths=(), token=None):
    """message 为 None 时只推送（不提交）；paths 为要 git add 的路径（完成合并时可为空）。"""
    token = token or CancelToken()
    be = backend_of(repo)
    t0 = time.monotonic()
    logs = []
    committed = False

    def git(args, timeout=CHECK_TIMEOUT):
        r = be.run_git(repo.path, args, timeout, token)
        logs.append(r.render())
        return r

    def done(status, msg):
        return PullResult(status, msg, "\n\n".join(logs), time.monotonic() - t0)

    def prefix():
        return "已提交到本地；" if committed else ""

    def stopped(r):
        if token.cancelled:
            return done(ST_CANCEL, prefix() + "已取消")
        if r.timed_out:
            return done(ST_TIMEOUT, f"{prefix()}命令执行超过 {r.timeout:.0f} 秒，已终止")
        return None

    def head():
        r = git(["rev-parse", "-q", "--verify", "HEAD"])
        return r.out.strip() if r.rc == 0 else ""

    if token.cancelled:
        return done(ST_CANCEL, "已取消")

    # 1. 预检：必须在分支上且有上游（push 不带参数，按上游配置推送，与 pull 一致）
    r = git(["symbolic-ref", "--short", "-q", "HEAD"])
    if (x := stopped(r)):
        return x
    if r.rc == 1:
        return done(ST_FAIL, MSG_DETACHED)
    if r.rc != 0:
        return done(ST_FAIL, classify_error(r.text) or f"git 退出码 {r.rc}")
    r = git(["rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{u}"])
    if (x := stopped(r)):
        return x
    if r.rc != 0:
        return done(ST_FAIL, MSG_NO_UPSTREAM)

    # 2. 提交
    if message is not None:
        # 路径与提交说明都用文件传递：不受命令行长度限制、无需转义（远程时写到服务器临时目录）
        try:
            tmp, files = be.make_temp({
                "pathspec": b"\0".join(p.encode("utf-8") for p in paths),
                "message": (message.strip() + "\n").encode("utf-8")}, token)
        except (BackendError, OSError) as e:
            return done(ST_FAIL, f"创建临时文件失败：{e}")
        try:
            if paths:
                spec = files["pathspec"]
                r = git(["--literal-pathspecs", "add", "-A", f"--pathspec-from-file={spec}",
                         "--pathspec-file-nul"])
                if (x := stopped(r)):
                    return x
                if r.rc != 0:
                    return done(ST_FAIL, "暂存文件失败：" + (classify_error(r.text) or f"退出码 {r.rc}"))
            r = git(["commit", "-F", files["message"]], PULL_TIMEOUT)   # 提交钩子可能较慢
            if (x := stopped(r)):
                return x
            if r.rc != 0:
                return done(ST_FAIL, "提交失败：" + (classify_error(r.text) or f"退出码 {r.rc}"))
            committed = True
        finally:
            be.remove_temp(tmp)

    # 3. 拉取并合并远端，再推送；推送被拒（期间远端又有新提交）时重来一次
    merged = False
    for attempt in range(2):
        before = head()
        r = git(["pull", "--no-rebase", "--no-edit"], PULL_TIMEOUT)
        if (x := stopped(r)):
            return x
        if r.rc != 0:
            gd = _git_dir(be, repo.path, git)
            if gd and be.exists(be.join(gd, "MERGE_HEAD"), token):
                return done(ST_CONFLICT, f"{prefix()}合并远端时产生冲突，请点「编辑冲突」解决，"
                                         "再点「提交并推送」完成合并并推送")
            return done(ST_FAIL, f"{prefix()}拉取远端失败：" + (classify_error(r.text) or f"退出码 {r.rc}"))
        merged = merged or head() != before
        r = git(["rev-list", "--count", "@{u}..HEAD"])
        try:
            n = int(r.out.strip())
        except ValueError:
            n = -1
        if n == 0:
            return done(ST_UPTODATE, prefix() + "没有需要推送的提交")
        r = git(["push"], PULL_TIMEOUT)
        if (x := stopped(r)):
            return x
        if r.rc == 0:
            parts = ["已提交"] if committed else []
            if merged:
                parts.append("已合并远端更新")
            parts.append(f"已推送 {n} 个提交" if n > 0 else "已推送")
            return done(ST_PUSHED, "，".join(parts))
        msg = classify_error(r.text) or f"退出码 {r.rc}"
        if msg != MSG_PUSH_REJECTED or attempt:
            return done(ST_FAIL, f"{prefix()}推送失败：{msg}")
    return done(ST_FAIL, f"{prefix()}推送失败")


# ---------------------------------------------------------------------------
# 放弃本地修改（唯一会执行 reset / clean 的地方，必须先由用户在清单对话框里确认）
# 流程：git fetch → git reset --hard HEAD → [git clean -fd] → git reset --keep 上游。
# 先获取远端，失败则什么都不动；被 .gitignore 忽略的文件从不清理。
# ---------------------------------------------------------------------------

@dataclass
class LocalWork:
    """一个仓库里会被放弃的内容。"""
    error: str = ""
    changes: list = field(default_factory=list)
    commits: list = field(default_factory=list)   # 未推送的提交（"短哈希 标题"）
    merging: bool = False

    @property
    def dirty(self):
        return bool(self.changes or self.commits or self.merging)


def list_local_work(repo, token=None):
    """读取会被放弃的改动与未推送提交，供确认对话框使用（只读）。"""
    cs = list_changes(repo, token)
    if not cs.ok:
        return LocalWork(error=cs.error)
    r = backend_of(repo).run_git(repo.path, ["log", "--format=%h %s", "@{u}..HEAD"],
                                 CHECK_TIMEOUT, token)
    if r.rc != 0 or r.timed_out:
        return LocalWork(error=classify_error(r.text) or "读取未推送提交失败")
    return LocalWork("", cs.changes, [ln for ln in r.out.splitlines() if ln.strip()], cs.merging)


def discard_repo(repo, clean=False, token=None):
    """放弃本地改动与未推送提交，使当前分支与上游一致；clean=True 时一并删除未跟踪文件。"""
    token = token or CancelToken()
    be = backend_of(repo)
    t0 = time.monotonic()
    logs = []
    discarded = False

    def git(args, timeout=CHECK_TIMEOUT):
        r = be.run_git(repo.path, args, timeout, token)
        logs.append(r.render())
        return r

    def done(status, msg):
        if discarded and status != ST_UPDATED:
            msg = "本地改动已放弃，但未更新到远端：" + msg
        return PullResult(status, msg, "\n\n".join(logs), time.monotonic() - t0)

    def bad(r, what=""):
        if token.cancelled:
            return done(ST_CANCEL, "已取消")
        if r.timed_out:
            return done(ST_TIMEOUT, f"命令执行超过 {r.timeout:.0f} 秒，已终止")
        if r.rc != 0:
            return done(ST_FAIL, what or classify_error(r.text) or f"git 退出码 {r.rc}")
        return None

    if token.cancelled:
        return done(ST_CANCEL, "已取消")

    # 1. 预检与获取远端：到这里为止不改动工作区
    r = git(["rev-parse", "--absolute-git-dir"])
    if (x := bad(r)):
        return x
    git_dir = r.out.strip()
    if any(be.exists(be.join(git_dir, d), token) for d in ("rebase-merge", "rebase-apply")):
        return done(ST_FAIL, MSG_REBASE_PENDING)
    r = git(["symbolic-ref", "--short", "-q", "HEAD"])
    if (x := bad(r, MSG_DETACHED if r.rc == 1 else "")):
        return x
    r = git(["rev-parse", "--abbrev-ref", "--symbolic-full-name", "@{u}"])
    if (x := bad(r, MSG_NO_UPSTREAM)):
        return x
    r = git(["fetch"], PULL_TIMEOUT)
    if (x := bad(r)):
        return x
    r = git(["rev-parse", "--short", "HEAD"])
    if (x := bad(r)):
        return x
    old = r.out.strip()
    r = git(["rev-list", "--count", "@{u}..HEAD"])
    if (x := bad(r)):
        return x
    ahead = r.out.strip() != "0"

    # 2. 放弃改动
    r = git(["reset", "--hard", "HEAD"], PULL_TIMEOUT)
    if (x := bad(r)):
        return x
    discarded = True
    if clean:
        r = git(["clean", "-fd"], PULL_TIMEOUT)
        if (x := bad(r)):
            return x

    # 3. 对齐上游。用 --keep 而不是 --hard：后者会悄悄覆盖同名的未跟踪文件，前者会报错停下
    r = git(["reset", "--keep", "@{u}"], PULL_TIMEOUT)
    if (x := bad(r, "未跟踪文件与远端文件同名，请先移走或勾选删除未跟踪文件"
                 if "untracked" in r.text.lower() else "")):
        return x
    return done(ST_UPDATED, "已放弃本地修改" + (f"（原提交 {old}）" if ahead else ""))


# ---------------------------------------------------------------------------
# 克隆（在当前目录下 git clone 一个新项目；本机或服务器）
# ---------------------------------------------------------------------------

_RE_CTRL = re.compile(r"[\x00-\x1f\x7f]")
_RE_BAD_REF = re.compile(r"[\s~^:?*\[\\]|\.\.|@\{|//|^/|/$|\.$|\.lock$|^-")
_BAD_NAME_CHARS = set('/\\<>:"|?*')


def clone_dir_name(url):
    """由 git 地址推断目录名：.../group/proj.git -> proj；推断不出返回空串。"""
    s = (url or "").strip().rstrip("/\\")
    if s.lower().endswith(".git"):
        s = s[:-4]
    s = s.rstrip("/\\")
    name = re.split(r"[/\\:]", s)[-1] if s else ""
    return name if name and name not in (".", "..") and not name.startswith("-") else ""


def validate_clone(url, branch, name):
    """校验克隆参数，返回 (url, branch, name)；不合法抛 ValueError（中文原因）。"""
    url, branch, name = (url or "").strip(), (branch or "").strip(), (name or "").strip()
    if not url:
        raise ValueError("请填写 git 地址")
    if len(url) > 2048 or _RE_CTRL.search(url) or " " in url:
        raise ValueError("git 地址含非法字符")
    if url.startswith("-"):
        raise ValueError("git 地址不能以 - 开头")
    if branch and (len(branch) > 255 or _RE_CTRL.search(branch) or _RE_BAD_REF.search(branch)):
        raise ValueError("分支名不合法")
    name = name or clone_dir_name(url)
    if not name:
        raise ValueError("请填写目录名")
    if (len(name) > 255 or name in (".", "..") or name.startswith("-") or name.endswith((" ", "."))
            or _RE_CTRL.search(name) or any(c in _BAD_NAME_CHARS for c in name)):
        raise ValueError("目录名不合法（不能含 / \\ : * ? \" < > | 等字符）")
    return url, branch, name


def clone_repo(backend, root, url, branch="", name="", token=None):
    """在 root 下 git clone url 到 root/name；branch 为空时用远端默认分支。返回 PullResult。"""
    token = token or CancelToken()
    be = backend or LOCAL
    t0 = time.monotonic()
    logs = []

    def done(status, message):
        return PullResult(status, message, "\n\n".join(logs), time.monotonic() - t0)

    try:
        url, branch, name = validate_clone(url, branch, name)
    except ValueError as e:
        return done(ST_FAIL, str(e))
    if token.cancelled:
        return done(ST_CANCEL, "已取消")
    if be.exists(be.join(root, name), token):
        return done(ST_FAIL, f"目录已存在：{name}")
    args = ["clone", "--no-progress"] + (["--branch", branch] if branch else []) + ["--", url, name]
    r = be.run_git(root, args, CLONE_TIMEOUT, token)
    logs.append(r.render())
    if token.cancelled:
        return done(ST_CANCEL, "已取消")
    if r.timed_out:
        return done(ST_TIMEOUT, f"克隆超过 {r.timeout:.0f} 秒，已终止")
    if r.rc != 0:
        return done(ST_FAIL, classify_error(r.text) or f"git 退出码 {r.rc}")
    r = be.run_git(be.join(root, name), ["symbolic-ref", "--short", "-q", "HEAD"], CHECK_TIMEOUT, token)
    logs.append(r.render())
    got = r.out.strip() if r.rc == 0 else ""
    return done(ST_CLONED, f"已克隆到 {name}" + (f"（分支 {got}）" if got else ""))


def find_tortoisegit():
    p = shutil.which("TortoiseGitProc")
    if p:
        return p
    for env in ("ProgramW6432", "ProgramFiles", "ProgramFiles(x86)"):
        base = os.environ.get(env)
        if base:
            c = os.path.join(base, "TortoiseGit", "bin", "TortoiseGitProc.exe")
            if os.path.isfile(c):
                return c
    return None


# ---------------------------------------------------------------------------
# 配置
# ---------------------------------------------------------------------------

DEFAULT_CONFIG = {
    "last_dir": "",
    "dirs": [],                 # 左侧目录列表（本机路径或 ssh://…），只是本地记录
    "unchecked": {},
    "ff_only": True,
    "jobs": DEFAULT_JOBS,
    "check_minutes": DEFAULT_CHECK_MINUTES,
    "width": 1460,
    "height": 900,
}


def config_path():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    return os.path.join(base, APP_NAME, "config.json")


def dir_key(path):
    if is_remote_location(path):
        return path.strip()
    return os.path.normcase(os.path.abspath(path))


def normalize_dirs(items):
    """目录列表：只留非空字符串，按 dir_key 去重（保留先出现的），最多 MAX_DIRS 个。"""
    seen, dirs = set(), []
    for p in items if isinstance(items, list) else []:
        if not isinstance(p, str) or not p.strip():
            continue
        p = p.strip()
        key = dir_key(p)
        if key not in seen:
            seen.add(key)
            dirs.append(p)
    return dirs[:MAX_DIRS]


def dir_label(loc):
    """目录列表的两列：(目录名, 所在位置)。"""
    parsed = None
    try:
        parsed = parse_location(loc)
    except SshError:
        pass
    if parsed:
        server, path = parsed
        where = server.ip if server.port == 22 else f"{server.ip}:{server.port}"
        return posixpath.basename(path.rstrip("/")) or path, where
    return os.path.basename(loc.rstrip("\\/")) or loc, "本机"


def load_config():
    cfg = json.loads(json.dumps(DEFAULT_CONFIG))
    try:
        with open(config_path(), encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            if "dirs" not in data and isinstance(data.get("recent"), list):
                data["dirs"] = data["recent"]   # 旧版「最近目录」迁移为目录列表
            for k, default in DEFAULT_CONFIG.items():
                v = data.get(k)
                if isinstance(default, bool):
                    if isinstance(v, bool):
                        cfg[k] = v
                elif isinstance(v, type(default)) and not isinstance(v, bool):
                    cfg[k] = v
    except Exception:
        pass
    try:
        cfg["dirs"] = normalize_dirs(cfg["dirs"])
        cfg["unchecked"] = {k: [n for n in v if isinstance(n, str)]
                            for k, v in cfg["unchecked"].items() if isinstance(v, list)}
        cfg["jobs"] = max(1, min(MAX_JOBS, cfg["jobs"]))
        if cfg["check_minutes"] not in CHECK_INTERVALS:
            cfg["check_minutes"] = DEFAULT_CHECK_MINUTES
        cfg["width"] = max(760, cfg["width"])
        cfg["height"] = max(480, cfg["height"])
    except Exception:
        cfg = json.loads(json.dumps(DEFAULT_CONFIG))
    return cfg


def save_config(cfg):
    try:
        path = config_path()
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=2)
        os.replace(tmp, path)
    except Exception:
        pass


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


STATUS_TAG = {
    ST_UPDATED: "ok", ST_FAIL: "bad", ST_TIMEOUT: "bad", ST_RUN: "run",
    ST_CANCEL: "muted", ST_IDLE: "muted", ST_PUSHED: "ok", ST_CONFLICT: "bad", ST_CLONED: "ok",
}


class App:
    def __init__(self, initial_dir=None):
        set_dpi_awareness()
        self.root = tk.Tk()
        self.root.title(APP_TITLE)
        self.cfg = load_config()
        self.scale = max(1.0, self.root.winfo_fpixels("1i") / 96.0)
        self.events = queue.Queue()
        self.rows = {}           # iid -> dict
        self.root_dir = None
        self.running = False
        self.scanning = False
        self.closing = False
        self.destroyed = False
        self.scan_gen = 0
        self.token = None
        self.run_total = 0
        self.run_done = 0
        self.run_t0 = 0.0
        self.menu_iid = None
        # 状态检查
        self.checking = False
        self.check_token = None
        self.check_gen = 0
        self.check_quiet = False
        self.check_after = None      # 自动检查定时器
        self.last_check = 0.0        # 上次检查结束的 monotonic 时间
        self.last_fetch = 0.0        # 最近一次含 fetch 的检查的开始时间（time.time）
        self.check_started = 0.0
        self.check_full = True
        self.check_iids = set()
        self.stale_after = None      # 重新勾选后的补查定时器
        self.pending = None          # 检查进行中时点了拉取/提交推送：检查停止后再执行的回调
        self.op_iid = None           # 正在提交推送的行
        self.backend = LOCAL         # 当前位置的执行后端（服务器位置为 SSH 会话池）
        self.scan_ok = False         # 当前目录已扫描成功（可在其下克隆）
        self.scan_root = ""          # 当前目录的绝对路径（服务器上为 pwd 结果）
        self.after_scan = None       # 克隆成功后重新扫描时要选中的 (目录名, PullResult)
        self.dir_iids = {}           # 左侧目录列表 iid -> 位置
        self._dir_sync = False       # 程序设置目录列表选中项时，忽略选中事件

        self._setup_style()
        self._build()
        self._refresh_dir_list()
        self._update_controls()
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.bind("<FocusIn>", self._on_focus, add="+")
        self.root.after(100, self._poll)

        start = initial_dir or self.cfg.get("last_dir") or (self.cfg["dirs"] or [""])[0]
        if start:
            self.root.after(50, lambda: self.open_dir(start))
        else:
            self._set_status("请添加总项目文件夹")

    def px(self, v):
        return int(v * self.scale)

    # ---- 界面构建 ----
    def _setup_style(self):
        # 保持单文件可移植，样式由本文件内的 apply_theme 提供。
        root = self.root
        px = self.px
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        limit_w, limit_h = sw - px(32), sh - px(100)
        root.minsize(min(px(1020), limit_w), min(px(620), limit_h))
        width = min(px(self.cfg['width']), limit_w)
        height = min(px(self.cfg['height']), limit_h)
        root.geometry(f"{width}x{height}+{(sw-width)//2}+{max(0, (sh-height-px(50))//2)}")
        compact = limit_h < px(760)
        self.gap = px(10 if compact else 16)
        for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
            tkfont.nametofont(name).configure(family="Microsoft YaHei UI", size=10)
        tkfont.nametofont("TkFixedFont").configure(family="Consolas", size=10)
        apply_theme(root, self.scale, compact)

    def _build(self):
        root = self.root
        pad = self.gap

        top = ttk.Frame(root, padding=(pad, pad, pad, 2))
        top.pack(fill="x")
        ttk.Label(top, text="工作目录", style="Section.TLabel").pack(side="left")
        self.dir_var = tk.StringVar()
        self.dir_box = ttk.Label(top, textvariable=self.dir_var, anchor="w")
        self.dir_box.pack(side="left", fill="x", expand=True, padx=(8, 4))
        self.btn_rescan = ttk.Button(top, text="重新扫描", command=self.rescan)
        self.btn_rescan.pack(side="left", padx=(self.px(8), 0))
        self.btn_check = ttk.Button(top, text="检查状态", command=lambda: self.start_check(True))
        self.btn_check.pack(side="left", padx=(self.px(8), 0))
        options = ttk.Frame(root, padding=(pad, 6, pad, 0))
        options.pack(fill="x")
        self.interval_labels = {m: (f"{m} 分钟" if m else "关闭") for m in CHECK_INTERVALS}
        self.interval_var = tk.StringVar(value=self.interval_labels[self.cfg["check_minutes"]])
        self.interval_box = ttk.Combobox(options, textvariable=self.interval_var, width=7,
                                         state="readonly", values=list(self.interval_labels.values()))
        self.interval_box.bind("<<ComboboxSelected>>", self._on_interval)
        self.interval_box.pack(side="right")
        ttk.Label(options, text="自动检查:").pack(side="right", padx=(12, 2))
        self.jobs_var = tk.StringVar(value=str(self.cfg["jobs"]))
        self.jobs_box = ttk.Combobox(options, textvariable=self.jobs_var, width=3, state="readonly",
                                     values=[str(i) for i in range(1, MAX_JOBS + 1)])
        self.jobs_box.pack(side="right")
        ttk.Label(options, text="并发:").pack(side="right", padx=(12, 2))
        self.ff_var = tk.BooleanVar(value=self.cfg["ff_only"])
        self.ff_check = ttk.Checkbutton(options, text="仅快进（--ff-only）", variable=self.ff_var)
        self.ff_check.pack(side="right", padx=(12, 0))

        # 底部（先 pack，保证缩小窗口时仍可见）
        sb = ttk.Frame(root, padding=(pad, 2, pad, pad))
        sb.pack(side="bottom", fill="x")
        self.sync_var = tk.StringVar()
        ttk.Label(sb, textvariable=self.sync_var, anchor="e").pack(side="right")
        self.status_var = tk.StringVar()
        ttk.Label(sb, textvariable=self.status_var, anchor="w").pack(side="left", fill="x", expand=True)
        act = ttk.Frame(root, padding=(pad, 4, pad, 2))
        act.pack(side="bottom", fill="x")
        self.btn_start = ttk.Button(act, text="开始拉取", style="Primary.TButton", command=self.start_pull)
        self.btn_start.pack(side="left")
        self.btn_stop = ttk.Button(act, text="停止", command=self.stop)
        self.btn_stop.pack(side="left", padx=(self.px(8), 0))
        self.progress = ttk.Progressbar(act, length=self.px(180), mode="determinate")
        self.progress.pack(side="left", padx=(8, 4))
        self.progress_var = tk.StringVar(value="")
        ttk.Label(act, textvariable=self.progress_var).pack(side="left")
        self.summary_var = tk.StringVar(value="")
        ttk.Label(act, textvariable=self.summary_var).pack(side="left", padx=12)
        self.btn_copy = ttk.Button(act, text="复制失败摘要", command=self.copy_failures)
        self.btn_copy.pack(side="right")

        main = ttk.PanedWindow(root, orient="horizontal")
        main.pack(fill="both", expand=True, padx=pad, pady=(4, 0))

        # 左：目录列表
        left = ttk.Frame(main)
        ttk.Label(left, text="目录列表", style="Section.TLabel").pack(anchor="w", pady=(0, 6))
        lb = ttk.Frame(left)
        lb.pack(side="bottom", fill="x", pady=(4, 0))
        self.btn_browse = ttk.Button(lb, text="添加目录…", command=self.browse)
        self.btn_server = ttk.Button(lb, text="服务器…", command=self.connect_server)
        self.btn_del_dir = ttk.Button(lb, text="移除", style="Danger.TButton", command=self.remove_dir)
        for i, b in enumerate((self.btn_browse, self.btn_server, self.btn_del_dir)):
            b.grid(row=0, column=i, sticky="we", padx=(0 if i == 0 else 2, 0))
            lb.columnconfigure(i, weight=1, uniform="dirbtn")
        lf = card_frame(left)
        lf.pack(fill="both", expand=True)
        self.dir_tree = ttk.Treeview(lf, columns=("where",), show="tree", selectmode="browse")
        self.dir_tree.column("#0", width=self.px(170), minwidth=self.px(60), stretch=True)
        self.dir_tree.column("where", width=self.px(110), stretch=False, anchor="w")
        self.dir_tree.tag_configure("remote", foreground="#0969da")
        dvsb = ttk.Scrollbar(lf, orient="vertical", command=self.dir_tree.yview)
        self.dir_tree.configure(yscrollcommand=auto_scroll(dvsb, self.dir_tree, side="right", fill="y"))
        self.dir_tree.pack(side="left", fill="both", expand=True)
        self.dir_tree.bind("<<TreeviewSelect>>", self._on_dir_select)
        self.dir_tree.bind("<Delete>", lambda e: self.remove_dir())
        main.add(left, weight=0)

        # 右：当前目录下的项目
        right = ttk.Frame(main)
        main.add(right, weight=1)
        bar = options
        self.sel_buttons = []
        for text, cmd in (("全选", self.check_all), ("全不选", self.check_none),
                          ("反选", self.check_invert), ("选中失败项", self.check_failed),
                          ("选中待拉取", self.check_behind)):
            b = ttk.Button(bar, text=text, command=cmd)
            b.pack(side="left", padx=(0, 4))
            self.sel_buttons.append(b)
        self.btn_clone = ttk.Button(top, text="克隆项目…", command=self.clone_project)
        self.btn_clone.pack(side="right")
        self.btn_pull_sel = ttk.Button(top, text="更新选中项目", command=self.pull_selected)
        self.btn_pull_sel.pack(side="right", padx=4)
        self.btn_discard = ttk.Button(top, text=ACT_DISCARD + "…", style="Danger.TButton",
                                      command=self.discard_selected)
        self.btn_discard.pack(side="right", padx=(self.px(8), 0))

        paned = ttk.PanedWindow(right, orient="vertical")
        paned.pack(fill="both", expand=True)

        tf = card_frame(paned)
        cols = ("check", "name", "branch", "sync", "action", "status", "message", "time")
        self.tree = ttk.Treeview(tf, columns=cols, height=6, show="headings", selectmode="extended")
        heads = {"check": "☑", "name": "项目", "branch": "分支", "sync": "本地/远端",
                 "action": "提交推送", "status": "执行状态", "message": "说明", "time": "耗时"}
        widths = {"check": 36, "name": 160, "branch": 90, "sync": 210, "action": 118,
                  "status": 88, "message": 260, "time": 56}
        left = ("name", "branch", "sync", "message")
        for c in cols:
            self.tree.heading(c, text=heads[c], anchor="w" if c in left else "center")
            self.tree.column(c, width=self.px(widths[c]),
                             minwidth=self.px(110 if c == "message" else 24), stretch=(c == "message"),
                             anchor="w" if c in left else "center")
        self.tree.heading("check", command=self.toggle_all_heading)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=auto_scroll(vsb, self.tree, side="right", fill="y"))
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.tag_configure("ok", foreground="#1a7f37")
        self.tree.tag_configure("bad", foreground="#cf222e")
        self.tree.tag_configure("run", foreground="#0969da")
        self.tree.tag_configure("muted", foreground="#808080")
        self.tree.tag_configure("warn", foreground="#bc4c00")
        self.tree.tag_configure("dirty", foreground="#8250df")
        self.tree.bind("<Button-1>", self._on_click)
        self.tree.bind("<Motion>", self._on_motion)
        self.tree.bind("<Double-1>", self._on_double)
        self.tree.bind("<Button-3>", self._on_right_click)
        self.tree.bind("<space>", self._on_space)
        self.tree.bind("<<TreeviewSelect>>", lambda e: self._show_detail())
        paned.add(tf, weight=3)

        df = ttk.Frame(paned)
        ttk.Label(df, text="执行详情", style="Section.TLabel").pack(anchor="w")
        dc = card_frame(df)
        dc.pack(fill="both", expand=True)
        self.detail = tk.Text(dc, height=6, wrap="char", spacing3=self.px(3), font="TkFixedFont", undo=False)
        dsb = ttk.Scrollbar(dc, orient="vertical", command=self.detail.yview)
        self.detail.configure(yscrollcommand=auto_scroll(dsb, self.detail, side="right", fill="y"))
        self.detail.pack(side="left", fill="both", expand=True)
        self.detail.bind("<Key>", self._detail_key)
        for seq in ("<<Paste>>", "<<Cut>>", "<<Clear>>"):
            self.detail.bind(seq, lambda e: "break")
        paned.add(df, weight=1)

        self.menu = tk.Menu(root, tearoff=0)
        self.menu.add_command(label="打开目录", command=lambda: self._open_folder(self.menu_iid))
        self.menu.add_command(label="复制说明", command=lambda: self._copy_message(self.menu_iid))
        self.menu.add_command(label="更新此项目（git pull）",
                              command=lambda: self.start_pull([self.menu_iid]))
        self.menu.add_command(label=ACT_COMMIT_PUSH, command=lambda: self.do_action(self.menu_iid))
        self.menu.add_separator()
        self.menu.add_command(label=ACT_DISCARD + "…",
                              command=lambda: self.discard_selected([self.menu_iid]))

    # ---- 状态 ----
    def _set_status(self, text):
        self.status_var.set(text)

    def _update_controls(self):
        busy = self.running or self.scanning
        has_rows = bool(self.rows)
        for w in [self.btn_browse, self.btn_server, self.btn_rescan, self.ff_check,
                  self.jobs_box,
                  self.interval_box,
                  *self.sel_buttons]:
            w.state(["disabled"] if busy else ["!disabled"])
        self.btn_del_dir.state(["disabled"] if self.running else ["!disabled"])
        self.btn_start.state(["!disabled"] if (not busy and has_rows) else ["disabled"])
        self.btn_pull_sel.state(["!disabled"] if (not busy and has_rows) else ["disabled"])
        self.btn_discard.state(["!disabled"] if (not busy and has_rows) else ["disabled"])
        self.btn_clone.state(["!disabled"] if (not busy and self.scan_ok) else ["disabled"])
        self.btn_stop.state(["!disabled"] if (self.running and not self.token.cancelled) else ["disabled"])
        self.btn_check.configure(text="检查中…" if self.checking else "检查状态")
        self.btn_check.state(["!disabled"] if (not busy and has_rows and not self.checking)
                             else ["disabled"])

    def _render_row(self, iid):
        r = self.rows[iid]
        secs = r["seconds"]
        t = f"{secs:.1f}s" if secs else ""
        sync = r["sync"]
        act = self._row_action(iid)
        values = ("☑" if r["checked"] else "☐", r["repo"].name, r["repo"].branch,
                  sync_text(sync), f"[ {act} ]" if act else "", r["status"], r["message"], t)
        tag = STATUS_TAG.get(r["status"])
        # 有未提交改动/冲突时用单独的紫色，与「待拉取/未推送」等橙色区分；拉取失败仍显示红色
        dirty = r["checked"] and sync is not None and (sync.changed or sync.conflicts or sync.merging)
        if r["status"] == ST_IDLE and r["checked"] and sync is not None:
            tag = "dirty" if dirty else ("warn" if sync_parts(sync) else None)
        elif dirty and r["status"] in (ST_UPDATED, ST_UPTODATE, ST_PUSHED):
            tag = "dirty"
        # 未勾选：不再检查，整行置灰，保留上次结果仅供参考
        self.tree.item(iid, values=values, tags=(tag,) if tag else ())

    def _update_sync_summary(self):
        infos = [r["sync"] for r in self.rows.values() if r["checked"] and r["sync"] is not None]
        if self.checking:
            self.sync_var.set("正在检查本地/远端状态…")
            return
        if not infos:
            self.sync_var.set("")
            return
        cnt = lambda pred: sum(1 for i in infos if pred(i))
        parts = []
        for label, n in (("待拉取", cnt(lambda i: i.behind)),
                         ("未推送", cnt(lambda i: i.ahead)),
                         ("未提交", cnt(lambda i: i.changed or i.untracked or i.conflicts)),
                         ("检查/获取失败", cnt(lambda i: i.error or i.fetch_error))):
            if n:
                parts.append(f"{label} {n} 个")
        head = "，".join(parts) if parts else "全部已同步"
        last = max(i.checked_at for i in infos)
        self.sync_var.set(f"{head}（检查于 {time.strftime('%H:%M', time.localtime(last))}）")

    def _update_summary(self):
        cnt = {}
        for r in self.rows.values():
            cnt[r["status"]] = cnt.get(r["status"], 0) + 1
        parts = [f"已更新 {cnt.get(ST_UPDATED, 0)}", f"已是最新 {cnt.get(ST_UPTODATE, 0)}",
                 f"失败 {cnt.get(ST_FAIL, 0)}"]
        if cnt.get(ST_TIMEOUT):
            parts.append(f"超时 {cnt[ST_TIMEOUT]}")
        if cnt.get(ST_CANCEL):
            parts.append(f"已取消 {cnt[ST_CANCEL]}")
        self.summary_var.set("  ".join(parts) if self.run_total else "")
        self.progress.configure(maximum=max(1, self.run_total), value=self.run_done)
        self.progress_var.set(f"{self.run_done}/{self.run_total}" if self.run_total else "")

    # ---- 目录 ----
    def browse(self):
        if self.running or self.scanning:
            return
        init = self.root_dir or self.dir_var.get() or os.path.expanduser("~")
        if is_remote_location(init):
            init = os.path.expanduser("~")
        path = filedialog.askdirectory(parent=self.root, initialdir=init, title="选择总项目文件夹")
        if path:
            self.open_dir(path)

    def rescan(self):
        self.open_dir(self.dir_var.get() or self.root_dir or "")

    def open_dir(self, path):
        if self.running:
            return
        path = (path or "").strip().strip('"').strip()
        if not path:
            self._set_status("请选择总项目文件夹")
            return
        if is_remote_location(path):
            try:
                server, rpath = parse_location(path)
            except SshError as e:
                self._set_status(str(e))
                return
            self._open_remote(server, rpath)
            return
        path = os.path.abspath(os.path.expanduser(path))
        gen = self._begin_open(path, os.path.basename(path.rstrip("\\/")) or path)
        self._set_status(f"正在扫描 {path} …")
        threading.Thread(target=self._scan_worker, args=(gen, path), daemon=True).start()

    def _begin_open(self, loc, name):
        """切换到新位置：清空列表、进入扫描中状态，返回本次扫描代号。"""
        self._save_checks()
        self._abandon_check()
        self.root_dir = loc
        self.scan_ok = False
        self.scan_root = ""
        self.dir_var.set(loc)
        self._sync_dir_selection()
        # 目录名放最前：任务栏会截断长标题，多开时靠它区分；完整路径在「工作目录」处显示
        self.root.title(f"{name} - {APP_TITLE}")
        self.tree.delete(*self.tree.get_children())
        self.rows.clear()
        self.run_total = self.run_done = 0
        self._update_summary()
        self._update_sync_summary()
        self._show_detail()
        self.scanning = True
        self._update_controls()
        self.scan_gen += 1
        return self.scan_gen

    def _scan_worker(self, gen, path):
        try:
            self.events.put(("scan_done", gen, scan_dir(path), LOCAL))
        except ScanError as e:
            self.events.put(("scan_error", gen, str(e)))
        except Exception as e:
            self.events.put(("scan_error", gen, f"扫描失败：{type(e).__name__}: {e}"))

    def connect_server(self):
        if self.running or self.scanning:
            return
        server, rpath = None, "~"
        if self.backend.remote and self.root_dir:
            try:
                server, rpath = parse_location(self.root_dir)
            except SshError:
                pass
        dlg = ServerDialog(self, server, rpath)
        if dlg.result is not None:
            server, rpath, password = dlg.result
            self._open_remote(server, rpath, password)

    def _open_remote(self, server, rpath, password=None):
        """登录服务器（首次用密码写入公钥，之后免密）并扫描目录；全部在工作线程中完成。"""
        loc = format_location(server, rpath)
        name = f"{posixpath.basename(rpath.rstrip('/')) or rpath}@{server.ip}"
        be = self.backend if (self.backend.remote and self.backend.server == server) else None
        gen = self._begin_open(loc, name)
        self._set_status(f"正在连接 {server.host}:{server.port} 并扫描 {rpath} …")
        threading.Thread(target=self._remote_worker, args=(gen, server, rpath, password, be),
                         daemon=True).start()

    def _remote_worker(self, gen, server, rpath, password, be):
        new = be is None
        try:
            if new:
                ssh_login(server, password)
                be = open_ssh_backend(server)
            try:
                res = be.scan(rpath)
            except BaseException:
                if new:
                    be.close()
                raise
            self.events.put(("scan_done", gen, res, be))
        except NeedPassword as e:
            self.events.put(("need_password", gen, server, rpath, str(e)))
        except HostKeyChanged as e:
            self.events.put(("hostkey", gen, server, rpath, password, e))
        except SshError as e:
            msg = f"连接失败：{e}"
            if e.raw:
                msg += f"\n\nssh 原始输出：\n{e.raw}"
            self.events.put(("scan_error", gen, msg))
        except ScanError as e:
            self.events.put(("scan_error", gen, str(e)))
        except Exception as e:
            self.events.put(("scan_error", gen, f"连接失败：{type(e).__name__}: {e}"))

    def _set_backend(self, be):
        if be is not self.backend:
            old, self.backend = self.backend, be
            old.close()

    def _on_need_password(self, server, rpath, msg):
        dlg = ServerDialog(self, server, rpath, note=msg, focus_password=True)
        if dlg.result is not None:
            server, rpath, password = dlg.result
            self._open_remote(server, rpath, password)

    def _on_hostkey(self, server, rpath, password, err):
        fp = f"\n\n服务器当前指纹：{err.fingerprint}" if err.fingerprint else ""
        if not messagebox.askyesno(
                APP_NAME, f"{server.host}:{server.port} 的主机指纹与本机记录不一致（服务器重装过，"
                          f"或存在中间人）。{fp}\n\n确认是自己的服务器后，清除本机记录的旧指纹并重新连接？",
                icon="warning", parent=self.root):
            self._set_status(f"连接失败：{err}")
            return
        rc, out_text = clear_host_key(server)
        if rc != 0:
            self._set_status(f"清除旧指纹失败：{out_text.strip()}")
            return
        self._open_remote(server, rpath, password)

    def _remember_dir(self, path):
        key = dir_key(path)
        self.cfg["last_dir"] = path
        if all(dir_key(p) != key for p in self.cfg["dirs"]):
            self.cfg["dirs"] = normalize_dirs(self.cfg["dirs"] + [path])
            self._refresh_dir_list()
        save_config(self.cfg)

    # ---- 左侧目录列表 ----
    def _refresh_dir_list(self):
        self.dir_tree.delete(*self.dir_tree.get_children())
        self.dir_iids.clear()
        self._fit_where_column()
        for i, loc in enumerate(self.cfg["dirs"]):
            iid = f"d{i}"
            name, where = dir_label(loc)
            self.dir_tree.insert("", "end", iid=iid, text=name, values=(where,),
                                 tags=("remote",) if is_remote_location(loc) else ())
            self.dir_iids[iid] = loc
        self._sync_dir_selection()

    def _fit_where_column(self):
        """「位置」列按最长的 IP:端口 定宽，避免端口被遮挡。"""
        texts = ["本机"] + [dir_label(loc)[1] for loc in self.cfg["dirs"]]
        try:
            f = tkfont.Font(root=self.root,
                            font=ttk.Style(self.root).lookup("Treeview", "font") or "TkDefaultFont")
            w = max(f.measure(t) for t in texts) + self.px(18)
        except Exception:
            w = self.px(9 * max(len(t) for t in texts) + 18)
        self.dir_tree.column("where", width=w, minwidth=w, stretch=False)

    def _sync_dir_selection(self):
        """让目录列表的选中项与当前目录一致（不触发切换）。"""
        key = dir_key(self.root_dir) if self.root_dir else None
        iid = next((i for i, loc in self.dir_iids.items() if key and dir_key(loc) == key), None)
        if tuple(self.dir_tree.selection()) == ((iid,) if iid else ()):
            return
        self._dir_sync = True
        if iid:
            self.dir_tree.selection_set(iid)
            self.dir_tree.focus(iid)
            self.dir_tree.see(iid)
        else:
            self.dir_tree.selection_set(())
        # 选中事件是排队的虚拟事件，处理完它之后再解除屏蔽
        self.root.after_idle(lambda: setattr(self, "_dir_sync", False))

    def _on_dir_select(self, _e=None):
        if self._dir_sync:
            return
        sel = self.dir_tree.selection()
        loc = self.dir_iids.get(sel[0]) if sel else None
        if loc is None:
            return
        if (self.root_dir and dir_key(loc) == dir_key(self.root_dir)
                and (self.scanning or self.scan_ok)):
            return
        if self.running:
            self._set_status("正在执行 git 操作，完成后再切换目录")
            self._sync_dir_selection()
            return
        self.open_dir(loc)

    def remove_dir(self):
        sel = self.dir_tree.selection()
        loc = self.dir_iids.get(sel[0]) if sel else None
        if loc is None:
            self._set_status("请先在目录列表中选中要移除的目录")
            return
        key = dir_key(loc)
        current = bool(self.root_dir) and dir_key(self.root_dir) == key
        if current and self.running:
            self._set_status("正在执行 git 操作，完成后再移除")
            return
        name, where = dir_label(loc)
        if not messagebox.askyesno(APP_NAME, f"从目录列表移除「{name}」（{where}）？\n\n{loc}",
                                   parent=self.root):
            return
        dirs = self.cfg["dirs"]
        idx = next((i for i, p in enumerate(dirs) if dir_key(p) == key), len(dirs))
        self.cfg["dirs"] = [p for p in dirs if dir_key(p) != key]
        self.cfg["unchecked"].pop(key, None)
        if self.cfg.get("last_dir") and dir_key(self.cfg["last_dir"]) == key:
            self.cfg["last_dir"] = ""
        if current:
            self._close_dir()
        save_config(self.cfg)
        self._refresh_dir_list()
        self._set_status(f"已从目录列表移除 {name}")
        if current and self.cfg["dirs"]:
            self.open_dir(self.cfg["dirs"][min(idx, len(self.cfg["dirs"]) - 1)])

    def _close_dir(self):
        """关闭当前目录：清空右侧、丢弃进行中的扫描/检查、断开服务器连接。"""
        self._abandon_check()
        self.scan_gen += 1
        self.scanning = False
        self.root_dir = None
        self.scan_ok = False
        self.scan_root = ""
        self.after_scan = None
        self.dir_var.set("")
        self.root.title(APP_TITLE)
        self.tree.delete(*self.tree.get_children())
        self.rows.clear()
        self.run_total = self.run_done = 0
        self._update_summary()
        self._update_sync_summary()
        self._show_detail()
        self._set_backend(LOCAL)
        self._update_controls()

    def _save_checks(self):
        if not self.root_dir or not self.rows:
            return
        key = dir_key(self.root_dir)
        names = sorted(r["repo"].name for r in self.rows.values() if not r["checked"])
        if names:
            self.cfg["unchecked"][key] = names
        else:
            self.cfg["unchecked"].pop(key, None)

    def _on_scan_done(self, res):
        self.scan_ok = True
        self.scan_root = res.root
        self._remember_dir(self.root_dir)
        unchecked = set(self.cfg["unchecked"].get(dir_key(self.root_dir), []))
        for i, repo in enumerate(res.repos):
            iid = f"r{i}"
            self.rows[iid] = {"repo": repo, "checked": repo.name not in unchecked,
                              "status": ST_IDLE, "message": "", "detail": "",
                              "seconds": None, "order": i, "sync": None}
            self.tree.insert("", "end", iid=iid)
            self._render_row(iid)
        parts = []
        if res.repos:
            parts.append(f"共 {len(res.repos)} 个仓库")
        else:
            parts.append("该目录下没有找到 git 仓库")
        if res.root_is_repo:
            parts.append("该目录本身是一个仓库，已作为第一项列出")
        if res.ignored:
            parts.append(f"已忽略 {res.ignored} 个非 git 目录")
        self._set_status("；".join(parts))
        cloned, self.after_scan = self.after_scan, None
        if res.repos:
            sel = "r0"
            if cloned is not None:
                name, cres = cloned
                sel = next((iid for iid, r in self.rows.items() if r["repo"].name == name), sel)
                if self.rows[sel]["repo"].name == name:
                    self.rows[sel].update(status=cres.status, message=cres.message,
                                          detail=cres.detail, seconds=cres.seconds)
                    self._render_row(sel)
                    self._set_status(f"{name}：{cres.message}")
            self.tree.selection_set(sel)
            self.tree.focus(sel)
            self.tree.see(sel)
            self.start_check(True, quiet=True)  # 结果汇总在右下角，左侧保留扫描提示

    # ---- 勾选 ----
    def _set_checked(self, iids, value_fn):
        if self.running or self.scanning:
            return
        for iid in iids:
            if iid in self.rows:
                self.rows[iid]["checked"] = value_fn(self.rows[iid])
                self._render_row(iid)
        self._update_sync_summary()
        if self._stale_checked():
            self._schedule_stale_check()

    def check_all(self):
        self._set_checked(list(self.rows), lambda r: True)

    def check_none(self):
        self._set_checked(list(self.rows), lambda r: False)

    def check_invert(self):
        self._set_checked(list(self.rows), lambda r: not r["checked"])

    def check_failed(self):
        if not any(r["status"] in BAD_STATUSES for r in self.rows.values()):
            self._set_status("没有失败项")
            return
        self._set_checked(list(self.rows), lambda r: r["status"] in BAD_STATUSES)

    def check_behind(self):
        behind = lambda r: bool(r["sync"] and r["sync"].behind)
        if not any(behind(r) for r in self.rows.values()):
            self._set_status("没有待拉取的仓库（以最近一次状态检查为准）")
            return
        self._set_checked(list(self.rows), behind)

    def toggle_all_heading(self):
        if all(r["checked"] for r in self.rows.values()):
            self.check_none()
        else:
            self.check_all()

    def _cell_column(self, e):
        """鼠标所在单元格的列名（check/name/.../action），不在单元格上返回 None。"""
        if self.tree.identify_region(e.x, e.y) != "cell":
            return None
        try:
            return self.tree.column(self.tree.identify_column(e.x), "id")
        except tk.TclError:
            return None

    def _on_click(self, e):
        col = self._cell_column(e)
        iid = self.tree.identify_row(e.y)
        if not iid:
            return
        if col == "check":
            self._set_checked([iid], lambda r: not r["checked"])
        elif col == "action" and self._row_action(iid):
            # 先让行被选中（详情区可见），再执行动作
            self.root.after_idle(lambda: self.do_action(iid))

    def _on_motion(self, e):
        iid = self.tree.identify_row(e.y)
        hot = bool(iid) and self._cell_column(e) == "action" and bool(self._row_action(iid))
        cursor = "hand2" if hot else ""
        if str(self.tree.cget("cursor")) != cursor:
            self.tree.configure(cursor=cursor)

    def _on_double(self, e):
        iid = self.tree.identify_row(e.y)
        if not iid:
            return
        col = self._cell_column(e)
        if col == "check":
            self._set_checked([iid], lambda r: not r["checked"])
            return "break"
        if col == "action":
            return "break"   # 单击已触发动作，双击不再打开目录
        self._open_folder(iid)
        return "break"

    def _on_space(self, e):
        self._set_checked(list(self.tree.selection()), lambda r: not r["checked"])
        return "break"

    def _on_right_click(self, e):
        iid = self.tree.identify_row(e.y)
        if not iid:
            return
        if iid not in self.tree.selection():
            self.tree.selection_set(iid)
        self.tree.focus(iid)
        self.menu_iid = iid
        busy = self.running or self.scanning
        self.menu.entryconfigure(0, label="打开 SSH 终端" if self.backend.remote else "打开目录")
        self.menu.entryconfigure(2, state="disabled" if busy else "normal")
        act = self._row_action(iid)
        self.menu.entryconfigure(3, label=(act + ("…" if act == ACT_COMMIT_PUSH else ""))
                                 if act else "提交推送（无需操作）",
                                 state="normal" if act and not busy else "disabled")
        self.menu.entryconfigure(5, state="disabled" if busy else "normal")
        try:
            self.menu.tk_popup(e.x_root, e.y_root)
        finally:
            self.menu.grab_release()

    def _open_folder(self, iid):
        if iid not in self.rows:
            return
        repo = self.rows[iid]["repo"]
        be = backend_of(repo)
        try:
            if be.remote:
                open_ssh_terminal(be.server, repo.path)
            else:
                os.startfile(repo.path)
        except Exception as ex:
            self._set_status(f"无法打开{'SSH 终端' if be.remote else '目录'}：{ex}")
            return False
        return True

    def _copy_message(self, iid):
        if iid in self.rows:
            r = self.rows[iid]
            text = f"{r['repo'].name} [{r['repo'].branch}]: {r['status']} {r['message']}".rstrip()
            if r["sync"] is not None:
                text += f"（本地/远端：{sync_text(r['sync'])}）"
            self._to_clipboard(text)
            self._set_status("已复制到剪贴板")

    def _to_clipboard(self, text):
        self.root.clipboard_clear()
        self.root.clipboard_append(text)

    # ---- 详情 ----
    def _detail_key(self, e):
        ctrl = bool(e.state & 0x4)
        key = e.keysym.lower()
        if ctrl and key == "a":
            self.detail.tag_add("sel", "1.0", "end")
            return "break"
        if ctrl and key in ("c", "insert"):
            return None
        if e.keysym in ("Left", "Right", "Up", "Down", "Home", "End", "Prior", "Next"):
            return None
        return "break"

    def _show_detail(self):
        sel = self.tree.selection()
        text = ""
        if sel and sel[0] in self.rows:
            r = self.rows[sel[0]]
            repo = r["repo"]
            sync = r["sync"]
            lines = [f"项目：{repo.name}", f"路径：{repo.path}", f"分支：{repo.branch}"]
            if sync is not None:
                when = time.strftime("%H:%M:%S", time.localtime(sync.checked_at))
                how = "已获取远端" if sync.fetched else "仅本地，未获取远端"
                lines.append(f"本地/远端：{sync_text(sync)}（检查于 {when}，{how}）")
                if not r["checked"]:
                    lines.append("（未勾选，已暂停检查；以上为勾选时的最后结果）")
                if sync.upstream:
                    lines.append(f"上游分支：{sync.upstream}")
                if sync.fetch_error:
                    lines.append(f"远端获取失败：{sync.fetch_error}（「待拉取」为上次获取时的结果）")
            lines.append(f"执行状态：{r['status']}")
            if r["message"]:
                lines.append(f"说明：{r['message']}")
            if r["seconds"]:
                lines.append(f"耗时：{r['seconds']:.1f}s")
            lines.append("")
            lines.append(r["detail"] or "（尚无拉取输出）")
            if sync is not None and sync.detail:
                lines += ["", "—— 最近一次状态检查 ——", sync.detail]
            text = "\n".join(lines)
        self.detail.delete("1.0", "end")
        self.detail.insert("1.0", text)

    # ---- 执行 ----
    def start_pull(self, only=None, work=None, what="拉取"):
        """work(repo, token)：替换默认的拉取动作（放弃本地修改时使用），what 为其显示名。"""
        if self.running or self.scanning:
            return
        if self.checking:
            # 后台 fetch 与 pull 同时写同一仓库会争抢引用锁：先停检查，检查线程结束后再拉取
            self.pending = lambda: self.start_pull(only, work, what)
            self.check_token.cancel()
            self._set_status(f"正在停止状态检查，随后开始{what}…")
            return
        if only is None:
            targets = [iid for iid in self.tree.get_children() if self.rows[iid]["checked"]]
        else:
            targets = [iid for iid in only if iid in self.rows]
        if not targets:
            self._set_status("请先勾选要拉取的仓库")
            return
        try:
            jobs = max(1, min(MAX_JOBS, int(self.jobs_var.get())))
        except ValueError:
            jobs = DEFAULT_JOBS
        ff_only = bool(self.ff_var.get())
        self.cfg["jobs"] = jobs
        self.cfg["ff_only"] = ff_only
        self._save_checks()
        save_config(self.cfg)

        target_set = set(targets)
        for iid, r in self.rows.items():
            if iid in target_set:
                r.update(status=ST_WAIT, message="", detail="", seconds=None)
            elif only is None:
                r.update(status=ST_IDLE, message="", detail="", seconds=None)
            else:
                continue
            self._render_row(iid)

        self.token = CancelToken()
        self.running = True
        self.run_total = len(targets)
        self.run_done = 0
        self.run_t0 = time.monotonic()
        self.btn_stop.configure(text="停止")
        self._update_controls()
        self._update_summary()
        self._show_detail()
        mode = "仅快进" if ff_only else "合并"
        self._set_status(f"正在{what} {len(targets)} 个仓库（{mode}，并发 {jobs}）…" if work is None
                         else f"正在{what}：{len(targets)} 个仓库…")
        items = [(iid, self.rows[iid]["repo"]) for iid in targets]
        threading.Thread(target=self._run_worker, args=(items, ff_only, jobs, self.token, work),
                         daemon=True).start()

    def _run_worker(self, items, ff_only, jobs, token, work=None):
        try:
            pull_many(items, ff_only, jobs, token,
                      on_start=lambda k: self.events.put(("start", k)),
                      on_result=lambda k, res: self.events.put(("result", k, res)), work=work)
        except Exception:
            self.events.put(("error", traceback.format_exc()))
        finally:
            self.events.put(("run_done",))

    def stop(self):
        if not self.running or self.token is None or self.token.cancelled:
            return
        self.token.cancel()
        self.btn_stop.configure(text="正在停止…")
        self._update_controls()
        self._set_status("正在停止…")

    def _on_run_done(self):
        self.running = False
        bad = lambda iid: 0 if self.rows[iid]["status"] in BAD_STATUSES else 1
        order = sorted(self.rows, key=lambda iid: (bad(iid), self.rows[iid]["order"]))
        for idx, iid in enumerate(order):
            self.tree.move(iid, "", idx)
        elapsed = time.monotonic() - self.run_t0
        stopped = self.token is not None and self.token.cancelled
        self.btn_stop.configure(text="停止")
        self._update_controls()
        self._update_summary()
        nbad = sum(1 for r in self.rows.values() if r["status"] in BAD_STATUSES)
        head = "已停止" if stopped else "完成"
        tail = f"，{nbad} 个失败项已置顶" if nbad else ""
        self._set_status(f"{head}：共 {self.run_total} 项，用时 {elapsed:.1f}s{tail}")
        if self.closing:
            self._destroy()
            return
        # pull 已获取过远端，这里只刷新本地状态
        self.start_check(False, quiet=True)

    def pull_selected(self):
        sel = [iid for iid in self.tree.selection() if iid in self.rows]
        if not sel:
            self._set_status("请先在列表中选中要更新的项目")
            return
        self.start_pull(sel)

    # ---- 放弃本地修改 ----
    def discard_selected(self, iids=None):
        if self.running or self.scanning:
            return
        sel = [iid for iid in (iids or self.tree.selection()) if iid in self.rows]
        if not sel:
            self._set_status("请先在列表中选中要放弃修改的项目")
            return
        items = [(iid, self.rows[iid]["repo"]) for iid in sel]
        self._set_status(f"正在读取 {len(items)} 个项目的本地修改…")
        threading.Thread(target=self._local_work_worker, args=(self.scan_gen, items, self._jobs()),
                         daemon=True).start()

    def _local_work_worker(self, gen, items, jobs):
        def one(item):
            try:
                return (*item, list_local_work(item[1]))
            except Exception as ex:
                return (*item, LocalWork(error=f"{type(ex).__name__}: {ex}"))

        with ThreadPoolExecutor(max_workers=jobs) as ex:
            self.events.put(("local_work", gen, list(ex.map(one, items))))

    def _on_local_work(self, gen, found):
        if gen != self.scan_gen or self.running or self.scanning or self.destroyed:
            return
        errors = [f"{repo.name}：{w.error}" for _, repo, w in found if w.error]
        todo = [(iid, repo, w) for iid, repo, w in found if not w.error and w.dirty]
        if not todo:
            self._set_status("；".join(errors) or "选中的项目没有本地修改")
            return
        self._set_status("；".join(errors))
        dlg = DiscardDialog(self, todo)
        if dlg.result is None or gen != self.scan_gen:
            return
        clean = dlg.result
        self.start_pull([iid for iid, _, _ in todo],
                        lambda repo, token: discard_repo(repo, clean, token), ACT_DISCARD)

    # ---- 克隆 ----
    def clone_project(self):
        if self.running or self.scanning or not self.scan_ok:
            return
        names = {r["repo"].name for r in self.rows.values()}
        dlg = CloneDialog(self, self.scan_root, self.backend, names)
        if dlg.result is not None:
            self._start_clone(*dlg.result)

    def _start_clone(self, url, branch, name):
        if self.running or self.scanning or not self.scan_ok:
            return
        if self.checking:
            self.pending = lambda: self._start_clone(url, branch, name)
            self.check_token.cancel()
            self._set_status("正在停止状态检查，随后开始克隆…")
            return
        self.token = CancelToken()
        self.running = True
        self.btn_stop.configure(text="停止")
        self._update_controls()
        self.progress.configure(mode="indeterminate")
        self.progress.start(15)
        self.progress_var.set("")
        self.summary_var.set("")
        where = f"{self.backend.host}:" if self.backend.remote else ""
        self._set_status(f"正在克隆 {redact(url)} 到 {where}{self.backend.join(self.scan_root, name)} …")
        threading.Thread(target=self._clone_worker,
                         args=(self.scan_gen, self.backend, self.scan_root, url, branch, name,
                               self.token), daemon=True).start()

    def _clone_worker(self, gen, be, root, url, branch, name, token):
        try:
            res = clone_repo(be, root, url, branch, name, token)
        except Exception:
            res = PullResult(ST_FAIL, "内部错误（详见详情）", traceback.format_exc(), 0.0)
        self.events.put(("clone_done", gen, name, res))

    def _on_clone_done(self, gen, name, res):
        self.running = False
        self.progress.stop()
        self.progress.configure(mode="determinate")
        self.btn_stop.configure(text="停止")
        self._update_summary()
        self._update_controls()
        if self.closing:
            self._destroy()
            return
        if gen != self.scan_gen:
            return
        if res.status == ST_CLONED:
            self.after_scan = (name, res)
            self.open_dir(self.root_dir)   # 重新扫描，新项目出现在列表中并被选中
            return
        self._set_status(f"克隆 {name}：{res.status}  {res.message}".rstrip())
        self.tree.selection_set(())
        self.detail.delete("1.0", "end")
        self.detail.insert("1.0", f"克隆 {name}：{res.status}  {res.message}\n\n{res.detail}")

    # ---- 提交推送 ----
    def _row_action(self, iid):
        r = self.rows.get(iid)
        if r is None or not r["checked"] or iid == self.op_iid:
            return ""
        return sync_action(r["sync"])

    def do_action(self, iid):
        act = self._row_action(iid)
        if not act:
            return
        if self.running or self.scanning:
            self._set_status("正在执行其他操作，请稍后再试")
            return
        r = self.rows[iid]
        repo, sync = r["repo"], r["sync"]
        if act == ACT_RESOLVE:
            self.open_conflict_editor(iid)
        elif act == ACT_PUSH:
            if messagebox.askyesno(
                    APP_NAME, f"把 {repo.name} [{repo.branch}] 的 {sync.ahead} 个本地提交推送到 "
                              f"{sync.upstream}？\n\n推送前会先拉取远端；远端有新提交时自动合并，"
                              "有冲突则停下等你解决。", parent=self.root):
                self._start_op(iid, None, ())
        else:
            self._set_status(f"正在读取 {repo.name} 的改动…")
            threading.Thread(target=lambda: self.events.put(
                ("changes", iid, repo.path, list_changes(repo))), daemon=True).start()

    def _on_changes(self, iid, path, cs):
        r = self.rows.get(iid)
        if r is None or r["repo"].path != path or self.running or self.scanning:
            return
        if not cs.ok:
            self._set_status(f"读取改动失败：{cs.error}")
            return
        if not cs.changes and not cs.merging:
            self._set_status(f"{r['repo'].name} 没有需要提交的改动")
            self.start_check(False, quiet=True, only={iid})
            return
        self._set_status("")
        dlg = CommitDialog(self, r["repo"], r["sync"], cs)
        if dlg.result is not None and iid in self.rows and self.rows[iid]["repo"].path == path:
            message, paths = dlg.result
            self._start_op(iid, message, paths)

    def _start_op(self, iid, message, paths):
        if self.running or self.scanning or iid not in self.rows:
            return
        if self.checking:
            # 后台 fetch 与提交/拉取/推送同时写同一仓库会争抢锁：先停检查
            self.pending = lambda: self._start_op(iid, message, paths)
            self.check_token.cancel()
            self._set_status("正在停止状态检查，随后开始提交推送…")
            return
        r = self.rows[iid]
        r.update(status=ST_RUN, message="", detail="", seconds=None)
        self.token = CancelToken()
        self.running = True
        self.op_iid = iid
        self.btn_stop.configure(text="停止")
        self._update_controls()
        self._render_row(iid)
        self._show_detail()
        what = "推送" if message is None else "提交并推送"
        self._set_status(f"正在{what} {r['repo'].name}（先拉取合并远端，再推送）…")
        threading.Thread(target=self._op_worker, args=(iid, r["repo"], message, paths, self.token),
                         daemon=True).start()

    def _op_worker(self, iid, repo, message, paths, token):
        try:
            res = commit_push_repo(repo, message, paths, token)
        except Exception:
            res = PullResult(ST_FAIL, "内部错误（详见详情）", traceback.format_exc(), 0.0)
        self.events.put(("op_done", iid, res))

    def _on_op_done(self, iid, res):
        self.running = False
        self.op_iid = None
        self.btn_stop.configure(text="停止")
        if iid in self.rows:
            row = self.rows[iid]
            row.update(status=res.status, message=res.message, detail=res.detail, seconds=res.seconds)
            if res.status in (ST_PUSHED, ST_UPTODATE) and row["sync"] is not None:
                row["sync"].fetch_error = ""   # 拉取/推送成功说明远端可达
            self._render_row(iid)
            if iid in self.tree.selection():
                self._show_detail()
            self._set_status(f"{row['repo'].name}：{res.status}  {res.message}".rstrip())
        self._update_controls()
        if self.closing:
            self._destroy()
            return
        self.start_check(False, quiet=True, only={iid})   # 刷新该行的本地状态与按钮

    def open_conflict_editor(self, iid):
        repo = self.rows[iid]["repo"]
        if backend_of(repo).remote:
            if self._open_folder(iid):
                self._set_status("已打开 SSH 终端：在服务器上编辑冲突文件并 git add，"
                                 "再回来点「提交并推送」完成合并")
            threading.Thread(target=lambda: self.events.put(
                ("conflict_files", iid, repo.path, list_changes(repo))), daemon=True).start()
            return
        exe = find_tortoisegit()
        if exe:
            path = os.path.normpath(repo.path)
            if path.endswith("\\"):
                path += "."   # 避免 "E:\" 里的反斜杠转义掉结尾引号
            try:
                # TortoiseGit 的参数解析不认 list2cmdline 的整体加引号形式，手工拼命令行
                subprocess.Popen(f'"{exe}" /command:resolve /path:"{path}"', close_fds=True)
                self._set_status("已打开 TortoiseGit 解决冲突：双击文件编辑并标记为已解决，"
                                 "回到本窗口后点「提交并推送」完成合并")
                return
            except OSError:
                pass
        self._open_folder(iid)
        self._set_status("未找到 TortoiseGit，已打开仓库目录：请用编辑器解决冲突文件后 git add，"
                         "再回来点「提交并推送」")

    # ---- 状态检查 ----
    def _on_conflict_files(self, iid, path, cs):
        r = self.rows.get(iid)
        if r is None or r["repo"].path != path or not cs.ok:
            return
        files = [c.path for c in cs.changes if c.conflict]
        if not files:
            return
        head = f"冲突文件（共 {len(files)} 个，在 SSH 终端中编辑后 git add）：\n" + \
               "\n".join(f"  {f}" for f in files)
        r["detail"] = head + ("\n\n" + r["detail"] if r["detail"] else "")
        if iid in self.tree.selection():
            self._show_detail()

    def _jobs(self):
        try:
            return max(1, min(MAX_JOBS, int(self.jobs_var.get())))
        except ValueError:
            return DEFAULT_JOBS

    def start_check(self, fetch=True, quiet=False, only=None):
        """只检查已勾选的仓库（未勾选的不 fetch、不看状态）。
        fetch=True：先获取远端再看状态；quiet=True：完成后不改左侧状态栏；
        only：只检查其中这些行（重新勾选后补查）。返回是否已启动。"""
        if self.running or self.scanning or self.checking or self.destroyed:
            return False
        iids = [iid for iid, r in self.rows.items()
                if r["checked"] and (only is None or iid in only)]
        if not iids:
            return False
        self.checking = True
        self.check_quiet = quiet
        self.check_full = only is None
        self.check_started = time.time()
        self.check_token = CancelToken()
        self.check_gen += 1
        self._update_controls()
        self._update_sync_summary()
        self.check_iids = set(iids)
        items = [(iid, self.rows[iid]["repo"]) for iid in iids]
        threading.Thread(target=self._check_worker,
                         args=(self.check_gen, items, fetch, self._jobs(), self.check_token),
                         daemon=True).start()
        return True

    def _check_worker(self, gen, items, fetch, jobs, token):
        try:
            check_many(items, fetch, jobs, token,
                       on_result=lambda k, res: self.events.put(("check_result", gen, k, res)))
        except Exception:
            pass
        finally:
            self.events.put(("check_done", gen, fetch))

    def _abandon_check(self):
        """切换目录时丢弃进行中的检查（旧结果按代号忽略）。"""
        if self.checking:
            self.check_token.cancel()
            self.check_gen += 1
            self.checking = False
        self.pending = None

    def _on_check_result(self, iid, res):
        if iid not in self.rows or res.cancelled:
            return
        r = self.rows[iid]
        prev = r["sync"]
        # 仅本地检查（有上游却既未获取也无获取错误）不知道远端是否可达：沿用上次的获取失败，
        # 否则拉取后的本地刷新会把「远端获取失败」变成「已同步」
        if (res.ok and res.upstream and not res.fetched and not res.fetch_error
                and prev is not None and prev.fetch_error and prev.upstream == res.upstream):
            res.fetch_error = prev.fetch_error
        r["sync"] = res
        if res.ok and res.branch and res.branch != r["repo"].branch:
            r["repo"] = replace(r["repo"], branch=res.branch)  # 用户在别处切了分支
        self._render_row(iid)
        if iid in self.tree.selection():
            self._show_detail()

    def _on_check_done(self, fetch):
        self.checking = False
        self.last_check = time.monotonic()
        cancelled = self.check_token is not None and self.check_token.cancelled
        self._update_controls()
        self._update_sync_summary()
        if self.pending is not None:
            pending, self.pending = self.pending, None
            pending()
            return
        if fetch and not cancelled and self.check_full:
            # 只有全量检查才推进基准时间；补查若也推进，会把其他行判成过期而循环重查
            self.last_fetch = self.check_started
            self._schedule_auto_check()
        if not self.check_quiet and not cancelled:
            self._set_status(f"状态检查完成：{self.sync_var.get()}")
        if not cancelled:
            self._check_stale(exclude=self.check_iids)  # 检查期间新勾选的仓库

    def _stale_checked(self):
        """已勾选、但从没检查过或上次结果早于最近一次获取远端的行。"""
        return [iid for iid, r in self.rows.items() if r["checked"] and
                (r["sync"] is None or r["sync"].checked_at < self.last_fetch)]

    def _schedule_stale_check(self):
        # 防抖：连续点「全选」/勾选多行时合并成一次检查
        if self.stale_after is not None:
            self.root.after_cancel(self.stale_after)
        self.stale_after = self.root.after(600, self._check_stale)

    def _check_stale(self, exclude=()):
        self.stale_after = None
        # exclude：刚查过的行即使结果异常也不立刻重查，避免循环
        stale = [iid for iid in self._stale_checked() if iid not in exclude]
        if stale:
            # 正在检查时会在 _on_check_done 里再调用一次
            self.start_check(True, quiet=True, only=set(stale))

    def _schedule_auto_check(self, delay_ms=None):
        if self.check_after is not None:
            self.root.after_cancel(self.check_after)
            self.check_after = None
        minutes = self.cfg["check_minutes"]
        if minutes and not self.destroyed:
            self.check_after = self.root.after(delay_ms or minutes * 60_000, self._auto_check)

    def _auto_check(self):
        self.check_after = None
        if self.start_check(True, quiet=True):
            return
        busy = self.running or self.scanning or self.checking
        self._schedule_auto_check(60_000 if busy else None)  # 正忙则 1 分钟后再试

    def _on_interval(self, _e=None):
        label = self.interval_var.get()
        minutes = next((m for m, s in self.interval_labels.items() if s == label),
                       DEFAULT_CHECK_MINUTES)
        self.cfg["check_minutes"] = minutes
        save_config(self.cfg)
        self._schedule_auto_check()
        self._set_status(f"自动检查：每 {minutes} 分钟获取一次远端" if minutes else "已关闭自动检查")

    def _on_focus(self, _e=None):
        # 用户可能刚在别处提交/推送过，切回窗口时刷新本地状态（不访问网络）
        if self.rows and time.monotonic() - self.last_check > FOCUS_RECHECK_SECONDS:
            self.start_check(False, quiet=True)

    def copy_failures(self):
        blocks = []
        for iid in self.tree.get_children():
            r = self.rows[iid]
            if r["status"] not in BAD_STATUSES:
                continue
            lines = [f"{r['repo'].name} [{r['repo'].branch}]: {r['status']} - {r['message']}"]
            tail = [ln for ln in r["detail"].splitlines() if ln.strip()][-5:]
            lines += ["    " + ln for ln in tail]
            blocks.append("\n".join(lines))
        if not blocks:
            self._set_status("没有失败项")
            return
        self._to_clipboard("\n\n".join(blocks))
        self._set_status(f"已复制 {len(blocks)} 个失败项到剪贴板")

    # ---- 事件循环 ----
    def _poll(self):
        if self.destroyed:
            return
        try:
            while True:
                ev = self.events.get_nowait()
                try:
                    self._handle(ev)
                except Exception as ex:
                    self._set_status(f"界面更新出错：{type(ex).__name__}: {ex}")
        except queue.Empty:
            pass
        if not self.destroyed:
            self.root.after(100, self._poll)

    def _handle(self, ev):
        kind = ev[0]
        if kind in ("scan_done", "scan_error"):
            if ev[1] != self.scan_gen:
                if kind == "scan_done" and ev[3] is not self.backend:
                    ev[3].close()
                return
            self.scanning = False
            if kind == "scan_done":
                self._set_backend(ev[3])
                self._on_scan_done(ev[2])
            else:
                first, _, rest = ev[2].partition("\n\n")
                self._set_status(first)
                if rest:
                    self.detail.delete("1.0", "end")
                    self.detail.insert("1.0", ev[2])
            self._update_controls()
        elif kind in ("need_password", "hostkey"):
            if ev[1] != self.scan_gen:
                return
            self.scanning = False
            self._update_controls()
            self._set_status(str(ev[-1]) if kind == "need_password" else f"连接失败：{ev[5]}")
            if kind == "need_password":
                self.root.after_idle(lambda: self._on_need_password(ev[2], ev[3], ev[4]))
            else:
                self.root.after_idle(lambda: self._on_hostkey(ev[2], ev[3], ev[4], ev[5]))
        elif kind == "conflict_files":
            self._on_conflict_files(ev[1], ev[2], ev[3])
        elif kind == "start":
            if ev[1] in self.rows:
                self.rows[ev[1]]["status"] = ST_RUN
                self._render_row(ev[1])
        elif kind == "result":
            iid, res = ev[1], ev[2]
            if iid in self.rows:
                row = self.rows[iid]
                row.update(status=res.status, message=res.message,
                           detail=res.detail, seconds=res.seconds)
                if res.status in (ST_UPDATED, ST_UPTODATE) and row["sync"] is not None:
                    row["sync"].fetch_error = ""  # 拉取成功说明远端已可达
                self._render_row(iid)
                if iid in self.tree.selection():
                    self._show_detail()
            self.run_done += 1
            self._update_summary()
        elif kind == "error":
            self._set_status("执行出错，详见详情区")
            self.detail.delete("1.0", "end")
            self.detail.insert("1.0", ev[1])
        elif kind == "run_done":
            self._on_run_done()
        elif kind == "op_done":
            self._on_op_done(ev[1], ev[2])
        elif kind == "clone_done":
            self._on_clone_done(ev[1], ev[2], ev[3])
        elif kind == "local_work":
            self.root.after_idle(lambda: self._on_local_work(ev[1], ev[2]))
        elif kind == "changes":
            # 对话框是模态的（内部有事件循环），放到 after_idle 里打开，避免阻塞本次队列处理
            self.root.after_idle(lambda: self._on_changes(ev[1], ev[2], ev[3]))
        elif kind == "check_result":
            if ev[1] == self.check_gen:
                self._on_check_result(ev[2], ev[3])
        elif kind == "check_done":
            if ev[1] == self.check_gen:
                self._on_check_done(ev[2])

    def on_close(self):
        if self.running:
            if not messagebox.askyesno(APP_NAME, "正在执行 git 操作，确定停止并退出吗？", parent=self.root):
                return
            self.closing = True
            self.stop()
            self.root.after(5000, self._destroy)  # 兜底
            return
        self._destroy()

    def _destroy(self):
        if self.destroyed:
            return
        if self.check_token is not None:
            self.check_token.cancel()
        try:
            self._save_checks()
            self.cfg["width"] = int(self.root.winfo_width() / self.scale)
            self.cfg["height"] = int(self.root.winfo_height() / self.scale)
            self.cfg["ff_only"] = bool(self.ff_var.get())
            save_config(self.cfg)
        except Exception:
            pass
        self.destroyed = True
        self.backend.close()
        self.root.destroy()

    def run(self):
        self.root.mainloop()


class ServerDialog:
    """模态对话框：填写服务器与目录。result = (Server, 目录, 密码或 None)。
    密码只用于首次写入公钥，不保存、不显示。"""

    def __init__(self, app, server=None, rpath="~", note="", focus_password=False):
        self.result = None
        px = app.px
        top = self.top = tk.Toplevel(app.root)
        top.title("连接服务器")
        top.transient(app.root)
        top.resizable(False, False)
        frm = ttk.Frame(top, padding=px(12))
        frm.pack(fill="both", expand=True)
        self.vars = {}
        rows = (("ip", "IP / 主机名：", server.ip if server else ""),
                ("port", "端口：", str(server.port) if server else "22"),
                ("user", "账号：", server.user if server else ""),
                ("password", "密码：", ""),
                ("path", "服务器目录：", rpath or "~"))
        entries = {}
        for i, (key, label, value) in enumerate(rows):
            ttk.Label(frm, text=label).grid(row=i, column=0, sticky="e", pady=3)
            v = tk.StringVar(value=value)
            e = ttk.Entry(frm, textvariable=v, width=40, show="●" if key == "password" else "")
            e.grid(row=i, column=1, sticky="we", pady=3)
            self.vars[key] = v
            entries[key] = e
        self.note_var = tk.StringVar(value=note)
        ttk.Label(frm, textvariable=self.note_var, foreground="#cf222e", wraplength=px(420),
                  justify="left").grid(row=len(rows) + 1, column=0, columnspan=2, sticky="w", pady=(6, 0))
        btns = ttk.Frame(frm)
        btns.grid(row=len(rows) + 2, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(btns, text="连接", style="Primary.TButton", command=self.ok).pack(side="left", padx=6)
        ttk.Button(btns, text="取消", command=self.cancel).pack(side="left")
        top.bind("<Return>", lambda e: self.ok())
        top.bind("<Escape>", lambda e: self.cancel())
        top.protocol("WM_DELETE_WINDOW", self.cancel)
        top.grab_set()
        first = "password" if focus_password else next(
            (k for k in ("ip", "user") if not self.vars[k].get()), "password")
        entries[first].focus_set()
        top.wait_window()

    def ok(self):
        g = {k: v.get().strip() for k, v in self.vars.items()}
        try:
            ip, port, user, _ = validate(g["ip"], g["port"], g["user"], None)
            path = normalize_remote_path(g["path"])
        except SshError as e:
            self.note_var.set(str(e))
            return
        self.result = (Server(ip, port, user), path, self.vars["password"].get() or None)
        self.top.destroy()

    def cancel(self):
        self.result = None
        self.top.destroy()


class CloneDialog:
    """模态对话框：在当前目录下克隆新项目。result = (git 地址, 分支或空, 目录名) 或 None。"""

    def __init__(self, app, root, backend, existing=()):
        self.result = None
        self.existing = set(existing)
        self.root = root
        self.backend = backend
        px = app.px
        top = self.top = tk.Toplevel(app.root)
        top.title("克隆项目")
        top.transient(app.root)
        top.resizable(False, False)
        frm = ttk.Frame(top, padding=px(12))
        frm.pack(fill="both", expand=True)
        self.vars = {}
        entries = {}
        for i, (key, label) in enumerate((("url", "Git 地址："), ("branch", "分支(可空)："),
                                          ("name", "目录名："))):
            ttk.Label(frm, text=label).grid(row=i, column=0, sticky="e", pady=3)
            v = tk.StringVar()
            e = ttk.Entry(frm, textvariable=v, width=60)
            e.grid(row=i, column=1, sticky="we", pady=3)
            self.vars[key] = v
            entries[key] = e
        self.target_var = tk.StringVar()
        ttk.Label(frm, textvariable=self.target_var, foreground="#808080").grid(
            row=3, column=0, columnspan=2, sticky="w", pady=(6, 0))
        self.note_var = tk.StringVar()
        ttk.Label(frm, textvariable=self.note_var, foreground="#cf222e", wraplength=px(480),
                  justify="left").grid(row=4, column=0, columnspan=2, sticky="w", pady=(4, 0))
        btns = ttk.Frame(frm)
        btns.grid(row=5, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(btns, text="克隆", style="Primary.TButton", command=self.ok).pack(side="left", padx=6)
        ttk.Button(btns, text="取消", command=self.cancel).pack(side="left")

        self.name_edited = False
        entries["name"].bind("<Key>", lambda e: setattr(self, "name_edited", True))
        self.vars["url"].trace_add("write", self._on_url)
        self.vars["name"].trace_add("write", lambda *_: self._update_target())
        self._update_target()
        top.bind("<Return>", lambda e: self.ok())
        top.bind("<Escape>", lambda e: self.cancel())
        top.protocol("WM_DELETE_WINDOW", self.cancel)
        top.grab_set()
        entries["url"].focus_set()
        top.wait_window()

    def _on_url(self, *_):
        if not self.name_edited or not self.vars["name"].get().strip():
            self.name_edited = False
            self.vars["name"].set(clone_dir_name(self.vars["url"].get()))

    def _update_target(self):
        name = self.vars["name"].get().strip()
        host = f"{self.backend.host}:" if self.backend.remote else ""
        self.target_var.set(f"克隆到：{host}{self.backend.join(self.root, name or '…')}")

    def ok(self):
        try:
            url, branch, name = validate_clone(*(self.vars[k].get() for k in ("url", "branch", "name")))
        except ValueError as e:
            self.note_var.set(str(e))
            return
        if name in self.existing:
            self.note_var.set(f"目录已存在：{name}")
            return
        self.result = (url, branch, name)
        self.top.destroy()

    def cancel(self):
        self.result = None
        self.top.destroy()


class CommitDialog:
    """模态对话框：填写提交说明、勾选要提交的文件。result = (message, paths) 或 None。"""

    def __init__(self, app, repo, sync, cs):
        self.result = None
        self.cs = cs
        px = app.px
        top = self.top = tk.Toplevel(app.root)
        top.title(f"{ACT_COMMIT_PUSH} - {repo.name}")
        top.transient(app.root)
        top.geometry(f"{min(px(960), app.root.winfo_width())}x{min(px(700), app.root.winfo_height())}")
        top.minsize(px(740), px(420))
        frm = ttk.Frame(top, padding=px(8))
        frm.pack(fill="both", expand=True)

        up = sync.upstream if sync is not None else ""
        ttk.Label(frm, text=f"分支：{repo.branch}" + (f"  →  {up}" if up else "")).pack(anchor="w")
        if cs.merging:
            ttk.Label(frm, foreground="#8250df",
                      text="仓库处于合并中：本次提交将完成合并（冲突需已全部解决）").pack(anchor="w", pady=(4, 0))

        ttk.Label(frm, text="提交说明：").pack(anchor="w", pady=(8, 2))
        self.msg = tk.Text(frm, height=4, wrap="word", undo=True)
        self.msg.pack(fill="x")
        if cs.merge_msg:
            self.msg.insert("1.0", cs.merge_msg)

        bottom = ttk.Frame(frm)
        bottom.pack(side="bottom", fill="x", pady=(8, 0))
        self.note_var = tk.StringVar()
        ttk.Label(bottom, textvariable=self.note_var, foreground="#cf222e").pack(anchor="w")
        ttk.Button(bottom, text="取消", command=self.cancel).pack(side="right")
        ttk.Button(bottom, text=ACT_COMMIT_PUSH, style="Primary.TButton", command=self.ok).pack(side="right", padx=6)

        hdr = ttk.Frame(frm)
        hdr.pack(fill="x", pady=(8, 2))
        ttk.Label(hdr, text="提交文件").pack(side="left")
        ttk.Button(hdr, text="全不选", command=lambda: self._set_all(False)).pack(side="right")
        ttk.Button(hdr, text="全选", command=lambda: self._set_all(True)).pack(side="right", padx=4)

        lf = card_frame(frm)
        lf.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(lf, columns=("check", "kind", "path"), show="headings",
                                 selectmode="extended")
        for c, text, w, anchor in (("check", "☑", 36, "center"), ("kind", "状态", 110, "w"),
                                   ("path", "文件", 520, "w")):
            self.tree.heading(c, text=text, anchor=anchor)
            self.tree.column(c, width=px(w), anchor=anchor, stretch=(c == "path"))
        vsb = ttk.Scrollbar(lf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=auto_scroll(vsb, self.tree, side="right", fill="y"))
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.tag_configure("muted", foreground="#808080")
        self.tree.tag_configure("bad", foreground="#cf222e")

        self.checked = {}
        self.locked = set()   # 已暂存：一定会提交，不能取消
        for i, c in enumerate(cs.changes):
            iid = f"c{i}"
            self.checked[iid] = not c.untracked and not c.conflict
            if c.staged:
                self.locked.add(iid)
            self.tree.insert("", "end", iid=iid)
            self._render(iid)
        self.tree.bind("<Button-1>", self._on_click)
        self.tree.bind("<space>", self._on_space)
        top.bind("<Escape>", lambda e: self.cancel())
        top.bind("<Control-Return>", lambda e: self.ok())
        top.protocol("WM_DELETE_WINDOW", self.cancel)

        if any(c.conflict for c in cs.changes):
            self.note_var.set("仍有未解决的冲突文件，请先「编辑冲突」")
        top.grab_set()
        self.msg.focus_set()
        top.wait_window()

    def _render(self, iid):
        c = self.cs.changes[int(iid[1:])]
        tag = "bad" if c.conflict else ("muted" if not self.checked[iid] else "")
        self.tree.item(iid, values=("☑" if self.checked[iid] else "☐", c.label, c.path),
                       tags=(tag,) if tag else ())

    def _toggle(self, iids, value=None):
        for iid in iids:
            if (iid in self.checked and iid not in self.locked
                    and not self.cs.changes[int(iid[1:])].conflict):
                self.checked[iid] = (not self.checked[iid]) if value is None else value
                self._render(iid)

    def _set_all(self, value):
        self._toggle(list(self.checked), value)

    def _on_click(self, e):
        if (self.tree.identify_region(e.x, e.y) == "cell"
                and self.tree.column(self.tree.identify_column(e.x), "id") == "check"):
            iid = self.tree.identify_row(e.y)
            if iid:
                self._toggle([iid])

    def _on_space(self, e):
        self._toggle(list(self.tree.selection()))
        return "break"

    def ok(self):
        message = self.msg.get("1.0", "end").strip()
        if not message:
            self.note_var.set("请填写提交说明")
            self.msg.focus_set()
            return
        if any(c.conflict for c in self.cs.changes):
            self.note_var.set("仍有未解决的冲突文件，请先「编辑冲突」")
            return
        chosen = [self.cs.changes[int(iid[1:])] for iid, v in self.checked.items() if v]
        # 已暂存的改动一定会进入本次提交；合并中允许不选文件（只完成合并）
        staged = any(c.staged for c in self.cs.changes)
        if not chosen and not staged and not self.cs.merging:
            self.note_var.set("请至少勾选一个文件")
            return
        self.result = (message, [c.path for c in chosen if c.needs_add])
        self.top.destroy()

    def cancel(self):
        self.result = None
        self.top.destroy()


class DiscardDialog:
    """模态对话框：列出将被放弃的内容。result = 是否删除未跟踪文件，取消为 None。"""

    def __init__(self, app, todo):
        self.result = None
        px = app.px
        top = self.top = tk.Toplevel(app.root)
        top.title(f"{ACT_DISCARD} - " + (todo[0][1].name if len(todo) == 1 else f"{len(todo)} 个项目"))
        top.transient(app.root)
        top.geometry(f"{min(px(860), app.root.winfo_width())}x{min(px(560), app.root.winfo_height())}")
        top.minsize(px(600), px(320))
        frm = ttk.Frame(top, padding=px(8))
        frm.pack(fill="both", expand=True)

        bottom = ttk.Frame(frm)
        bottom.pack(side="bottom", fill="x", pady=(8, 0))
        self.clean_var = tk.BooleanVar(value=False)
        untracked = sum(c.untracked for _, _, w in todo for c in w.changes)
        if untracked:
            ttk.Checkbutton(bottom, text=f"同时删除未跟踪文件（{untracked} 项）", variable=self.clean_var,
                            command=self._render).pack(side="left")
        cancel = ttk.Button(bottom, text="取消", command=self.cancel)
        cancel.pack(side="right")
        self.btn_ok = ttk.Button(bottom, text="放弃并更新", style="Danger.TButton", command=self.ok)
        self.btn_ok.pack(side="right", padx=6)

        lf = card_frame(frm)
        lf.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(lf, columns=("repo", "kind", "item"), show="headings")
        for c, text, w in (("repo", "项目", 150), ("kind", "状态", 130), ("item", "内容", 480)):
            self.tree.heading(c, text=text, anchor="w")
            self.tree.column(c, width=px(w), anchor="w", stretch=(c == "item"))
        vsb = ttk.Scrollbar(lf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=auto_scroll(vsb, self.tree, side="right", fill="y"))
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.tag_configure("lost", foreground="#cf222e")
        self.tree.tag_configure("kept", foreground="#808080")
        self.untracked = []
        for _, repo, w in todo:
            if w.merging:
                self.tree.insert("", "end", values=(repo.name, "合并未提交", ""), tags=("lost",))
            for c in w.commits:
                self.tree.insert("", "end", values=(repo.name, "未推送提交", c), tags=("lost",))
            for c in w.changes:
                iid = self.tree.insert("", "end", values=(repo.name, c.label, c.path), tags=("lost",))
                if c.untracked:
                    self.untracked.append(iid)
        self._render()
        top.bind("<Escape>", lambda e: self.cancel())
        top.protocol("WM_DELETE_WINDOW", self.cancel)
        top.grab_set()
        cancel.focus_set()   # 默认焦点在「取消」，避免误按回车/空格
        top.wait_window()

    def _render(self):
        clean = self.clean_var.get()
        for iid in self.untracked:
            repo, _, path = self.tree.item(iid, "values")
            self.tree.item(iid, values=(repo, "未跟踪" if clean else "未跟踪（保留）", path),
                           tags=("lost" if clean else "kept",))

    def ok(self):
        self.result = bool(self.clean_var.get())
        self.top.destroy()

    def cancel(self):
        self.result = None
        self.top.destroy()


def run_gui(initial_dir=None):
    if tk is None:
        out("未找到 tkinter，无法启动图形界面；可使用 --cli 模式。")
        return 2
    App(initial_dir).run()
    return 0


# ---------------------------------------------------------------------------
# 命令行
# ---------------------------------------------------------------------------

def out(msg=""):
    s = sys.stdout
    if s is None:  # pythonw 下没有控制台
        return
    try:
        s.write(msg + "\n")
        s.flush()
    except Exception:
        pass


def setup_console():
    if os.environ.get("PYTHONIOENCODING"):
        return
    for s in (sys.stdout, sys.stderr):
        try:
            if s is not None:
                s.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass


def run_cli(argv):
    setup_console()
    p = argparse.ArgumentParser(prog="batch_git_pull.pyw --cli",
                                description="批量对目录下第一层的 git 仓库执行 git pull")
    p.add_argument("root", help="总项目文件夹，或服务器位置 ssh://账号@IP:端口/目录"
                                "（需先在界面中用密码连接过一次）")
    p.add_argument("--only", help="只拉取指定仓库，逗号分隔")
    p.add_argument("--merge", action="store_true", help="允许合并（默认仅快进 --ff-only）")
    p.add_argument("--jobs", type=int, default=DEFAULT_JOBS, help=f"并发数 1-{MAX_JOBS}")
    p.add_argument("--status", action="store_true",
                   help="不拉取，只检查状态（git fetch 后比较：待拉取/未推送/未提交）")
    ns = p.parse_args(argv)

    backend = LOCAL
    shown = ns.root
    if is_remote_location(ns.root):
        try:
            server, rpath = parse_location(ns.root)
            ssh_login(server)
        except NeedPassword:
            out("错误：该服务器尚未配置免密登录，请先在界面中点「服务器…」用密码连接一次")
            return 2
        except SshError as e:
            out(f"错误：连接失败：{e}")
            if e.raw:
                out(e.raw)
            return 2
        backend = open_ssh_backend(server)
        ns.root = rpath
    else:
        shown = os.path.abspath(ns.root)
    try:
        return _cli_main(ns, backend, shown)
    finally:
        backend.close()


def _cli_main(ns, backend, shown):
    try:
        res = scan_dir(ns.root, backend)
    except ScanError as e:
        out(f"错误：{e}")
        return 2
    repos = res.repos
    if ns.only:
        wanted = {n.strip().lower() for n in ns.only.split(",") if n.strip()}
        missing = wanted - {r.name.lower() for r in repos}
        if missing:
            out(f"警告：未找到这些仓库：{', '.join(sorted(missing))}")
        repos = [r for r in repos if r.name.lower() in wanted]
        if not repos:
            return 2
    if not repos:
        out(f"{shown} 下没有找到 git 仓库")
        return 0

    jobs = max(1, min(MAX_JOBS, ns.jobs))
    if ns.status:
        return _cli_status(shown, repos, jobs)
    ff_only = not ns.merge
    out(f"目录：{shown}  仓库：{len(repos)}  "
        f"模式：{'仅快进' if ff_only else '合并'}  并发：{jobs}")
    token = CancelToken()
    results = {}
    lock = threading.Lock()

    def on_result(repo, r):
        with lock:
            results[repo] = r
            msg = f"  {r.message}" if r.message else ""
            out(f"{r.status}\t{repo.name} [{repo.branch}]{msg}  ({r.seconds:.1f}s)")

    t0 = time.monotonic()
    t = threading.Thread(target=pull_many, args=([(r, r) for r in repos], ff_only, jobs, token),
                         kwargs={"on_result": on_result}, daemon=True)
    t.start()
    try:
        while t.is_alive():
            t.join(0.2)
    except KeyboardInterrupt:
        out("正在停止…")
        token.cancel()
        t.join()

    cnt = {}
    for r in results.values():
        cnt[r.status] = cnt.get(r.status, 0) + 1
    out("")
    out(f"汇总：已更新 {cnt.get(ST_UPDATED, 0)}，已是最新 {cnt.get(ST_UPTODATE, 0)}，"
        f"失败 {cnt.get(ST_FAIL, 0)}，超时 {cnt.get(ST_TIMEOUT, 0)}，已取消 {cnt.get(ST_CANCEL, 0)}，"
        f"用时 {time.monotonic() - t0:.1f}s")
    bad = [(repo, r) for repo, r in results.items() if r.status not in (ST_UPDATED, ST_UPTODATE)]
    for repo, r in sorted(bad, key=lambda x: x[0].name.lower()):
        out(f"\n[{r.status}] {repo.name} [{repo.branch}]: {r.message}")
        for ln in [ln for ln in r.detail.splitlines() if ln.strip()][-5:]:
            out("    " + ln)
    return 1 if bad else 0


def _cli_status(root, repos, jobs):
    """逐行打印 `状态  项目 [分支]`；有检查失败或远端获取失败时退出码 1。"""
    out(f"目录：{root}  仓库：{len(repos)}  检查状态（含 git fetch）  并发：{jobs}")
    results = {}
    check_many([(r, r) for r in repos], True, jobs, CancelToken(),
               on_result=lambda repo, info: results.__setitem__(repo, info))
    for repo in repos:
        info = results.get(repo) or SyncInfo(error="未执行")
        out(f"{sync_text(info)}\t{repo.name} [{info.branch or repo.branch}]")
        if info.error or info.fetch_error:
            out(f"    {info.error or info.fetch_error}")
    return 1 if any(i.error or i.fetch_error for i in results.values()) else 0


# ---------------------------------------------------------------------------
# 自测（本地 bare 仓库，不访问网络，不触碰用户目录）
# ---------------------------------------------------------------------------

def _rmtree(path):
    def fix(func, p, *_):
        try:
            os.chmod(p, 0o700)
            func(p)
        except Exception:
            pass
    if sys.version_info >= (3, 12):
        shutil.rmtree(path, onexc=fix)
    else:
        shutil.rmtree(path, onerror=fix)


def _git_sh():
    """Git for Windows 自带的 sh.exe（自测用它在本机模拟服务器上的 sh 会话）。"""
    if os.name != "nt":
        return shutil.which("sh")
    g = shutil.which("git")
    if not g:
        return None
    d = os.path.dirname(os.path.realpath(g))   # …\Git\cmd、…\Git\ucrt64\bin 等：向上找安装根目录
    for _ in range(3):
        d = os.path.dirname(d)
        for sub in (("usr", "bin", "sh.exe"), ("bin", "sh.exe")):
            cand = os.path.join(d, *sub)
            if os.path.isfile(cand):
                return cand
    return None


def run_selftest():
    setup_console()
    passed = 0
    failed = []

    def check(name, cond, info=""):
        nonlocal passed
        if cond:
            passed += 1
            out(f"  PASS  {name}")
        else:
            failed.append(name)
            out(f"  FAIL  {name}  {info}")

    out("== classify_error / redact ==")
    for keywords, msg in ERROR_RULES:
        for kw in keywords:
            got = classify_error(f"From somewhere\n{kw} blah\n")
            check(f"classify: {kw}", got == msg, repr(got))
    check("classify: fallback fatal", classify_error("hint: x\nfatal: something odd\nhint: y") ==
          "fatal: something odd")
    check("classify: fallback last line", classify_error("a\n  last line  \n") == "last line")
    check("classify: empty", classify_error("") == "")
    red = redact("fatal: unable to access 'https://u:p@h/x.git/' and ssh://git@h2/y")
    check("redact", "u:p" not in red and "https://***@h/x.git" in red and "git@" not in red, red)

    tmp = tempfile.mkdtemp(prefix="bgp_selftest_")
    saved = {k: os.environ.get(k) for k in ("GIT_CONFIG_GLOBAL", "GIT_CONFIG_NOSYSTEM")}
    try:
        gcfg = os.path.join(tmp, "gitconfig")
        with open(gcfg, "w", encoding="utf-8", newline="\n") as f:
            f.write("[user]\n\tname = selftest\n\temail = selftest@example.invalid\n"
                    "[init]\n\tdefaultBranch = main\n[core]\n\tautocrlf = false\n")
        os.environ["GIT_CONFIG_GLOBAL"] = gcfg
        os.environ["GIT_CONFIG_NOSYSTEM"] = "1"
        work = os.path.join(tmp, "work")
        os.makedirs(work)

        def g(cwd, *args):
            r = subprocess.run(["git", *args], cwd=cwd, stdin=subprocess.DEVNULL,
                               capture_output=True, env=git_env(),
                               creationflags=CREATE_NO_WINDOW, timeout=60)
            if r.returncode != 0:
                raise RuntimeError(f"git {' '.join(args)} 失败：{_decode(r.stderr)}")
            return _decode(r.stdout).strip()

        def write(path, content):
            with open(path, "w", encoding="utf-8", newline="\n") as f:
                f.write(content)

        def read(path):
            with open(path, encoding="utf-8") as f:
                return f.read()

        def new_remote(tag):
            bare = os.path.join(tmp, "remotes", tag + ".git")
            os.makedirs(bare)
            g(bare, "init", "-q", "--bare", "-b", "main")
            seed = os.path.join(tmp, "seeds", tag)
            os.makedirs(os.path.dirname(seed), exist_ok=True)
            g(tmp, "clone", "-q", bare, seed)
            g(seed, "checkout", "-q", "-b", "main")
            write(os.path.join(seed, "a.txt"), "a1\n")
            write(os.path.join(seed, "b.txt"), "b1\n")
            g(seed, "add", "-A")
            g(seed, "commit", "-q", "-m", "init")
            g(seed, "push", "-q", "-u", "origin", "main")
            return bare, seed

        def push_change(seed, fname, content):
            write(os.path.join(seed, fname), content)
            g(seed, "add", "-A")
            g(seed, "commit", "-q", "-m", f"change {fname}")
            g(seed, "push", "-q", "origin", "main")

        def clone(bare, name):
            dst = os.path.join(work, name)
            g(work, "clone", "-q", bare, dst)
            return dst

        def repo_of(path, name):
            return Repo(name, path, read_branch(path))

        def head(path):
            return g(path, "rev-parse", "HEAD")

        out("\n== 拉取场景 ==")
        # 已是最新
        bare, seed = new_remote("uptodate")
        p = clone(bare, "uptodate")
        r = pull_repo(repo_of(p, "uptodate"))
        check("已是最新", r.status == ST_UPTODATE, f"{r.status} {r.message}")

        # 落后远端
        bare, seed = new_remote("behind")
        p = clone(bare, "behind")
        push_change(seed, "a.txt", "a2\n")
        push_change(seed, "a.txt", "a3\n")
        r = pull_repo(repo_of(p, "behind"))
        check("落后远端 -> 已更新 +2", r.status == ST_UPDATED and "+2" in r.message,
              f"{r.status} {r.message}")

        # 脏工作区冲突
        bare, seed = new_remote("dirty_conflict")
        p = clone(bare, "dirty_conflict")
        push_change(seed, "a.txt", "remote\n")
        write(os.path.join(p, "a.txt"), "local\n")
        r = pull_repo(repo_of(p, "dirty_conflict"))
        check("脏工作区冲突 -> 失败", r.status == ST_FAIL and r.message.startswith("本地有未提交的修改"),
              f"{r.status} {r.message}")
        check("脏工作区冲突 -> 本地修改保留", read(os.path.join(p, "a.txt")) == "local\n")

        # 脏工作区不冲突
        bare, seed = new_remote("dirty_ok")
        p = clone(bare, "dirty_ok")
        push_change(seed, "a.txt", "remote\n")
        write(os.path.join(p, "b.txt"), "local b\n")
        r = pull_repo(repo_of(p, "dirty_ok"))
        check("脏工作区不冲突 -> 已更新", r.status == ST_UPDATED, f"{r.status} {r.message}")
        check("脏工作区不冲突 -> b.txt 保留", read(os.path.join(p, "b.txt")) == "local b\n")

        # 分叉
        bare, seed = new_remote("diverged")
        p = clone(bare, "diverged")
        push_change(seed, "a.txt", "remote\n")
        write(os.path.join(p, "b.txt"), "local commit\n")
        g(p, "commit", "-q", "-am", "local")
        before = head(p)
        r = pull_repo(repo_of(p, "diverged"), ff_only=True)
        check("分叉 -> 失败", r.status == ST_FAIL and "已分叉" in r.message, f"{r.status} {r.message}")
        check("分叉 -> HEAD 未变", head(p) == before)

        # 无上游
        bare, seed = new_remote("noupstream")
        p = clone(bare, "noupstream")
        g(p, "checkout", "-q", "-b", "feature")
        r = pull_repo(repo_of(p, "noupstream"))
        check("无上游 -> 失败", r.status == ST_FAIL and "未设置上游分支" in r.message,
              f"{r.status} {r.message}")

        # 游离 HEAD
        bare, seed = new_remote("detached")
        p = clone(bare, "detached")
        g(p, "checkout", "-q", "--detach")
        rp = repo_of(p, "detached")
        check("游离 HEAD -> 分支显示", rp.branch == DETACHED_LABEL, rp.branch)
        r = pull_repo(rp)
        check("游离 HEAD -> 失败", r.status == ST_FAIL and "游离 HEAD" in r.message,
              f"{r.status} {r.message}")

        # 远端不可达
        bare, seed = new_remote("unreachable")
        p = clone(bare, "unreachable")
        g(p, "remote", "set-url", "origin", "http://127.0.0.1:9/x.git")
        t0 = time.monotonic()
        r = pull_repo(repo_of(p, "unreachable"))
        el = time.monotonic() - t0
        check("远端不可达 -> 网络错误", r.status == ST_FAIL and r.message.startswith("网络错误"),
              f"{r.status} {r.message}")
        check("远端不可达 -> 30 秒内返回", el < 30, f"{el:.1f}s")

        # 特殊目录名
        bare, seed = new_remote("cjk")
        p = clone(bare, "中文 项目")
        push_change(seed, "a.txt", "remote\n")
        r = pull_repo(repo_of(p, "中文 项目"))
        check("中文与空格目录名 -> 已更新", r.status == ST_UPDATED, f"{r.status} {r.message}")

        # remote 非 origin
        bare, seed = new_remote("renamed")
        p = clone(bare, "renamed")
        g(p, "remote", "rename", "origin", "upstream")
        push_change(seed, "a.txt", "remote\n")
        r = pull_repo(repo_of(p, "renamed"))
        check("remote 非 origin -> 已更新", r.status == ST_UPDATED, f"{r.status} {r.message}")

        # 取消
        tok = CancelToken()
        tok.cancel()
        r = pull_repo(repo_of(os.path.join(work, "uptodate"), "uptodate"), True, tok)
        check("已取消的令牌 -> 已取消", r.status == ST_CANCEL, r.status)

        out("\n== 状态检查 ==")
        sp = parse_status_v2("# branch.oid abc\n# branch.head dev\n# branch.upstream origin/dev\n"
                             "# branch.ab +2 -3\n1 .M N... 100644 100644 100644 a a a.txt\n"
                             "2 R. N... 100644 100644 100644 a a R100 n.txt\to.txt\n"
                             "u UU N... 1 1 1 1 a a a c.txt\n? new.txt\n", SyncInfo())
        check("parse_status_v2", (sp.branch, sp.upstream, sp.ahead, sp.behind, sp.changed,
                                  sp.conflicts, sp.untracked, sp.upstream_gone) ==
              ("dev", "origin/dev", 2, 3, 2, 1, 1, False), str(sp))
        sp = parse_status_v2("# branch.head dev\n# branch.upstream origin/dev\n", SyncInfo())
        check("parse_status_v2: 上游已删除", sp.upstream_gone and "上游分支已删除" in sync_text(sp))
        check("sync_text: 已同步", sync_text(SyncInfo(ok=True, upstream="o/m")) == "已同步")

        swork = os.path.join(tmp, "swork")
        os.makedirs(swork)

        def sclone(bare, name):
            dst = os.path.join(swork, name)
            g(swork, "clone", "-q", bare, dst)
            return Repo(name, dst, read_branch(dst))

        bare, seed = new_remote("s_clean")
        rp = sclone(bare, "s_clean")
        s = check_repo(rp)
        check("检查: 已同步", s.ok and s.fetched and sync_text(s) == "已同步", sync_text(s))

        bare, seed = new_remote("s_behind")
        rp = sclone(bare, "s_behind")
        push_change(seed, "a.txt", "a2\n")
        push_change(seed, "a.txt", "a3\n")
        before = head(rp.path)
        s = check_repo(rp, fetch=False)
        check("检查(不获取远端): 看不到远端新提交", s.ok and s.behind == 0 and not s.fetched, sync_text(s))
        s = check_repo(rp)
        check("检查: 待拉取 2", s.behind == 2 and "待拉取 2" in sync_text(s), sync_text(s))
        check("检查: fetch 不改 HEAD 与工作区",
              head(rp.path) == before and read(os.path.join(rp.path, "a.txt")) == "a1\n")

        bare, seed = new_remote("s_local")
        rp = sclone(bare, "s_local")
        write(os.path.join(rp.path, "b.txt"), "local commit\n")
        g(rp.path, "commit", "-q", "-am", "local")
        write(os.path.join(rp.path, "a.txt"), "dirty\n")
        write(os.path.join(rp.path, "c.txt"), "new\n")
        push_change(seed, "b.txt", "remote\n")
        s = check_repo(rp)
        check("检查: 分叉+脏工作区", (s.ahead, s.behind, s.changed, s.untracked) == (1, 1, 1, 1),
              sync_text(s))
        check("检查: 文案", sync_text(s) == "待拉取 1 · 未推送 1 · 未提交 1 · 未跟踪 1", sync_text(s))
        check("检查: 未产生 index.lock",
              not os.path.exists(os.path.join(rp.path, ".git", "index.lock")))

        bare, seed = new_remote("s_noup")
        rp = sclone(bare, "s_noup")
        g(rp.path, "checkout", "-q", "-b", "feature")
        s = check_repo(rp)
        check("检查: 无上游 -> 不 fetch", s.ok and not s.fetched and "无上游分支" in sync_text(s),
              sync_text(s))

        bare, seed = new_remote("s_detached")
        rp = sclone(bare, "s_detached")
        g(rp.path, "checkout", "-q", "--detach")
        s = check_repo(rp)
        check("检查: 游离 HEAD", s.detached and "游离 HEAD" in sync_text(s), sync_text(s))

        bare, seed = new_remote("s_unreach")
        rp = sclone(bare, "s_unreach")
        write(os.path.join(rp.path, "a.txt"), "dirty\n")
        g(rp.path, "remote", "set-url", "origin", "http://127.0.0.1:9/x.git")
        t0 = time.monotonic()
        s = check_repo(rp)
        el = time.monotonic() - t0
        check("检查: 远端不可达仍给出本地状态",
              s.ok and s.fetch_error.startswith("网络错误") and s.changed == 1
              and sync_text(s).startswith("远端获取失败"), f"{sync_text(s)} {s.fetch_error}")
        check("检查: 远端不可达 30 秒内返回", el < 30, f"{el:.1f}s")

        tok = CancelToken()
        tok.cancel()
        s = check_repo(Repo("s_clean", os.path.join(swork, "s_clean"), "main"), True, tok)
        check("检查: 已取消的令牌", s.cancelled)

        rc = run_cli([swork, "--status", "--only", "s_clean,s_behind"])
        check("CLI --status 正常 -> 退出码 0", rc == 0, str(rc))
        rc = run_cli([swork, "--status", "--only", "s_unreach"])
        check("CLI --status 获取失败 -> 退出码 1", rc == 1, str(rc))

        out("\n== 提交并推送 ==")
        ch = parse_changes_z("1 .M N... 100644 100644 100644 a a a b.txt\0"
                             "2 R. N... 100644 100644 100644 a a R100 新 名.txt\0old.txt\0"
                             "u UU N... 1 1 1 1 a a a c.txt\0? 目录/\0")
        check("parse_changes_z",
              [(c.path, c.staged, c.needs_add, c.untracked, c.conflict) for c in ch] ==
              [("a b.txt", False, True, False, False), ("新 名.txt", True, False, False, False),
               ("c.txt", False, True, False, True), ("目录/", False, True, True, False)], str(ch))
        check("sync_action", (sync_action(SyncInfo(ok=True, upstream="o/m", changed=1)),
                              sync_action(SyncInfo(ok=True, upstream="o/m", untracked=1)),
                              sync_action(SyncInfo(ok=True, upstream="o/m", ahead=2)),
                              sync_action(SyncInfo(ok=True, upstream="o/m", conflicts=1)),
                              sync_action(SyncInfo(ok=True, upstream="o/m", merging=True)),
                              sync_action(SyncInfo(ok=True, upstream="o/m", behind=3)),
                              sync_action(SyncInfo(ok=True, changed=1))) ==
              (ACT_COMMIT_PUSH, ACT_COMMIT_PUSH, ACT_PUSH, ACT_RESOLVE, ACT_COMMIT_PUSH, "", ""))

        cwork = os.path.join(tmp, "cwork")
        os.makedirs(cwork)

        def cclone(bare, name):
            dst = os.path.join(cwork, name)
            g(cwork, "clone", "-q", bare, dst)
            return Repo(name, dst, read_branch(dst))

        def remote_log(bare):
            return g(bare, "log", "--format=%s", "main")

        # 远端无新提交：只提交勾选的文件，未勾选的改动保留
        bare, seed = new_remote("c_simple")
        rp = cclone(bare, "c_simple")
        write(os.path.join(rp.path, "a.txt"), "local a\n")
        write(os.path.join(rp.path, "b.txt"), "local b\n")
        os.makedirs(os.path.join(rp.path, "新 目录"))
        write(os.path.join(rp.path, "新 目录", "n.txt"), "n\n")
        s = check_repo(rp, fetch=False)
        check("提交推送: 有改动 -> 显示提交并推送", sync_action(s) == ACT_COMMIT_PUSH, sync_action(s))
        cs = list_changes(rp)
        paths = sorted(c.path for c in cs.changes)
        check("提交推送: list_changes", paths == ["a.txt", "b.txt", "新 目录/"], str(paths))
        r = commit_push_repo(rp, "提交 a 和新目录\n\n#123 正文", ["a.txt", "新 目录/"])
        check("提交推送: 已推送", r.status == ST_PUSHED and "已推送 1" in r.message,
              f"{r.status} {r.message}")
        check("提交推送: 远端收到中文说明（含 # 行）",
              g(bare, "log", "-1", "--format=%B", "main").strip() == "提交 a 和新目录\n\n#123 正文",
              g(bare, "log", "-1", "--format=%B", "main"))
        s = check_repo(rp, fetch=False)
        check("提交推送: 未勾选的 b.txt 仍未提交", s.changed == 1 and s.ahead == 0
              and read(os.path.join(rp.path, "b.txt")) == "local b\n", sync_text(s))

        # 远端有新提交、不冲突：提交 → 合并 → 推送
        bare, seed = new_remote("c_merge")
        rp = cclone(bare, "c_merge")
        push_change(seed, "b.txt", "remote b\n")
        write(os.path.join(rp.path, "a.txt"), "local a\n")
        r = commit_push_repo(rp, "local a", ["a.txt"])
        check("提交推送: 远端有新提交 -> 合并后推送",
              r.status == ST_PUSHED and "合并" in r.message, f"{r.status} {r.message}")
        s = check_repo(rp)
        check("提交推送: 合并后已同步", sync_text(s) == "已同步" and
              read(os.path.join(rp.path, "b.txt")) == "remote b\n", sync_text(s))
        check("提交推送: 远端含本地提交", "local a" in remote_log(bare), remote_log(bare))

        # 冲突：停在合并中 → 显示编辑冲突 → 解决后再提交推送
        bare, seed = new_remote("c_conflict")
        rp = cclone(bare, "c_conflict")
        push_change(seed, "a.txt", "remote\n")
        write(os.path.join(rp.path, "a.txt"), "local\n")
        r = commit_push_repo(rp, "local change", ["a.txt"])
        check("冲突: 状态=有冲突", r.status == ST_CONFLICT and "编辑冲突" in r.message,
              f"{r.status} {r.message}")
        s = check_repo(rp, fetch=False)
        check("冲突: 显示编辑冲突", s.conflicts == 1 and s.merging and sync_action(s) == ACT_RESOLVE,
              f"{sync_text(s)} {sync_action(s)}")
        check("冲突: 远端未被推送", "local change" not in remote_log(bare))
        write(os.path.join(rp.path, "a.txt"), "resolved\n")
        g(rp.path, "add", "a.txt")
        s = check_repo(rp, fetch=False)
        check("冲突解决后: 显示提交并推送", sync_action(s) == ACT_COMMIT_PUSH and "合并未提交" in sync_text(s),
              f"{sync_text(s)} {sync_action(s)}")
        cs = list_changes(rp)
        check("冲突解决后: 预填合并说明", cs.merging and cs.merge_msg.startswith("Merge")
              and "#" not in cs.merge_msg, repr(cs.merge_msg))
        r = commit_push_repo(rp, cs.merge_msg, [])
        check("冲突解决后: 完成合并并推送", r.status == ST_PUSHED, f"{r.status} {r.message}")
        check("冲突解决后: 远端内容", g(bare, "show", "main:a.txt") == "resolved")

        # 只推送：已提交未推送
        bare, seed = new_remote("c_push")
        rp = cclone(bare, "c_push")
        write(os.path.join(rp.path, "a.txt"), "x\n")
        g(rp.path, "commit", "-q", "-am", "local only")
        s = check_repo(rp, fetch=False)
        check("推送: 显示推送", sync_action(s) == ACT_PUSH, sync_action(s))
        r = commit_push_repo(rp)
        check("推送: 已推送", r.status == ST_PUSHED and "local only" in remote_log(bare),
              f"{r.status} {r.message}")

        # 无上游：不提交、直接失败
        bare, seed = new_remote("c_noup")
        rp = cclone(bare, "c_noup")
        g(rp.path, "checkout", "-q", "-b", "feature")
        write(os.path.join(rp.path, "a.txt"), "x\n")
        before = head(rp.path)
        r = commit_push_repo(rp, "x", ["a.txt"])
        check("提交推送: 无上游 -> 失败且未提交", r.status == ST_FAIL and head(rp.path) == before,
              f"{r.status} {r.message}")

        out("\n== 放弃本地修改 ==")
        bare, seed = new_remote("d_all")
        rp = cclone(bare, "d_all")
        write(os.path.join(seed, ".gitignore"), "*.log\n")
        push_change(seed, "a.txt", "remote\n")
        write(os.path.join(rp.path, "b.txt"), "committed\n")
        g(rp.path, "commit", "-q", "-am", "local only")
        write(os.path.join(rp.path, "a.txt"), "local\n")
        write(os.path.join(rp.path, "staged.txt"), "s\n")
        g(rp.path, "add", "staged.txt")
        write(os.path.join(rp.path, "new.txt"), "n\n")
        write(os.path.join(rp.path, "x.log"), "log\n")
        w = list_local_work(rp)
        check("放弃: 清单含提交与改动", len(w.commits) == 1 and "local only" in w.commits[0]
              and {"a.txt", "staged.txt", "new.txt"} <= {c.path for c in w.changes}, str(w))
        old = g(rp.path, "rev-parse", "--short", "HEAD")
        r = discard_repo(rp)
        check("放弃: 与远端一致", r.status == ST_UPDATED and old in r.message
              and head(rp.path) == head(seed) and read(os.path.join(rp.path, "a.txt")) == "remote\n"
              and read(os.path.join(rp.path, "b.txt")) == "b1\n"
              and not os.path.exists(os.path.join(rp.path, "staged.txt")), f"{r.status} {r.message}")
        check("放弃: 默认保留未跟踪文件", os.path.exists(os.path.join(rp.path, "new.txt")))
        r = discard_repo(rp, True)
        check("放弃: 勾选后删除未跟踪、保留被忽略文件", r.status == ST_UPDATED
              and not os.path.exists(os.path.join(rp.path, "new.txt"))
              and os.path.exists(os.path.join(rp.path, "x.log")), f"{r.status} {r.message}")
        check("放弃: 之后已同步", sync_text(check_repo(rp)) == "已同步" and not list_local_work(rp).dirty)

        push_change(seed, "same.txt", "remote\n")
        write(os.path.join(rp.path, "same.txt"), "mine\n")
        r = discard_repo(rp)
        check("放弃: 同名未跟踪文件不被覆盖", r.status == ST_FAIL and "同名" in r.message
              and read(os.path.join(rp.path, "same.txt")) == "mine\n", f"{r.status} {r.message}")
        r = discard_repo(rp, True)
        check("放弃: 删除未跟踪后可更新", r.status == ST_UPDATED
              and read(os.path.join(rp.path, "same.txt")) == "remote\n", f"{r.status} {r.message}")

        push_change(seed, "a.txt", "remote 2\n")
        write(os.path.join(rp.path, "a.txt"), "local 2\n")
        commit_push_repo(rp, "conflict", ["a.txt"])
        check("放弃: 前置为冲突状态", check_repo(rp, fetch=False).conflicts == 1)
        r = discard_repo(rp)
        s = check_repo(rp, fetch=False)
        check("放弃: 冲突中可还原", r.status == ST_UPDATED and sync_text(s) == "已同步",
              f"{r.status} {r.message} {sync_text(s)}")

        write(os.path.join(rp.path, "a.txt"), "keep me\n")
        g(rp.path, "remote", "set-url", "origin", os.path.join(tmp, "missing.git"))
        r = discard_repo(rp, True)
        check("放弃: 获取远端失败 -> 本地不动", r.status == ST_FAIL
              and read(os.path.join(rp.path, "a.txt")) == "keep me\n", f"{r.status} {r.message}")
        g(rp.path, "checkout", "-q", "-b", "feature")
        r = discard_repo(rp)
        check("放弃: 无上游 -> 本地不动", r.status == ST_FAIL and r.message == MSG_NO_UPSTREAM
              and read(os.path.join(rp.path, "a.txt")) == "keep me\n", f"{r.status} {r.message}")

        out("\n== 扫描 ==")
        os.makedirs(os.path.join(work, "plain"))
        write(os.path.join(work, "readme.txt"), "x")
        res = scan_dir(work)
        names = {x.name for x in res.repos}
        expected = {"uptodate", "behind", "dirty_conflict", "dirty_ok", "diverged", "noupstream",
                    "detached", "unreachable", "中文 项目", "renamed"}
        check("扫描 -> 只列出仓库", names == expected, str(names ^ expected))
        check("扫描 -> 非 git 目录不在列表", "plain" not in names)
        check("扫描 -> 忽略计数", res.ignored == 1, str(res.ignored))
        check("扫描 -> 读取分支", {x.name: x.branch for x in res.repos}["noupstream"] == "feature")
        empty = os.path.join(tmp, "empty")
        os.makedirs(empty)
        check("空的总目录 -> 空列表", scan_repos(empty) == [])
        res2 = scan_dir(os.path.join(work, "behind"))
        check("目录自身是仓库 -> 列为第一项",
              res2.root_is_repo and len(res2.repos) == 1 and res2.repos[0].name.endswith("(根目录)"))
        try:
            scan_dir(os.path.join(tmp, "not_exist"))
            check("不存在的目录 -> ScanError", False)
        except ScanError:
            check("不存在的目录 -> ScanError", True)

        check("扫描 -> 返回绝对根目录", res.root == os.path.abspath(work), res.root)

        out("\n== 克隆 ==")
        for u, want in (("https://h/group/proj.git", "proj"), ("git@h:group/proj.git", "proj"),
                        ("https://h/group/proj/", "proj"), ("C:\\src\\demo.git", "demo"),
                        ("", ""), ("https://h/-x.git", "")):
            check(f"clone_dir_name: {u!r}", clone_dir_name(u) == want, clone_dir_name(u))
        for args, ok in ((("https://h/a.git", "", ""), True), (("https://h/a.git", "feat/x", "b"), True),
                         (("", "", "a"), False), (("-uhttps://h/a.git", "", "a"), False),
                         (("https://h/a b.git", "", "a"), False), (("https://h/a.git", "-x", ""), False),
                         (("https://h/a.git", "a..b", ""), False), (("https://h/a.git", "a b", ""), False),
                         (("https://h/a.git", "", "../a"), False), (("https://h/a.git", "", "a/b"), False),
                         (("https://h/a.git", "", ".."), False), (("https://h/a.git", "", "-a"), False)):
            try:
                validate_clone(*args)
                got = True
            except ValueError:
                got = False
            check(f"validate_clone: {args}", got == ok)
        rd = GitOutput(["git", "clone", "--", "https://u:tok@h/x.git", "x"], 0, "", "", False, 1).render()
        check("克隆命令行脱敏", "tok" not in rd and "***@h" in rd, rd)
        c_bare, c_seed = new_remote("c_src")
        g(c_seed, "checkout", "-q", "-b", "dev")
        g(c_seed, "push", "-q", "origin", "dev")
        clwork = os.path.join(tmp, "clone_work")
        os.makedirs(clwork)
        r = clone_repo(LOCAL, clwork, c_bare)
        check("克隆: 默认分支", r.status == ST_CLONED and read_branch(os.path.join(clwork, "c_src")) == "main",
              f"{r.status} {r.message}")
        r = clone_repo(LOCAL, clwork, c_bare, "dev", "c_dev")
        check("克隆: 指定分支与目录名", r.status == ST_CLONED and
              read_branch(os.path.join(clwork, "c_dev")) == "dev" and "dev" in r.message,
              f"{r.status} {r.message}")
        r = clone_repo(LOCAL, clwork, c_bare)
        check("克隆: 目录已存在 -> 失败", r.status == ST_FAIL and "已存在" in r.message, r.message)
        r = clone_repo(LOCAL, clwork, c_bare, "nope", "c_nope")
        check("克隆: 分支不存在 -> 失败", r.status == ST_FAIL and r.message == "远端不存在该分支" and
              not os.path.exists(os.path.join(clwork, "c_nope")), f"{r.message} {r.detail}")
        r = clone_repo(LOCAL, clwork, os.path.join(tmp, "nothing.git"), "", "c_bad")
        check("克隆: 地址错误 -> 失败", r.status == ST_FAIL and r.message, r.message)
        tk_ = CancelToken()
        tk_.cancel()
        r = clone_repo(LOCAL, clwork, c_bare, "", "c_cancel", tk_)
        check("克隆: 已取消", r.status == ST_CANCEL and not os.path.exists(os.path.join(clwork, "c_cancel")))
        check("克隆后扫描可见", {x.name for x in scan_dir(clwork).repos} == {"c_src", "c_dev"})

        out("\n== 目录列表 ==")
        dl = normalize_dirs(["ssh://a@1.2.3.4:22/~/p", " ssh://a@1.2.3.4:22/~/p ", "", 3, work, work])
        check("normalize_dirs: 去重去空", dl == ["ssh://a@1.2.3.4:22/~/p", work], repr(dl))
        check("dir_label: 服务器 22 端口", dir_label("ssh://a@1.2.3.4:22/~/projects/wrcl") ==
              ("wrcl", "1.2.3.4"), repr(dir_label("ssh://a@1.2.3.4:22/~/projects/wrcl")))
        check("dir_label: 服务器其他端口", dir_label("ssh://a@1.2.3.4:2222/srv/x") == ("x", "1.2.3.4:2222"))
        check("dir_label: 本机", dir_label(work) == (os.path.basename(work), "本机"))

        out("\n== CLI ==")
        rc = run_cli([work, "--only", "uptodate,behind", "--jobs", "2"])
        check("CLI 全部成功 -> 退出码 0", rc == 0, str(rc))
        rc = run_cli([work, "--only", "noupstream"])
        check("CLI 有失败 -> 退出码 1", rc == 1, str(rc))

        out("\n== 服务器位置 ==")
        sv, sp = parse_location("ssh://root@10.0.0.5:2222/srv/app/")
        check("解析位置", (sv, sp) == (Server("10.0.0.5", 2222, "root"), "/srv/app"), f"{sv} {sp}")
        sv, sp = parse_location("ssh://dev@host.example:22/~/projects")
        check("解析位置: ~ 相对家目录", sp == "~/projects" and sv.port == 22, sp)
        check("解析位置: 缺省端口与目录", parse_location("ssh://a@1.2.3.4") ==
              (Server("1.2.3.4", 22, "a"), "~"))
        check("格式化往返", parse_location(format_location(sv, sp)) == (sv, sp), format_location(sv, sp))
        check("本地路径不是服务器位置", parse_location(r"E:\x") is None and not is_remote_location("E:/x"))
        for bad in ("ssh://1.2.3.4/x", "ssh://a@1.2.3.4:99999/x", "ssh://a@1.2.3.4:22/x\ny"):
            try:
                parse_location(bad)
                check(f"非法位置 -> SshError: {bad!r}", False)
            except SshError:
                check(f"非法位置 -> SshError: {bad!r}", True)
        try:
            normalize_remote_path("srv/app")
            check("相对路径 -> SshError", False)
        except SshError:
            check("相对路径 -> SshError", True)
        check("location_name", location_name("ssh://a@1.2.3.4:22/srv/app") == "app@1.2.3.4")
        check("remote_path_arg", remote_path_arg("~") == '"$HOME"' and
              remote_path_arg("~/a b") == '"$HOME"/\'a b\'' and remote_path_arg("/x'y") == "'/x'\"'\"'y'",
              remote_path_arg("/x'y"))
        # 与 SshKeyManage 共享的服务器记录：同一 IP 多端口各存一条，旧版按 IP 为键的记录可迁移
        global ssh_dir
        real_ssh_dir = ssh_dir
        ssh_dir = lambda: os.path.join(tmp, "kmssh")  # noqa: E731
        try:
            kmp = os.path.join(tmp, "km", "hosts.json")
            os.makedirs(os.path.dirname(kmp))
            with open(kmp, "w", encoding="utf-8") as f:
                json.dump({"hosts": {"10.9.9.9": {"ip": "10.9.9.9", "port": 2222, "user": "admin",
                                                  "alias": "10.9.9.9", "deployed": True}}}, f)
            km_record_ok(Server("10.9.9.9", 2224, "admin"), kmp)
            with open(kmp, encoding="utf-8") as f:
                kh = json.load(f)["hosts"]
            check("服务器记录：同 IP 多端口", sorted(kh) == ["10.9.9.9:2222", "10.9.9.9:2224"] and
                  kh["10.9.9.9:2224"]["alias"] == "10.9.9.9-2224", str(kh))
            with open(ssh_config_path(), encoding="utf-8") as f:
                kc = f.read()
            check("ssh config：同 IP 多端口只用别名", "Host 10.9.9.9\n" in kc and "Host 10.9.9.9-2224\n" in kc
                  and "Port 2224" in kc, kc)
            with open(kmp, encoding="utf-8") as f:
                kd = json.load(f)
            kd["hosts"]["10.9.9.9:2224"]["legacy"] = True
            with open(kmp, "w", encoding="utf-8") as f:
                json.dump(kd, f)
            km_record_ok(Server("10.9.9.9", 2224, "admin"), kmp)
            with open(ssh_config_path(), encoding="utf-8") as f:
                kc = f.read()
            check("兼容旧服务器：只影响勾选的记录", km_legacy(Server("10.9.9.9", 2224, "admin"), kmp)
                  and not km_legacy(Server("10.9.9.9", 2222, "admin"), kmp)
                  and kc.count("HostKeyAlgorithms +ssh-rsa") == 1 and kc.count(LEGACY_KEY_NAME) == 1, kc)
        finally:
            ssh_dir = real_ssh_dir
        try:
            argv = ssh_session_argv(Server("1.2.3.4", 22, "u"))
            check("会话命令行不含密码、只用密钥", "BatchMode=yes" in " ".join(argv) and
                  not any("pass" in a.lower() and "=yes" in a.lower() for a in argv), str(argv))
        except SshError:
            out("  SKIP  未安装 OpenSSH 客户端")
        check("classify: SSH 中断优先", classify_error("fatal: x\nSSH 连接中断") == "SSH 连接中断")

        out("\n== 远程后端（本机 sh 模拟服务器会话）==")
        sh_exe = _git_sh()
        if not sh_exe:
            out("  SKIP  未找到 Git 自带的 sh.exe")
        else:
            rtmp = os.path.join(tmp, "rtmp")
            os.makedirs(rtmp)
            senv = dict(os.environ, TMPDIR=rtmp.replace("\\", "/"))
            if os.name == "nt":
                # 直接启动 Git for Windows 的 sh 时不会加载登录环境。
                senv["PATH"] = os.path.dirname(sh_exe) + os.pathsep + senv.get("PATH", "")
            be = ShellBackend([sh_exe], "selftest@local", 4, env=senv)
            try:
                rc, o, e, to = be.sh("printf abc; printf err >&2", 30)
                check("会话: 无结尾换行的输出", (rc, o, e, to) == (0, b"abc", b"err", False), repr((rc, o, e)))
                rc, o, e, to = be.sh("printf 'a\\000b'; exit_code() { return 7; }; exit_code", 30)
                check("会话: 输出含 NUL、退出码", rc == 7 and o == b"a\0b", repr((rc, o)))
                rc, o, e, to = be.sh("cat; echo done", 30)
                check("会话: 命令读不到 stdin", rc == 0 and o == b"done\n", repr(o))
                rc, o, e, to = be.sh("sleep 5", 1)
                check("会话: 超时", rc == -1 and to, repr((rc, to)))
                rc, o, e, to = be.sh("echo ok", 30)
                check("会话: 超时后自动新建会话", rc == 0 and o == b"ok\n", repr((rc, o, e)))
                tok = CancelToken()
                tok.cancel()
                r = be.run_git(rtmp, ["status"], 30, tok)
                check("会话: 已取消的令牌不执行", r.rc == -1, str(r.rc))

                d, fs = be.make_temp({"x": b"\0\xe4\xb8\xad'\"\\$`\n"})
                check("临时文件: 字节原样写入", fs["x"].startswith(d) and
                      be.sh("od -An -tx1 " + shlex.quote(fs["x"]), 30)[1].split() ==
                      [b"00", b"e4", b"b8", b"ad", b"27", b"22", b"5c", b"24", b"60", b"0a"])
                be.remove_temp(d)
                check("临时文件: 已删除", not be.exists(d))
                keep = rtmp.replace("\\", "/")
                be.remove_temp(keep)
                check("临时文件: 不删非本工具建的目录", os.path.isdir(rtmp))

                rwork = os.path.join(tmp, "rwork")
                os.makedirs(os.path.join(rwork, "plain"))

                def rclone(tag, name):
                    bare, seed = new_remote(tag)
                    g(rwork, "clone", "-q", bare, os.path.join(rwork, name))
                    return bare, seed

                b_up, _ = rclone("r_up", "r_up")
                b_bh, s_bh = rclone("r_behind", "r_behind")
                push_change(s_bh, "a.txt", "a2\n")
                b_cn, s_cn = rclone("r_cn", "中文 项目")
                b_cf, s_cf = rclone("r_conflict", "r_conflict")

                try:
                    be.scan(rwork.replace("\\", "/") + "/not_exist")
                    check("远程扫描: 目录不存在 -> ScanError", False)
                except ScanError as e:
                    check("远程扫描: 目录不存在 -> ScanError", "不存在" in str(e), str(e))
                res = be.scan(rwork.replace("\\", "/"))
                rr = {x.name: x for x in res.repos}
                check("远程扫描: 仓库与分支", sorted(rr) == sorted(["r_up", "r_behind", "中文 项目",
                                                                "r_conflict"]) and
                      all(x.branch == "main" and x.backend is be for x in res.repos) and res.ignored == 1,
                      f"{sorted(rr)} {[x.branch for x in res.repos]} {res.ignored}")

                r = pull_repo(rr["r_up"])
                check("远程: 已是最新", r.status == ST_UPTODATE, f"{r.status} {r.message}")
                r = pull_repo(rr["r_behind"])
                check("远程: 拉取 +1", r.status == ST_UPDATED and "+1" in r.message,
                      f"{r.status} {r.message}")
                r = pull_repo(rr["r_up"], True, tok)
                check("远程: 已取消", r.status == ST_CANCEL, r.status)

                cn = os.path.join(rwork, "中文 项目")
                os.makedirs(os.path.join(cn, "新 目录"))
                write(os.path.join(cn, "新 目录", "n.txt"), "n\n")
                write(os.path.join(cn, "b.txt"), "local b\n")
                s = check_repo(rr["中文 项目"], fetch=True)
                check("远程: 检查到改动", sync_action(s) == ACT_COMMIT_PUSH, sync_text(s))
                cs = list_changes(rr["中文 项目"])
                check("远程: list_changes", sorted(c.path for c in cs.changes) == ["b.txt", "新 目录/"],
                      str([c.path for c in cs.changes]))
                r = commit_push_repo(rr["中文 项目"], "远程提交 '引号' $HOME `x`\n\n#1 正文", ["新 目录/"])
                check("远程: 提交并推送", r.status == ST_PUSHED, f"{r.status} {r.message}")
                check("远程: 提交说明原样",
                      g(b_cn, "log", "-1", "--format=%B", "main").strip() ==
                      "远程提交 '引号' $HOME `x`\n\n#1 正文", g(b_cn, "log", "-1", "--format=%B", "main"))
                check("远程: 未勾选的文件未提交", check_repo(rr["中文 项目"], fetch=False).changed == 1)
                check("远程: 临时目录已清理", os.listdir(rtmp) == [], str(os.listdir(rtmp)))

                cf = os.path.join(rwork, "r_conflict")
                push_change(s_cf, "a.txt", "remote\n")
                write(os.path.join(cf, "a.txt"), "local\n")
                r = commit_push_repo(rr["r_conflict"], "local change", ["a.txt"])
                check("远程: 冲突", r.status == ST_CONFLICT, f"{r.status} {r.message}")
                s = check_repo(rr["r_conflict"], fetch=False)
                check("远程: 合并中 -> 编辑冲突", s.merging and sync_action(s) == ACT_RESOLVE, sync_text(s))
                r = pull_repo(rr["r_conflict"])
                check("远程: 合并中拒绝拉取", r.status == ST_FAIL and r.message == MSG_MERGE_PENDING,
                      r.message)
                write(os.path.join(cf, "a.txt"), "resolved\n")
                g(cf, "add", "a.txt")
                cs = list_changes(rr["r_conflict"])
                check("远程: 读取合并说明", cs.merging and cs.merge_msg.startswith("Merge"), repr(cs.merge_msg))
                r = commit_push_repo(rr["r_conflict"], cs.merge_msg, [])
                check("远程: 解决后推送", r.status == ST_PUSHED and
                      g(b_cf, "show", "main:a.txt") == "resolved", f"{r.status} {r.message}")

                write(os.path.join(cf, "a.txt"), "local\n")
                write(os.path.join(cf, "新 文件.txt"), "n\n")
                r = discard_repo(rr["r_conflict"], True)
                check("远程: 放弃本地修改", r.status == ST_UPDATED and
                      sync_text(check_repo(rr["r_conflict"], fetch=False)) == "已同步",
                      f"{r.status} {r.message}")

                ns = argparse.Namespace(root=rwork.replace("\\", "/"), only="r_up,r_behind",
                                        merge=False, jobs=2, status=False)
                check("远程 CLI 拉取 -> 退出码 0", _cli_main(ns, be, "ssh://selftest") == 0)

                # 模拟服务器的 pwd 是 MSYS 路径，仅在本地断言时转换。
                local_root = res.root
                if os.name == "nt" and local_root:
                    local_root = subprocess.check_output(
                        [sh_exe, "-c", 'cygpath -w "$1"', "sh", local_root],
                        env=senv, timeout=10, encoding="utf-8").strip()
                check("远程扫描: 返回 pwd 根目录", local_root and os.path.samefile(local_root, rwork), res.root)
                r = clone_repo(be, res.root, b_up.replace("\\", "/"), "", "r_cloned")
                check("远程: 克隆", r.status == ST_CLONED and
                      read_branch(os.path.join(rwork, "r_cloned")) == "main", f"{r.status} {r.message}")
                r = clone_repo(be, res.root, b_up.replace("\\", "/"), "", "r_cloned")
                check("远程: 克隆目录已存在 -> 失败", r.status == ST_FAIL and "已存在" in r.message, r.message)
            finally:
                be.close()
            try:
                be.sh("echo x", 5)
                check("关闭后 -> BackendError", False)
            except BackendError:
                check("关闭后 -> BackendError", True)
            dead = ShellBackend([sh_exe, "-c", "echo boom >&2; exit 1"], "x", 1, env=senv)
            r = dead.run_git(rtmp, ["status"], 10)
            check("会话启动失败 -> 错误可读", r.rc == 255 and "boom" in r.err, r.err)
            dead.close()
    except Exception:
        failed.append("自测异常")
        out(traceback.format_exc())
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        _rmtree(tmp)

    out(f"\n结果：通过 {passed}，失败 {len(failed)}")
    for n in failed:
        out(f"  - {n}")
    return 0 if not failed else 1


# ---------------------------------------------------------------------------
# 入口
# ---------------------------------------------------------------------------

def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "--selftest":
        return run_selftest()
    if argv and argv[0] == "--cli":
        return run_cli(argv[1:])
    if argv and argv[0] in ("-h", "--help"):
        setup_console()
        out(__doc__.strip())
        return 0
    return run_gui(argv[0] if argv else None)


if __name__ == "__main__":
    sys.exit(main())
