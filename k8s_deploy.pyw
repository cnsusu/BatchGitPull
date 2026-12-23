#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
K8sDeploy —— 通过 Rancher API Key 把一个目录里的 k8s yaml 清单部署到集群（Windows 图形界面）。

用法：
  双击运行（GUI）  k8s_deploy.pyw [清单目录]
  自测             python k8s_deploy.pyw --selftest

功能：
  * 环境：Rancher 地址 + API 密钥（Access Key + Secret Key）+ 集群，可保存多套（测试/生产）；Token 用 Windows DPAPI 加密保存。
  * 部署页：选目录 → 勾选清单文件 → 列出需要填写的参数（<占位符>/${占位符}、镜像、ConfigMap、环境变量、
    副本数、HPA、资源、Service 端口、Ingress 域名等），可一键读取线上当前值；检查（服务端 dry-run）→ 部署 →
    监视滚动发布，Pod 拉镜像失败/崩溃时自动输出原因和日志。
    「仅更新镜像」模式只改已有工作负载的容器镜像（Rancher 创建、selector 与清单不同的工作负载用这个）。
  * 工作负载页：滚动重启、回滚到历史版本、伸缩、改镜像、查看 Pod 与日志。
  * 配置与密钥页：查看/创建/修改 ConfigMap 与 Secret（自动列出清单引用但集群中缺失的），新建镜像仓库密钥。

实现：Python 标准库 + tkinter；经 Rancher 的 /k8s/clusters/<集群ID> 代理调用 Kubernetes API，
部署用服务端 apply（application/apply-patch+yaml，YAML 由 API Server 解析），不需要 kubectl / PyYAML。
"""

import base64
import copy
import datetime
import json
import os
import queue
import re
import ssl
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request

APP_NAME = "K8sDeploy"
FIELD_MANAGER = "k8s-deploy-tool"
HTTP_TIMEOUT = 30
WATCH_INTERVAL = 3
WORKLOAD_KINDS = ("Deployment", "StatefulSet", "DaemonSet")
POD_TEMPLATE_KINDS = {"Deployment", "StatefulSet", "DaemonSet", "Job", "ReplicaSet"}
KIND_ORDER = ["Namespace", "ResourceQuota", "LimitRange", "ServiceAccount", "Secret", "ConfigMap",
              "PersistentVolumeClaim", "ClusterRole", "ClusterRoleBinding", "Role", "RoleBinding", "Service",
              "Deployment", "StatefulSet", "DaemonSet", "Job", "CronJob", "HorizontalPodAutoscaler",
              "PodDisruptionBudget", "Ingress"]
BAD_WAITING = {"ImagePullBackOff", "ErrImagePull", "CrashLoopBackOff", "CreateContainerConfigError",
               "InvalidImageName", "CreateContainerError", "RunContainerError", "ErrImageNeverPull"}
HIDDEN_SECRET_TYPES = {"kubernetes.io/service-account-token", "helm.sh/release.v1"}

# <占位符>、${占位符}、{{ 占位符 }}
PH_RE = re.compile(r"<([^<>\s\"'#=/]{1,60})>|\$\{([A-Za-z_][A-Za-z0-9_.\-]{0,60})\}|\{\{\s*([A-Za-z_][\w.\-]{0,60})\s*\}\}")


# ============================================================ 存储 / DPAPI

def app_dir():
    d = os.path.join(os.environ.get("APPDATA") or os.path.expanduser("~"), APP_NAME)
    os.makedirs(d, exist_ok=True)
    return d


RECENT_DIRS_MAX = 30


def config_path():
    return os.path.join(app_dir(), "config.json")


def load_config():
    try:
        with open(config_path(), "r", encoding="utf-8") as f:
            cfg = json.load(f)
    except (OSError, ValueError):
        cfg = {}
    cfg.setdefault("profiles", [])
    cfg.setdefault("recent_dirs", [])
    cfg.setdefault("dir_state", {})
    cfg.setdefault("ui", {})
    return cfg


def save_config(cfg):
    p = config_path()
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=1)
    os.replace(tmp, p)


if os.name == "nt":
    import ctypes
    from ctypes import wintypes

    class _Blob(ctypes.Structure):
        _fields_ = [("cbData", wintypes.DWORD), ("pbData", ctypes.POINTER(ctypes.c_char))]

    def _dpapi(data, protect):
        buf = ctypes.create_string_buffer(data, len(data))
        bin_ = _Blob(len(data), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char)))
        bout = _Blob()
        fn = ctypes.windll.crypt32.CryptProtectData if protect else ctypes.windll.crypt32.CryptUnprotectData
        if not fn(ctypes.byref(bin_), None, None, None, None, 0x01, ctypes.byref(bout)):
            raise OSError("DPAPI 加解密失败（是否换了 Windows 用户？请重新填写 Token）")
        try:
            return ctypes.string_at(bout.pbData, bout.cbData)
        finally:
            ctypes.windll.kernel32.LocalFree(bout.pbData)
else:
    _dpapi = None


def seal(s):
    if not s:
        return ""
    if _dpapi:
        return "dpapi:" + base64.b64encode(_dpapi(s.encode("utf-8"), True)).decode()
    return "b64:" + base64.b64encode(s.encode("utf-8")).decode()


def unseal(s):
    if not s:
        return ""
    kind, _, body = s.partition(":")
    raw = base64.b64decode(body)
    if kind == "dpapi":
        if not _dpapi:
            raise OSError("该 Token 只能在原 Windows 用户下解密")
        return _dpapi(raw, False).decode("utf-8")
    return raw.decode("utf-8")


# ============================================================ YAML 行扫描（只读结构 + 原位改值，保留注释与格式）

class Entry:
    """一个标量值在原文中的位置。kind: scalar / block（| 或 > 块）/ flow（{..} 或 [..] 内的标量）"""
    __slots__ = ("path", "kind", "line", "c0", "c1", "value", "style", "comment", "flow", "fpath", "end", "bindent")

    def __init__(self, path, kind, line, c0=0, c1=0, value="", style=""):
        self.path, self.kind, self.line, self.c0, self.c1 = path, kind, line, c0, c1
        self.value, self.style = value, style
        self.comment = ""
        self.flow = None      # FlowRef（flow 时共享）
        self.fpath = ()       # flow 根对象内的路径
        self.end = 0          # block：内容结束行（不含）
        self.bindent = 0      # block：内容缩进


class FlowRef:
    __slots__ = ("obj", "line", "c0", "c1")

    def __init__(self, obj, line, c0, c1):
        self.obj, self.line, self.c0, self.c1 = obj, line, c0, c1


class YDoc:
    def __init__(self, lines):
        self.lines = lines
        self.entries = []
        self.leads = {}       # path -> 前置注释
        self.names = {}       # 序列项 path -> 该项的 name 值
        self.seqlen = {}      # 序列 path -> 项数
        self._by_path = {}

    def finish(self):
        for e in self.entries:
            self._by_path.setdefault(e.path, e)
            p = e.path
            if len(p) >= 2 and p[-1] == "name" and isinstance(p[-2], int):
                self.names[p[:-1]] = e.value
            for k, el in enumerate(p):
                if isinstance(el, int):
                    self.seqlen[p[:k]] = max(self.seqlen.get(p[:k], 0), el + 1)
        return self

    def entry(self, path):
        return self._by_path.get(tuple(path))

    def val(self, *path):
        e = self._by_path.get(path)
        return e.value if e else ""

    @property
    def kind(self):
        return self.val("kind")

    @property
    def name(self):
        return self.val("metadata", "name")

    @property
    def namespace(self):
        return self.val("metadata", "namespace")

    @property
    def api_version(self):
        return self.val("apiVersion")

    def desc(self, e):
        parts = []
        lead = self.leads.get(e.path)
        if lead:
            parts.append(lead)
        if e.comment:
            parts.append(e.comment)
        if not parts:
            p = e.path[:-1]
            for _ in range(4):
                if not p:
                    break
                if p in self.leads:
                    parts.append(self.leads[p])
                    break
                p = p[:-1]
        return " ".join(parts)


def parse_scalar(raw):
    if len(raw) >= 2 and raw[0] == '"' and raw[-1] == '"':
        try:
            return json.loads(raw), '"'
        except ValueError:
            return raw[1:-1], '"'
    if len(raw) >= 2 and raw[0] == "'" and raw[-1] == "'":
        return raw[1:-1].replace("''", "'"), "'"
    return raw, ""


def strip_comment(s):
    q = None
    i = 0
    while i < len(s):
        ch = s[i]
        if q:
            if q == '"' and ch == "\\":
                i += 2
                continue
            if ch == q:
                if q == "'" and s[i + 1:i + 2] == "'":
                    i += 2
                    continue
                q = None
        elif ch in "\"'" and (i == 0 or s[i - 1] in " \t[{,:"):
            q = ch
        elif ch == "#" and (i == 0 or s[i - 1] in " \t"):
            return s[:i].rstrip(), s[i + 1:].strip()
        i += 1
    return s.rstrip(), ""


_KEY_RE = re.compile(r"([^#]*?)\s*:(?:[ \t]|$)")


def split_key(c):
    """返回 (key, 冒号后的位置) 或 None。"""
    if c[:1] in "\"'":
        q, j = c[0], 1
        while j < len(c):
            if q == '"' and c[j] == "\\":
                j += 2
                continue
            if c[j] == q:
                if q == "'" and c[j + 1:j + 2] == "'":
                    j += 2
                    continue
                break
            j += 1
        else:
            return None
        k = j + 1
        while k < len(c) and c[k] == " ":
            k += 1
        if k < len(c) and c[k] == ":" and (k + 1 == len(c) or c[k + 1] in " \t"):
            return parse_scalar(c[:j + 1])[0], k + 1
        return None
    if c[:1] in "[{#|>&*!%@`":
        return None
    m = _KEY_RE.match(c)
    if not m or not m.group(1):
        return None
    return m.group(1), c.index(":", len(m.group(1))) + 1


class FlowParser:
    def __init__(self, s):
        self.s, self.i = s, 0

    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in " \t":
            self.i += 1

    def parse(self):
        self.ws()
        v = self.value()
        self.ws()
        if self.i != len(self.s):
            raise ValueError("flow 尾部多余字符")
        return v

    def value(self):
        s = self.s
        if self.i >= len(s):
            raise ValueError("flow 意外结束")
        if s[self.i] == "{":
            self.i += 1
            d = {}
            while True:
                self.ws()
                if s[self.i:self.i + 1] == "}":
                    self.i += 1
                    return d
                k = self.scalar(":")[1]
                self.ws()
                if s[self.i:self.i + 1] != ":":
                    raise ValueError("flow 缺少冒号")
                self.i += 1
                self.ws()
                d[k] = self.value()
                self.ws()
                if s[self.i:self.i + 1] == ",":
                    self.i += 1
                elif s[self.i:self.i + 1] != "}":
                    raise ValueError("flow 映射未闭合")
        if s[self.i] == "[":
            self.i += 1
            lst = []
            while True:
                self.ws()
                if s[self.i:self.i + 1] == "]":
                    self.i += 1
                    return lst
                lst.append(self.value())
                self.ws()
                if s[self.i:self.i + 1] == ",":
                    self.i += 1
                elif s[self.i:self.i + 1] != "]":
                    raise ValueError("flow 序列未闭合")
        return self.scalar(",]}")

    def scalar(self, stops):
        s = self.s
        if s[self.i] in "\"'":
            q, j = s[self.i], self.i + 1
            while j < len(s):
                if q == '"' and s[j] == "\\":
                    j += 2
                    continue
                if s[j] == q:
                    if q == "'" and s[j + 1:j + 2] == "'":
                        j += 2
                        continue
                    break
                j += 1
            raw = s[self.i:j + 1]
            self.i = j + 1
            v, st = parse_scalar(raw)
            return ["s", v, st]
        j = self.i
        if stops == ":":          # 映射键：到冒号为止
            while j < len(s) and s[j] != ":":
                j += 1
        else:
            while j < len(s) and s[j] not in "{}[],":
                j += 1
        raw = s[self.i:j].strip()
        self.i = j
        if not raw:
            raise ValueError("flow 空值")
        return ["s", raw, ""]


def _flow_entries(doc, obj, base, fref, sub=()):
    if isinstance(obj, dict):
        for k, v in obj.items():
            _flow_entries(doc, v, base + (k,), fref, sub + (k,))
    elif isinstance(obj, list) and obj and obj[0] != "s" or isinstance(obj, list) and not obj:
        for i, v in enumerate(obj):
            _flow_entries(doc, v, base + (i,), fref, sub + (i,))
    elif isinstance(obj, list):
        e = Entry(base, "flow", fref.line, value=obj[1], style=obj[2])
        e.flow, e.fpath = fref, sub
        doc.entries.append(e)


def _is_dash(c):
    return c == "-" or c.startswith("- ")


def scan_doc(lines):
    """把一个 YAML 文档扫描成 Entry 列表（仅支持 k8s 清单常见的块风格写法）。"""
    doc = YDoc(lines)
    stack = [["map", -1, ()]]
    pending = None
    lead = []
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        s = line.lstrip(" ")
        if not s.strip():
            i += 1
            continue
        if s.startswith("#"):
            cm = s[1:].strip()
            # 被注释掉的 YAML（如 "# imagePullSecrets:"、"#   - name: x"）不当作说明
            if cm and not re.match(r"^(-\s+)?[\w./-]+:(\s|$)", cm):
                lead.append(cm)
            i += 1
            continue
        ind = len(line) - len(s)
        c = s.rstrip()
        if pending is not None:
            pk, ppath = pending
            pending = None
            if ind > pk or (ind == pk and _is_dash(c)):
                stack.append(["seq", ind, ppath, -1] if _is_dash(c) else ["map", ind, ppath])
        while stack[-1][1] > ind or (stack[-1][0] == "seq" and stack[-1][1] == ind and not _is_dash(c)):
            stack.pop()
        cur_lead = " ".join(lead)
        lead = []
        col = ind
        while True:
            top = stack[-1]
            if _is_dash(c):
                if top[0] != "seq" or top[1] != col:
                    break
                top[3] += 1
                item = top[2] + (top[3],)
                if cur_lead:
                    doc.leads.setdefault(item, cur_lead)
                rest = c[1:]
                sp = len(rest) - len(rest.lstrip(" "))
                rest = rest.lstrip(" ")
                ncol = col + 1 + sp
                if not rest or rest.startswith("#"):
                    pending = (col, item)
                    break
                if _is_dash(rest):
                    stack.append(["seq", ncol, item, -1])
                    c, col = rest, ncol
                    continue
                if split_key(rest):
                    stack.append(["map", ncol, item])
                    c, col = rest, ncol
                    continue
                val, com = strip_comment(rest)
                i = _value(doc, lines, i, item, val, ncol, col, com, cur_lead)
                break
            kv = split_key(c)
            if not kv:
                break
            key, kend = kv
            path = top[2] + (key,)
            rest = c[kend:]
            vcol = col + kend + (len(rest) - len(rest.lstrip(" ")))
            val, com = strip_comment(rest.lstrip(" "))
            if not val:
                pending = (col, path)
                if cur_lead:
                    doc.leads.setdefault(path, cur_lead)
                break
            i = _value(doc, lines, i, path, val, vcol, col, com, cur_lead)
            break
        i += 1
    return doc.finish()


def _value(doc, lines, i, path, val, vcol, kcol, com, lead):
    if lead:
        doc.leads.setdefault(path, lead)
    if val[0] in "|>" and re.match(r"^[|>][0-9+\-]*$", val):
        j, last = i + 1, i
        while j < len(lines):
            l = lines[j]
            if l.strip():
                if len(l) - len(l.lstrip(" ")) <= kcol:
                    break
                last = j
            j += 1
        body = lines[i + 1:last + 1]
        inds = [len(l) - len(l.lstrip(" ")) for l in body if l.strip()]
        bi = min(inds) if inds else kcol + 2
        e = Entry(path, "block", i, value="\n".join(l[bi:] if l.strip() else "" for l in body))
        e.end, e.bindent, e.comment = last + 1, bi, com
        doc.entries.append(e)
        return last
    if val[0] in "[{":
        try:
            obj = FlowParser(val).parse()
        except (ValueError, IndexError):
            obj = None
        if obj is not None:
            _flow_entries(doc, obj, path, FlowRef(obj, i, vcol, vcol + len(val)))
            return i
    v, st = parse_scalar(val)
    e = Entry(path, "scalar", i, vcol, vcol + len(val), v, st)
    e.comment = com
    doc.entries.append(e)
    return i


def split_docs(text):
    docs = [[]]
    for line in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
        if re.match(r"^---(\s|$)", line) or re.match(r"^\.\.\.\s*$", line):
            docs.append([])
            continue
        docs[-1].append(line.replace("\t", "  ") if line[:1] == "\t" else line)
    return docs


def scan_text(text):
    """返回非空文档列表 [YDoc]。"""
    out = []
    for lines in split_docs(text):
        d = scan_doc(lines)
        if d.entries:
            out.append(d)
    return out


# ---------- 标量格式化

_INT_RE = re.compile(r"^[-+]?(0|[1-9][0-9_]*)$")
_FLOAT_RE = re.compile(r"^[-+]?(\.[0-9]+|[0-9][0-9_]*(\.[0-9]*)?)([eE][-+]?[0-9]+)?$")
_BOOL_RE = re.compile(r"^(true|false|yes|no|on|off|y|n)$", re.I)
_NULL_RE = re.compile(r"^(null|~)$", re.I)


def scalar_type(v):
    if v == "" or _NULL_RE.match(v):
        return "null"
    if _BOOL_RE.match(v):
        return "bool"
    if _INT_RE.match(v) or re.match(r"^0x[0-9a-fA-F]+$|^0o?[0-7]+$", v):
        return "int"
    if _FLOAT_RE.match(v) or re.match(r"^[-+]?\.(inf|nan)$", v, re.I):
        return "float"
    return "str"


def plain_safe(v, flow=False):
    if not v or v != v.strip() or "\n" in v or "\t" in v:
        return False
    if v[0] in ",[]{}#&*!|>'\"%@`":
        return False
    if v[0] in "-?:" and (len(v) == 1 or v[1] == " "):
        return False
    if ": " in v or " #" in v or v.endswith(":"):
        return False
    if flow and any(ch in v for ch in ",[]{}"):
        return False
    return True


def fmt_scalar(v, style, old, flow=False):
    if style == "'" and "\n" not in v:
        return "'" + v.replace("'", "''") + "'"
    if style:
        return json.dumps(v, ensure_ascii=False)
    tv, to = scalar_type(v), scalar_type(old)
    if plain_safe(v, flow) and (tv == to or to != "str"):
        return v
    return json.dumps(v, ensure_ascii=False)


def plain_value(v):
    t = scalar_type(v)
    if t == "int" and _INT_RE.match(v):
        return int(v.replace("_", ""))
    if t == "bool" and v.lower() in ("true", "false"):
        return v.lower() == "true"
    if t == "null":
        return None
    return v


def _ser_flow(obj):
    if isinstance(obj, dict):
        return "{ " + ", ".join(f"{k}: {_ser_flow(v)}" for k, v in obj.items()) + " }" if obj else "{}"
    if isinstance(obj, list) and (not obj or obj[0] != "s"):
        return "[" + ", ".join(_ser_flow(v) for v in obj) + "]"
    return obj[1] if len(obj) == 3 else fmt_scalar(obj[1], obj[2], obj[3], True)


def _flow_set(obj, fpath, value):
    cur = obj
    for k in fpath[:-1]:
        cur = cur[k]
    old = cur[fpath[-1]]
    cur[fpath[-1]] = ["s", value, old[2], old[1], None]


def render_doc(doc, edits):
    """edits: {Entry: 新值}；返回改写后的文本（其余内容、注释原样保留）。"""
    lines = list(doc.lines)
    spans = {}     # line -> [(c0, c1, text)]
    flows = {}     # id(FlowRef) -> (ref, 拷贝)
    blocks = []
    for e, v in edits.items():
        if e.kind == "scalar":
            spans.setdefault(e.line, []).append((e.c0, e.c1, fmt_scalar(v, e.style, e.value)))
        elif e.kind == "flow":
            ref = e.flow
            if id(ref) not in flows:
                flows[id(ref)] = (ref, copy.deepcopy(ref.obj))
            _flow_set(flows[id(ref)][1], e.fpath, v)
        elif e.kind == "block":
            blocks.append(e)
    for ref, obj in flows.values():
        spans.setdefault(ref.line, []).append((ref.c0, ref.c1, _ser_flow(_fix_flow(obj))))
    for ln, items in spans.items():
        s = lines[ln]
        for c0, c1, txt in sorted(items, reverse=True):
            s = s[:c0] + txt + s[c1:]
        lines[ln] = s
    for e in sorted(blocks, key=lambda x: -x.line):
        new = [(" " * e.bindent + l) if l else "" for l in edits[e].rstrip("\n").split("\n")]
        lines[e.line + 1:e.end] = new
    return "\n".join(lines)


def _fix_flow(obj):
    """未修改的 flow 标量保持原样输出：['s', v, style] → 用原始表示。"""
    if isinstance(obj, dict):
        return {k: _fix_flow(v) for k, v in obj.items()}
    if isinstance(obj, list) and (not obj or obj[0] != "s"):
        return [_fix_flow(v) for v in obj]
    if len(obj) == 5:
        return ["s", obj[1], obj[2], obj[3]]
    v, st = obj[1], obj[2]
    return ["s", (json.dumps(v, ensure_ascii=False) if st == '"' else "'" + v.replace("'", "''") + "'") if st else v, ""]


def path_str(doc, path, wild=False):
    out = ""
    for k, el in enumerate(path):
        if isinstance(el, int):
            nm = None if wild else doc.names.get(path[:k + 1])
            out += "[*]" if wild else (f"[{nm}]" if nm is not None else f"[{el}]")
        else:
            out += ("." if out else "") + str(el)
    return out


def doc_to_obj(doc):
    root = {}
    for e in doc.entries:
        v = e.value if (e.kind == "block" or e.style) else plain_value(e.value)
        cur = root
        p = e.path
        for k, el in enumerate(p):
            last = k == len(p) - 1
            nxt = None if last else ([] if isinstance(p[k + 1], int) else {})
            if isinstance(el, int):
                if not isinstance(cur, list):
                    break
                while len(cur) <= el:
                    cur.append(None)
                if last:
                    cur[el] = v
                    break
                if not isinstance(cur[el], (dict, list)):
                    cur[el] = nxt
                cur = cur[el]
            else:
                if not isinstance(cur, dict):
                    break
                if last:
                    cur[el] = v
                    break
                if not isinstance(cur.get(el), (dict, list)):
                    cur[el] = nxt
                cur = cur[el]
    return root


def live_get(obj, path, doc):
    """按清单路径在线上对象里取值；列表项优先按 name 匹配，单元素列表互相对应（兼容 Rancher 的 container-0）。"""
    cur = obj
    for k, el in enumerate(path):
        if isinstance(el, int):
            if not isinstance(cur, list):
                return None
            nm = doc.names.get(path[:k + 1])
            item = None
            if nm is not None:
                item = next((x for x in cur if isinstance(x, dict) and x.get("name") == nm), None)
            elif el < len(cur):
                item = cur[el]
            if item is None and doc.seqlen.get(path[:k], 0) == 1 and len(cur) == 1:
                item = cur[0]
            if item is None:
                return None
            cur = item
        else:
            if not isinstance(cur, dict) or el not in cur:
                return None
            cur = cur[el]
    return cur


def live_str(v):
    if v is None:
        return None
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, (dict, list)):
        return json.dumps(v, ensure_ascii=False, separators=(",", ":"))
    return str(v)


def ph_tokens(text):
    out = []
    for m in PH_RE.finditer(text or ""):
        if m.group(0) not in out:
            out.append(m.group(0))
    return out


def ph_name(token):
    m = PH_RE.fullmatch(token)
    return next(g for g in m.groups() if g) if m else token


def ph_extract(template, token, live):
    """用模板（含占位符）匹配线上值，取出占位符对应的部分。"""
    if live is None:
        return None
    rx, used, pos = "^", False, 0
    for m in PH_RE.finditer(template):
        rx += re.escape(template[pos:m.start()])
        if m.group(0) == token and not used:
            rx += "(?P<t>.+?)"
            used = True
        elif m.group(0) == token:
            rx += "(?P=t)"
        else:
            rx += ".+?"
        pos = m.end()
    rx += re.escape(template[pos:]) + "$"
    m = re.match(rx, live, re.S)
    return m.group("t") if m and used else None


# ============================================================ 清单与参数

PARAM_RULES = [
    ({"ConfigMap"}, r"^data\.[^\[]+$"),
    ({"Secret"}, r"^stringData\.[^\[]+$"),
    (POD_TEMPLATE_KINDS | {"CronJob"}, r"(^|\.)spec\.(replicas|schedule|parallelism|completions)$"),
    (POD_TEMPLATE_KINDS | {"CronJob", "Pod"}, r"\.(containers|initContainers)\[\*\]\.(image|imagePullPolicy)$"),
    (POD_TEMPLATE_KINDS | {"CronJob", "Pod"}, r"\.(containers|initContainers)\[\*\]\.env\[\*\]\.value$"),
    (POD_TEMPLATE_KINDS | {"CronJob", "Pod"}, r"\.(containers|initContainers)\[\*\]\.(args|command)\[\*\]$"),
    (POD_TEMPLATE_KINDS | {"CronJob", "Pod"}, r"\.(containers|initContainers)\[\*\]\.resources\.(requests|limits)\.[^.]+$"),
    ({"Service"}, r"^spec\.type$|^spec\.ports\[\*\]\.(port|nodePort|targetPort)$"),
    ({"HorizontalPodAutoscaler"}, r"^spec\.(minReplicas|maxReplicas)$|^spec\.metrics\[\*\]\.resource\.target\.average\w+$"),
    ({"PodDisruptionBudget"}, r"^spec\.(minAvailable|maxUnavailable)$"),
    ({"Ingress"}, r"^spec\.ingressClassName$|^spec\.rules\[\*\]\.host$|^spec\.tls\[\*\]\.(hosts\[\*\]|secretName)$|^metadata\.annotations\..+$"),
]
INT_PARAM_RE = re.compile(r"(replicas|Replicas|nodePort|\.port|parallelism|completions|averageUtilization)$")


def short_label(kind, ps):
    for pre in ("spec.jobTemplate.spec.template.spec.", "spec.template.spec.", "spec.", "data.", "stringData.",
                "metadata.annotations."):
        if ps.startswith(pre) and (pre != "spec." or kind not in POD_TEMPLATE_KINDS):
            return ps[len(pre):]
    return ps


class MFile:
    def __init__(self, root, path):
        self.path = path
        self.rel = os.path.relpath(path, root).replace("\\", "/")
        self.error = ""
        self.docs = []
        try:
            with open(path, "r", encoding="utf-8-sig") as f:
                self.docs = scan_text(f.read())
        except (OSError, UnicodeDecodeError) as e:
            self.error = str(e)


class Param:
    def __init__(self, pid, kind, group, label, file_value, desc=""):
        self.pid, self.kind, self.group, self.label = pid, kind, group, label
        self.file_value = file_value
        self.value = file_value
        self.desc = desc
        self.live = None
        self.ref = None          # entry 参数：(MFile, 文档序号, Entry)
        self.occ = []            # 占位符参数：[(MFile, 文档序号, Entry)]
        self.typ = "str"
        self.multiline = False
        self.restored = False    # 值来自上次部署


def scan_dir(root):
    files = []
    for dp, dns, fns in os.walk(root):
        dns[:] = sorted(d for d in dns if not d.startswith("."))
        for fn in sorted(fns):
            if fn.lower().endswith((".yaml", ".yml")):
                files.append(MFile(root, os.path.join(dp, fn)))
    return files


def default_checked(mfiles, prod):
    """默认勾选：顶层文件；排除 *example*；同时有 test.* 与 prod.* 时按环境选一个。"""
    out = set()
    tops = [m for m in mfiles if "/" not in m.rel]
    stems = {os.path.splitext(m.rel)[0].lower() for m in tops}
    pair = {"test", "prod"} <= stems
    for m in tops:
        stem = os.path.splitext(m.rel)[0].lower()
        if "example" in stem or not m.docs:
            continue
        if pair and stem in ("test", "prod") and stem != ("prod" if prod else "test"):
            continue
        out.add(m.rel)
    return out


def build_params(mfiles):
    params = {}
    for mf in mfiles:
        for di, doc in enumerate(mf.docs):
            kind, name = doc.kind, doc.name
            group = f"{kind}/{name}" + (f"   ({mf.rel})" if mf.rel else "")
            for e in doc.entries:
                toks = ph_tokens(e.value)
                if toks:
                    for t in toks:
                        p = params.get("ph:" + t)
                        if p is None:
                            p = Param("ph:" + t, "ph", "占位符（必须填写）", ph_name(t), "", doc.desc(e))
                            params[p.pid] = p
                        p.occ.append((mf, di, e))
                        if not p.desc:
                            p.desc = doc.desc(e)
                    continue
                if e.path[:2] == ("metadata", "namespace") or e.path[:2] == ("metadata", "name"):
                    continue
                wild = path_str(doc, e.path, wild=True)
                if not any(kind in ks and re.search(rx, wild) for ks, rx in PARAM_RULES):
                    continue
                ps = path_str(doc, e.path)
                pid = f"{mf.rel}#{di}#{ps}"
                p = Param(pid, "entry", group, short_label(kind, ps), e.value, doc.desc(e))
                p.ref = (mf, di, e)
                p.multiline = e.kind == "block" or "\n" in e.value
                if INT_PARAM_RE.search(wild):
                    p.typ = "int"
                params[pid] = p
    # 占位符排在最前
    return dict(sorted(params.items(), key=lambda kv: 0 if kv[1].kind == "ph" else 1))


class RDoc:
    """渲染后的一个资源。"""

    def __init__(self, rel, di, text, ns):
        self.rel, self.di, self.text = rel, di, text
        docs = scan_text(text)
        self.doc = docs[0] if docs else YDoc([])
        self.kind = self.doc.kind
        self.name = self.doc.name
        self.api_version = self.doc.api_version
        self.namespace = self.doc.namespace or ns
        self.obj = doc_to_obj(self.doc)

    @property
    def key(self):
        return f"{self.kind}/{self.name}"


def render_all(mfiles, params, ns):
    out = []
    for mf in mfiles:
        for di, doc in enumerate(mf.docs):
            edits = {}
            for p in params.values():
                if p.kind == "entry" and p.ref[0] is mf and p.ref[1] == di and p.value != p.file_value:
                    edits[p.ref[2]] = p.value
            nse = doc.entry(("metadata", "namespace"))
            if ns and nse is not None and nse.value != ns:
                edits[nse] = ns
            text = render_doc(doc, edits) if edits else "\n".join(doc.lines)
            for p in params.values():
                if p.kind == "ph" and p.value:
                    text = text.replace(p.pid[3:], p.value)
            out.append(RDoc(mf.rel, di, text, ns))
    return sorted(out, key=lambda r: kind_rank(r.kind))


def kind_rank(k):
    return KIND_ORDER.index(k) if k in KIND_ORDER else len(KIND_ORDER)


def collect_refs(obj, refs=None, optional=False):
    """收集对象引用的 ConfigMap/Secret：{(kind, name): {"keys": set, "optional": bool}}。"""
    if refs is None:
        refs = {}

    def add(kind, name, key=None, opt=False):
        if not name or not isinstance(name, str):
            return
        r = refs.setdefault((kind, name), {"keys": set(), "optional": True, "kopt": set()})
        r["optional"] = r["optional"] and bool(opt)
        if key:
            (r["kopt"] if opt else r["keys"]).add(str(key))

    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("configMapRef", "secretRef") and isinstance(v, dict):
                add("ConfigMap" if k == "configMapRef" else "Secret", v.get("name"), None, v.get("optional"))
            elif k in ("configMapKeyRef", "secretKeyRef") and isinstance(v, dict):
                add("ConfigMap" if k == "configMapKeyRef" else "Secret", v.get("name"), v.get("key"), v.get("optional"))
            elif k == "secret" and isinstance(v, dict) and v.get("secretName"):
                add("Secret", v.get("secretName"), None, v.get("optional"))
            elif k == "configMap" and isinstance(v, dict) and v.get("name"):
                add("ConfigMap", v.get("name"), None, v.get("optional"))
            elif k == "imagePullSecrets" and isinstance(v, list):
                for it in v:
                    if isinstance(it, dict):
                        add("Secret", it.get("name"))
            else:
                collect_refs(v, refs)
    elif isinstance(obj, list):
        for it in obj:
            collect_refs(it, refs)
    return refs


def pod_spec(obj):
    spec = (obj or {}).get("spec") or {}
    if "jobTemplate" in spec:
        spec = ((spec.get("jobTemplate") or {}).get("spec") or {})
    return ((spec.get("template") or {}).get("spec")) or {}


def image_repo(img):
    img = (img or "").split("@", 1)[0]
    head, sep, tail = img.rpartition(":")
    return head if sep and "/" not in tail else img


def plan_images(man_obj, live_obj):
    """仅更新镜像：返回 (json-patch 操作, 说明行)。"""
    ops, notes = [], []
    mspec, lspec = pod_spec(man_obj), pod_spec(live_obj)
    for lst in ("initContainers", "containers"):
        mc = [x for x in (mspec.get(lst) or []) if isinstance(x, dict)]
        lc = lspec.get(lst) or []
        for li, l in enumerate(lc):
            m = next((x for x in mc if x.get("name") == l.get("name")), None)
            if m is None:
                m = next((x for x in mc if image_repo(x.get("image")) == image_repo(l.get("image"))), None)
            if m is None and len(mc) == 1 and len(lc) == 1:
                m = mc[0]
            tag = "初始化容器" if lst == "initContainers" else "容器"
            if m is None or not m.get("image"):
                notes.append(f"  {tag} {l.get('name')}: 清单中无对应容器，保持 {l.get('image')}")
                continue
            if m["image"] == l.get("image"):
                notes.append(f"  {tag} {l.get('name')}: 镜像未变化 {l.get('image')}")
                continue
            p = f"/spec/template/spec/{lst}/{li}/image"
            ops += [{"op": "test", "path": p, "value": l.get("image")},
                    {"op": "replace", "path": p, "value": m["image"]}]
            notes.append(f"  {tag} {l.get('name')}: {l.get('image')}  →  {m['image']}")
    return ops, notes


# ============================================================ Kubernetes / Rancher API

class ApiError(Exception):
    def __init__(self, status, msg):
        super().__init__(msg)
        self.status = status


def _err_msg(code, payload):
    msg = ""
    try:
        d = json.loads(payload)
        msg = d.get("message") or d.get("Message") or d.get("code") or ""
    except (ValueError, AttributeError):
        msg = payload[:300].decode("utf-8", "replace") if isinstance(payload, bytes) else str(payload)[:300]
    head = {401: "认证失败（Token 无效或已过期）", 403: "无权限", 404: "不存在", 409: "冲突",
            422: "清单校验失败", 500: "服务器内部错误", 503: "服务不可用"}.get(code, f"HTTP {code}")
    return f"{head}: {msg}" if msg else head


def normalize_server(url):
    """返回 (Rancher 根地址, 从地址中识别出的集群ID 或 "")。"""
    url = (url or "").strip().rstrip("/")
    if not url:
        return "", ""
    if "://" not in url:
        url = "https://" + url
    u = urllib.parse.urlsplit(url)
    m = re.search(r"/k8s/clusters/([^/]+)", u.path) or re.search(r"/c/([^/]+)/", u.path + "/")
    return f"{u.scheme}://{u.netloc}", (m.group(1) if m and m.group(1) != "_" else "")


class KubeApi:
    def __init__(self, server, token, cluster_id, verify=True, timeout=HTTP_TIMEOUT):
        self.server = server.rstrip("/")
        self.token = token
        self.cid = cluster_id
        self.base = f"{self.server}/k8s/clusters/{urllib.parse.quote(cluster_id, safe='')}" if cluster_id else self.server
        self.timeout = timeout
        ctx = ssl.create_default_context()
        if not verify:
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
        # 内网 Rancher：不走系统代理
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}),
                                                  urllib.request.HTTPSHandler(context=ctx))
        self._disc = {}
        self._lock = threading.Lock()

    def request(self, method, url, body=None, ctype=None, raw=False, timeout=None):
        if not url.startswith("http"):
            url = self.base + url
        if body is not None and not isinstance(body, bytes):
            body = (body if isinstance(body, str) else json.dumps(body, ensure_ascii=False)).encode("utf-8")
        req = urllib.request.Request(url, data=body, method=method)
        req.add_header("Authorization", "Bearer " + self.token)
        req.add_header("Accept", "application/json, */*")
        if body is not None:
            req.add_header("Content-Type", ctype or "application/json")
        try:
            with self.opener.open(req, timeout=timeout or self.timeout) as r:
                payload, status = r.read(), r.status
        except urllib.error.HTTPError as e:
            raise ApiError(e.code, _err_msg(e.code, e.read())) from None
        except urllib.error.URLError as e:
            reason = e.reason
            if isinstance(reason, ssl.SSLCertVerificationError):
                reason = "证书校验失败（自签名证书请在环境里勾选「跳过证书校验」）"
            raise ApiError(0, f"无法连接 {urllib.parse.urlsplit(url).netloc}：{reason}") from None
        except (TimeoutError, OSError) as e:
            raise ApiError(0, f"请求失败：{e}") from None
        if raw:
            return payload.decode("utf-8", "replace")
        if not payload:
            return {}
        try:
            return json.loads(payload)
        except ValueError:
            raise ApiError(status, "返回的不是 JSON（地址是否填成了网页地址？）：" +
                           payload[:120].decode("utf-8", "replace")) from None

    # ---- Rancher
    def clusters(self):
        d = self.request("GET", self.server + "/v3/clusters")
        return [(c["id"], c.get("name") or c["id"], c.get("state", "")) for c in d.get("data", [])]

    def projects(self):
        d = self.request("GET", self.server + "/v3/projects?clusterId=" + urllib.parse.quote(self.cid))
        return [(p["id"], p.get("name") or p["id"]) for p in d.get("data", [])]

    # ---- k8s
    def version(self):
        return self.request("GET", "/version")

    def namespaces(self):
        return sorted(i["metadata"]["name"] for i in self.request("GET", "/api/v1/namespaces").get("items", []))

    def resource(self, api_version, kind):
        with self._lock:
            cache = self._disc.get(api_version)
        if cache is None:
            path = "/api/v1" if api_version == "v1" else "/apis/" + api_version
            try:
                d = self.request("GET", path)
            except ApiError as e:
                if e.status == 404:
                    raise ApiError(404, f"集群不支持 apiVersion {api_version}") from None
                raise
            cache = {r["kind"]: (r["name"], r.get("namespaced", False))
                     for r in d.get("resources", []) if "/" not in r["name"]}
            with self._lock:
                self._disc[api_version] = cache
        if kind not in cache:
            raise ApiError(404, f"集群不支持 {api_version} {kind}")
        return cache[kind]

    def path(self, api_version, kind, ns, name=None):
        plural, namespaced = self.resource(api_version, kind)
        p = "/api/v1" if api_version == "v1" else "/apis/" + api_version
        if namespaced:
            p += "/namespaces/" + urllib.parse.quote(ns, safe="")
        p += "/" + plural
        if name:
            p += "/" + urllib.parse.quote(name, safe="")
        return p

    def get(self, api_version, kind, ns, name):
        try:
            return self.request("GET", self.path(api_version, kind, ns, name))
        except ApiError as e:
            if e.status == 404:
                return None
            raise

    def list(self, api_version, kind, ns, selector=None, fields=None):
        q = {}
        if selector:
            q["labelSelector"] = selector
        if fields:
            q["fieldSelector"] = fields
        url = self.path(api_version, kind, ns) + ("?" + urllib.parse.urlencode(q) if q else "")
        return self.request("GET", url).get("items", [])

    def apply(self, api_version, kind, ns, name, text, dry=False):
        q = f"?fieldManager={FIELD_MANAGER}&force=true" + ("&dryRun=All" if dry else "")
        return self.request("PATCH", self.path(api_version, kind, ns, name) + q, text.encode("utf-8"),
                            "application/apply-patch+yaml")

    def patch(self, api_version, kind, ns, name, body, ptype="merge"):
        ct = {"merge": "application/merge-patch+json", "strategic": "application/strategic-merge-patch+json",
              "json": "application/json-patch+json"}[ptype]
        return self.request("PATCH", self.path(api_version, kind, ns, name) + f"?fieldManager={FIELD_MANAGER}",
                            body, ct)

    def create(self, api_version, kind, ns, body):
        return self.request("POST", self.path(api_version, kind, ns) + f"?fieldManager={FIELD_MANAGER}", body)

    def pod_log(self, ns, pod, container=None, tail=200, previous=False):
        q = {"tailLines": str(tail)}
        if container:
            q["container"] = container
        if previous:
            q["previous"] = "true"
        return self.request("GET", f"/api/v1/namespaces/{urllib.parse.quote(ns)}/pods/{urllib.parse.quote(pod)}/log?"
                            + urllib.parse.urlencode(q), raw=True)


def selector_str(labels):
    return ",".join(f"{k}={v}" for k, v in (labels or {}).items())


def restart_body():
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {"spec": {"template": {"metadata": {"annotations": {"kubectl.kubernetes.io/restartedAt": now}}}}}


def rollout_state(kind, obj):
    """返回 (状态 'done'/'wait'/'fail', 说明)。"""
    md, spec, st = obj.get("metadata", {}), obj.get("spec", {}), obj.get("status", {}) or {}
    if (st.get("observedGeneration") or 0) < (md.get("generation") or 0):
        return "wait", "等待控制器处理新版本"
    if kind == "Deployment":
        for c in st.get("conditions") or []:
            if c.get("type") == "Progressing" and c.get("reason") == "ProgressDeadlineExceeded":
                return "fail", "超过 progressDeadlineSeconds 仍未完成：" + (c.get("message") or "")
        want = spec.get("replicas", 1)
        upd, rep, avail = st.get("updatedReplicas") or 0, st.get("replicas") or 0, st.get("availableReplicas") or 0
        if upd < want:
            return "wait", f"新版本已更新 {upd}/{want}"
        if rep > upd:
            return "wait", f"等待 {rep - upd} 个旧 Pod 终止"
        if avail < upd:
            return "wait", f"新版本可用 {avail}/{upd}"
        return "done", f"发布完成，{avail}/{want} 可用"
    if kind == "StatefulSet":
        want = spec.get("replicas", 1)
        upd, ready = st.get("updatedReplicas") or 0, st.get("readyReplicas") or 0
        if st.get("updateRevision") and st.get("currentRevision") != st.get("updateRevision") or upd < want:
            return "wait", f"已更新 {upd}/{want}，就绪 {ready}"
        if ready < want:
            return "wait", f"就绪 {ready}/{want}"
        return "done", f"发布完成，{ready}/{want} 就绪"
    if kind == "DaemonSet":
        want = st.get("desiredNumberScheduled") or 0
        upd, avail = st.get("updatedNumberScheduled") or 0, st.get("numberAvailable") or 0
        if upd < want or avail < want:
            return "wait", f"已更新 {upd}/{want}，可用 {avail}/{want}"
        return "done", f"发布完成，{avail}/{want} 可用"
    return "done", ""


def pod_issues(pod):
    """返回 [(去重键, 说明, (容器, 是否看上次日志) 或 None)]。"""
    out = []
    name = pod["metadata"]["name"]
    st = pod.get("status") or {}
    for lst, tag in (("initContainerStatuses", "初始化容器"), ("containerStatuses", "容器")):
        for cs in st.get(lst) or []:
            w = (cs.get("state") or {}).get("waiting") or {}
            t = (cs.get("state") or {}).get("terminated") or {}
            last = (cs.get("lastState") or {}).get("terminated") or {}
            cname = cs.get("name")
            if w.get("reason") in BAD_WAITING:
                logs = (cname, True) if w["reason"] == "CrashLoopBackOff" else None
                out.append(((name, cname, w["reason"]), f"Pod {name} {tag} {cname}: {w['reason']} {w.get('message', '')}".rstrip(), logs))
            elif t and t.get("exitCode", 0) != 0 and lst == "initContainerStatuses":
                out.append(((name, cname, "exit", t.get("exitCode")),
                            f"Pod {name} {tag} {cname} 退出码 {t.get('exitCode')} {t.get('reason', '')}", (cname, False)))
            elif last and last.get("exitCode", 0) != 0 and cs.get("restartCount"):
                out.append(((name, cname, "restart", cs.get("restartCount")),
                            f"Pod {name} {tag} {cname} 已重启 {cs['restartCount']} 次，上次退出码 {last.get('exitCode')} {last.get('reason', '')}",
                            (cname, True)))
    for c in st.get("conditions") or []:
        if c.get("type") == "PodScheduled" and c.get("status") == "False":
            out.append(((name, "sched", c.get("message")), f"Pod {name} 无法调度：{c.get('message', '')}", None))
    return out


class Deployer:
    """部署流程（无界面，GUI 与自测共用）。log(msg, tag) 在工作线程调用。"""

    def __init__(self, api, ns, rdocs, log, cancel=None):
        self.api, self.ns, self.rdocs, self.log = api, ns, rdocs, log
        self.cancel = cancel or threading.Event()
        self.ns_missing = False
        self.projects = []
        self.live = {}
        self.image_plans = []    # [(RDoc, ops)]

    def _ns(self, r):
        return r.namespace or self.ns

    def precheck(self, mode):
        ok = True
        seen = {}
        for r in self.rdocs:
            if not (r.api_version and r.kind and r.name):
                self.log(f"✗ {r.rel} 第 {r.di + 1} 个文档缺少 apiVersion/kind/metadata.name，或 YAML 格式无法识别", "err")
                ok = False
                continue
            k = (r.kind, self._ns(r), r.name)
            if k in seen:
                self.log(f"✗ {r.key} 同时出现在 {seen[k]} 和 {r.rel}，请只勾选其中一个文件", "err")
                ok = False
            seen[k] = r.rel
            left = ph_tokens("\n".join(e.value for e in r.doc.entries))
            if left:
                self.log(f"✗ {r.key} 还有未填写的占位符：{' '.join(left)}", "err")
                ok = False
        if not ok:
            return False
        try:
            if self.api.get("v1", "Namespace", "", self.ns) is None and not any(r.kind == "Namespace" and r.name == self.ns for r in self.rdocs):
                self.ns_missing = True
                self.log(f"! 命名空间 {self.ns} 不存在，部署时会先创建", "warn")
                try:
                    self.projects = self.api.projects() if self.api.cid else []
                except ApiError:
                    self.projects = []
        except ApiError as e:
            self.log(f"! 无法确认命名空间是否存在：{e}", "warn")
        for r in self.rdocs:
            try:
                self.api.resource(r.api_version, r.kind)
                self.live[r.key] = None if self.ns_missing else self.api.get(r.api_version, r.kind, self._ns(r), r.name)
            except ApiError as e:
                self.log(f"✗ {r.key}: {e}", "err")
                ok = False
        if not ok:
            return False
        if mode == "image":
            return self._check_images()
        # selector 不可变
        for r in self.rdocs:
            live = self.live.get(r.key)
            if r.kind in WORKLOAD_KINDS and live:
                ms = {k: str(v) for k, v in (((r.obj.get("spec") or {}).get("selector") or {}).get("matchLabels") or {}).items()}
                ls = {k: str(v) for k, v in (((live.get("spec") or {}).get("selector") or {}).get("matchLabels") or {}).items()}
                if ms != ls:
                    self.log(f"✗ {r.key} 线上 selector {ls} 与清单 {ms} 不同（selector 创建后不可修改，"
                             "通常是在 Rancher 界面创建的工作负载）。请改用「仅更新镜像」模式。", "err")
                    ok = False
        # HPA 与 replicas
        hpa_targets = {((r.obj.get("spec") or {}).get("scaleTargetRef") or {}).get("name") for r in self.rdocs
                       if r.kind == "HorizontalPodAutoscaler"}
        for r in self.rdocs:
            if r.kind in WORKLOAD_KINDS and r.name in hpa_targets and "replicas" in (r.obj.get("spec") or {}):
                self.log(f"! {r.key} 写了 replicas 又有 HPA，每次部署都会把副本数重置为 {r.obj['spec']['replicas']}", "warn")
        # 引用的 ConfigMap / Secret
        defined = {(r.kind, r.name): r for r in self.rdocs if r.kind in ("ConfigMap", "Secret")}
        refs = {}
        for r in self.rdocs:
            if r.kind in POD_TEMPLATE_KINDS or r.kind in ("CronJob", "Pod"):
                for k, v in collect_refs(r.obj).items():
                    refs.setdefault(k, []).append((r, v))
        for (kind, name), users in refs.items():
            need_keys = set().union(*(v["keys"] for _, v in users))
            optional = all(v["optional"] for _, v in users)
            who = "、".join(sorted({u.name for u, _ in users}))
            if (kind, name) in defined:
                keys = set(((defined[(kind, name)].obj.get("data") or {})).keys()) | \
                    set(((defined[(kind, name)].obj.get("stringData") or {})).keys())
            else:
                try:
                    obj = None if self.ns_missing else self.api.get("v1", kind, self.ns, name)
                except ApiError as e:
                    self.log(f"! 无法读取 {kind} {name}（{e}），跳过检查", "warn")
                    continue
                if obj is None:
                    if optional:
                        self.log(f"! {kind} {name} 不存在（{who} 中标记为 optional）", "warn")
                    else:
                        self.log(f"✗ {kind} {name} 不存在，{who} 启动会失败。请在「配置与密钥」页创建", "err")
                        ok = False
                    continue
                keys = set((obj.get("data") or {}).keys()) | set((obj.get("binaryData") or {}).keys())
            miss = sorted(need_keys - keys)
            if miss:
                self.log(f"✗ {kind} {name} 缺少键 {', '.join(miss)}（{who} 引用）。请在「配置与密钥」页补充", "err")
                ok = False
        return ok

    def _check_images(self):
        ok = True
        works = [r for r in self.rdocs if r.kind in WORKLOAD_KINDS]
        if not works:
            self.log("✗ 勾选的清单里没有 Deployment/StatefulSet/DaemonSet", "err")
            return False
        for r in works:
            live = self.live.get(r.key)
            if not live:
                self.log(f"✗ {r.key} 在命名空间 {self._ns(r)} 中不存在，「仅更新镜像」只能用于已有工作负载", "err")
                ok = False
                continue
            ops, notes = plan_images(r.obj, live)
            self.log(f"{r.key}:", "")
            for n in notes:
                self.log(n, "info" if "→" in n else "dim")
            if ops:
                self.image_plans.append((r, ops))
        if ok and not self.image_plans:
            self.log("! 所有镜像都与线上一致，无需更新", "warn")
        return ok

    def dry_run(self):
        if self.ns_missing:
            self.log("! 命名空间尚不存在，跳过服务端校验", "warn")
            return True
        ok = True
        for r in self.rdocs:
            try:
                self.api.apply(r.api_version, r.kind, self._ns(r), r.name, r.text, dry=True)
                self.log(f"  ✓ {r.key} 服务端校验通过", "dim")
            except ApiError as e:
                self.log(f"✗ {r.key} 服务端校验失败：{e}", "err")
                ok = False
        return ok

    def create_namespace(self, project_id=None):
        body = {"apiVersion": "v1", "kind": "Namespace", "metadata": {"name": self.ns}}
        if project_id:
            body["metadata"]["annotations"] = {"field.cattle.io/projectId": project_id}
            body["metadata"]["labels"] = {"field.cattle.io/projectId": project_id.split(":")[-1]}
        self.api.create("v1", "Namespace", "", body)
        self.log(f"✓ 已创建命名空间 {self.ns}" + (f"（项目 {project_id}）" if project_id else ""), "ok")
        self.ns_missing = False

    def apply_all(self, restart_on_config=True):
        before = {}
        for r in self.rdocs:
            live = self.live.get(r.key)
            before[r.key] = ((live or {}).get("metadata") or {})
        changed_cfg = set()
        works = []
        for r in self.rdocs:
            if self.cancel.is_set():
                raise ApiError(0, "已取消")
            res = self.api.apply(r.api_version, r.kind, self._ns(r), r.name, r.text)
            md = res.get("metadata") or {}
            b = before.get(r.key) or {}
            if not b:
                self.log(f"✓ 已创建 {r.key}", "ok")
            elif md.get("resourceVersion") == b.get("resourceVersion"):
                self.log(f"  = {r.key} 无变化", "dim")
            else:
                self.log(f"✓ 已更新 {r.key}", "ok")
                if r.kind in ("ConfigMap", "Secret"):
                    changed_cfg.add((r.kind, r.name))
            if r.kind in WORKLOAD_KINDS:
                works.append((r, b.get("generation"), md.get("generation")))
        out = []
        for r, g0, g1 in works:
            if restart_on_config and changed_cfg and g0 is not None and g0 == g1:
                used = set(collect_refs(r.obj)) & changed_cfg
                if used:
                    self.api.patch("apps/v1", r.kind, self._ns(r), r.name, restart_body(), "strategic")
                    self.log(f"✓ {r.key} 引用的 {', '.join(n for _, n in used)} 已变化，已触发滚动重启", "ok")
            out.append(r)
        return out

    def update_images(self):
        out = []
        for r, ops in self.image_plans:
            self.api.patch(r.api_version, r.kind, self._ns(r), r.name, ops, "json")
            self.log(f"✓ 已更新 {r.key} 镜像", "ok")
            out.append(r)
        return out

    def watch(self, works, timeout=300):
        """监视发布直到完成/失败/超时，返回是否全部成功。"""
        if not works:
            return True
        self.log(f"监视发布（最长 {timeout} 秒，可点「停止监视」）…", "info")
        deadline = time.time() + timeout
        pending = {(r.kind, self._ns(r), r.name) for r in works}
        failed, last_msg, seen = set(), {}, set()
        while pending:
            for key in sorted(pending):
                kind, ns, name = key
                try:
                    obj = self.api.get("apps/v1", kind, ns, name)
                except ApiError as e:
                    self.log(f"! 读取 {kind}/{name} 失败：{e}", "warn")
                    continue
                if obj is None:
                    self.log(f"✗ {kind}/{name} 已不存在", "err")
                    pending.discard(key)
                    failed.add(key)
                    continue
                state, msg = rollout_state(kind, obj)
                if msg != last_msg.get(key):
                    self.log(f"  {kind}/{name}: {msg}", "ok" if state == "done" else ("err" if state == "fail" else ""))
                    last_msg[key] = msg
                if state != "wait":
                    pending.discard(key)
                    if state == "fail":
                        failed.add(key)
                if state == "done":
                    continue
                try:
                    sel = selector_str(((obj.get("spec") or {}).get("selector") or {}).get("matchLabels"))
                    for pod in self.api.list("v1", "Pod", ns, selector=sel):
                        for ik, text, logs in pod_issues(pod):
                            if ik in seen:
                                continue
                            seen.add(ik)
                            self.log("  ✗ " + text, "err")
                            if logs:
                                try:
                                    tail = self.api.pod_log(ns, pod["metadata"]["name"], logs[0], 30, logs[1])
                                    self.log("    ── 日志（最后 30 行）──\n" + "\n".join("    " + l for l in tail.rstrip().split("\n")), "dim")
                                except ApiError:
                                    pass
                except ApiError as e:
                    self.log(f"! 读取 Pod 失败：{e}", "warn")
            if not pending:
                break
            if time.time() > deadline:
                self.log(f"✗ 超时：{', '.join(n for _, _, n in pending)} 未在 {timeout} 秒内完成。"
                         "旧版本 Pod 仍在服务（maxUnavailable=0 时）。可在「工作负载」页查看 Pod 与日志或回滚。", "err")
                return False
            if self.cancel.wait(WATCH_INTERVAL):
                self.log("已停止监视（发布本身不会撤销，集群会继续滚动）", "warn")
                return False
        return not failed


def list_revisions(api, ns, dep):
    uid = dep["metadata"]["uid"]
    sel = selector_str(((dep.get("spec") or {}).get("selector") or {}).get("matchLabels"))
    out = []
    for rs in api.list("apps/v1", "ReplicaSet", ns, selector=sel):
        if not any(o.get("uid") == uid for o in rs["metadata"].get("ownerReferences") or []):
            continue
        rev = int((rs["metadata"].get("annotations") or {}).get("deployment.kubernetes.io/revision", "0") or 0)
        imgs = [c.get("image", "") for c in pod_spec(rs).get("containers") or []]
        out.append((rev, rs, imgs))
    return sorted(out, key=lambda x: -x[0])


def rollback_ops(rs):
    tmpl = copy.deepcopy((rs.get("spec") or {}).get("template") or {})
    (tmpl.get("metadata") or {}).get("labels", {}).pop("pod-template-hash", None)
    return [{"op": "replace", "path": "/spec/template", "value": tmpl}]


def fmt_ts(s):
    try:
        t = datetime.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)
        return t.astimezone().strftime("%m-%d %H:%M")
    except (TypeError, ValueError):
        return s or ""


def age(s):
    try:
        t = datetime.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)
    except (TypeError, ValueError):
        return ""
    sec = int((datetime.datetime.now(datetime.timezone.utc) - t).total_seconds())
    for unit, n in (("d", 86400), ("h", 3600), ("m", 60)):
        if sec >= n:
            return f"{sec // n}{unit}"
    return f"{sec}s"


def short_image(img):
    return (img or "").rsplit("/", 1)[-1]


def parse_dotenv(text):
    out = {}
    for line in text.replace("\r\n", "\n").split("\n"):
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        if s.startswith("export "):
            s = s[7:].lstrip()
        if s.startswith("--from-literal="):
            s = s[len("--from-literal="):]
        k, sep, v = s.partition("=")
        if not sep:
            k, sep, v = s.partition(":")
        k, v = k.strip(), v.strip()
        if not sep or not re.match(r"^[-._a-zA-Z0-9]+$", k):
            raise ValueError(f"无法识别的行：{line[:60]}")
        if len(v) >= 2 and v[0] == v[-1] and v[0] in "\"'":
            v = v[1:-1]
        out[k] = v
    return out


# ============================================================ 图形界面

def set_dpi_awareness():
    if os.name != "nt":
        return
    try:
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


def run_gui(initial_dir=None):
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    from tkinter import font as tkfont

    class Dialog(tk.Toplevel):
        def __init__(self, app, title):
            super().__init__(app.root)
            self.app = app
            self.title(title)
            self.transient(app.root)
            self.result = None
            self.body = ttk.Frame(self, padding=app.px(10))
            self.body.pack(fill="both", expand=True)
            self.protocol("WM_DELETE_WINDOW", self.destroy)

        def run(self):
            self.update_idletasks()
            r = self.app.root
            x = r.winfo_rootx() + max(0, (r.winfo_width() - self.winfo_reqwidth()) // 2)
            y = r.winfo_rooty() + max(0, (r.winfo_height() - self.winfo_reqheight()) // 3)
            self.geometry(f"+{x}+{y}")
            self.grab_set()
            self.wait_window()
            return self.result

        def buttons(self, *items, primary=0):
            f = ttk.Frame(self.body)
            f.pack(side="bottom", fill="x", pady=(self.app.px(8), 0), before=self.body.pack_slaves()[0])
            for i, (text, cmd) in reversed(list(enumerate(items))):
                main = len(items) > 1 and i == primary
                ttk.Button(f, text=text, command=cmd, style="Primary.TButton" if main else "TButton").pack(side="right", padx=self.app.px(3))
            return f

    class App:
        def __init__(self):
            set_dpi_awareness()
            self.root = tk.Tk()
            self.root.title("K8s 部署工具（Rancher）")
            self.scale = max(1.0, self.root.winfo_fpixels("1i") / 96.0)
            self.cfg = load_config()
            self.q = queue.Queue()
            self.api = None
            self.profile = None
            self.cancel = threading.Event()
            self.deploying = False
            self.dir = ""
            self.mfiles = []
            self.checked = set()
            self.params = {}
            self.live = {}
            self.wl_objs = {}
            self.cfg_cur = None
            self._setup_style()
            self._build()
            self.root.protocol("WM_DELETE_WINDOW", self.on_close)
            self.root.after(80, self._poll)
            self._fill_profiles()
            d = initial_dir or (self.cfg["recent_dirs"][0] if self.cfg["recent_dirs"] else "")
            if d and os.path.isdir(d):
                self.load_dir(d)

        def px(self, v):
            return int(v * self.scale)

        def _setup_style(self):
            ui = self.cfg["ui"]
            # 保持单文件可移植，样式由本文件内的 apply_theme 提供。
            root = self.root
            px = self.px
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            limit_w, limit_h = sw - px(32), sh - px(100)
            root.minsize(min(px(1040), limit_w), min(px(720), limit_h))
            width = min(px(ui.get("width", 1520)), limit_w)
            height = min(px(ui.get("height", 940)), limit_h)
            root.geometry(f"{width}x{height}+{(sw-width)//2}+{max(0, (sh-height-px(50))//2)}")
            compact = limit_h < px(760)
            self.gap = px(10 if compact else 16)
            for name in ("TkDefaultFont", "TkTextFont", "TkMenuFont", "TkHeadingFont"):
                tkfont.nametofont(name).configure(family="Microsoft YaHei UI", size=10)
            tkfont.nametofont("TkFixedFont").configure(family="Consolas", size=10)
            apply_theme(root, self.scale, compact)
            ttk.Style(root).configure("Prod.TLabel", foreground="#ba1933", font=("Microsoft YaHei UI", 10, "bold"))

        # ---------------------------------------------------- 线程/队列
        def post(self, fn, *args):
            self.q.put((fn, args))

        def _poll(self):
            try:
                while True:
                    fn, args = self.q.get_nowait()
                    try:
                        fn(*args)
                    except Exception:
                        traceback.print_exc()
            except queue.Empty:
                pass
            self.root.after(80, self._poll)

        def bg(self, fn, done=None, fail=None):
            def run():
                try:
                    r = fn()
                except ApiError as e:
                    self.post(fail or self._bg_fail, str(e))
                    return
                except Exception as e:
                    traceback.print_exc()
                    self.post(fail or self._bg_fail, f"{type(e).__name__}: {e}")
                    return
                if done:
                    self.post(done, r)
            threading.Thread(target=run, daemon=True).start()

        def _bg_fail(self, msg):
            self.log(msg, "err")

        # ---------------------------------------------------- 布局
        def _build(self):
            p = self.gap
            top = ttk.Frame(self.root, padding=(p, p, p, 0))
            top.pack(fill="x")
            ttk.Label(top, text="环境").pack(side="left")
            self.prof_var = tk.StringVar()
            self.prof_cb = ttk.Combobox(top, textvariable=self.prof_var, state="readonly", width=18)
            self.prof_cb.pack(side="left", padx=(p, 0))
            self.prof_cb.bind("<<ComboboxSelected>>", lambda e: self.select_profile(self.prof_var.get()))
            ttk.Button(top, text="环境管理…", command=self.manage_profiles).pack(side="left", padx=(self.px(8), 0))
            self.cluster_lbl = ttk.Label(top, text="未配置环境", style="Hint.TLabel")
            ttk.Button(top, text="刷新", command=self.refresh_namespaces).pack(side="right")
            self.ns_var = tk.StringVar()
            self.ns_cb = ttk.Combobox(top, textvariable=self.ns_var, width=20)
            self.ns_cb.pack(side="right", padx=2)
            self.ns_cb.bind("<<ComboboxSelected>>", lambda e: self.on_ns_change())
            self.ns_cb.bind("<Return>", lambda e: self.on_ns_change())
            ttk.Label(top, text="命名空间").pack(side="right", padx=(0, 2))

            self.cluster_lbl.pack(side="left", padx=p, fill="x", expand=True)
            self.nb = ttk.Notebook(self.root)
            self.nb.pack(fill="both", expand=True, padx=p, pady=p)
            self._build_deploy()
            self._build_workloads()
            self._build_config()
            self.nb.bind("<<NotebookTabChanged>>", self.on_tab)

        def _tree(self, parent, cols, show="headings", height=6, select="browse"):
            f = card_frame(parent)
            t = ttk.Treeview(f, columns=[c[0] for c in cols if c[0] != "#0"], show=show, height=height, selectmode=select)
            for cid, text, w in cols:
                if cid == "#0":
                    t.heading("#0", text=text, anchor="w")
                    t.column("#0", width=self.px(w), stretch=w > 100)
                else:
                    t.heading(cid, text=text, anchor="w")
                    t.column(cid, width=self.px(w), stretch=w > 150)
            sb = ttk.Scrollbar(f, orient="vertical", command=t.yview)
            t.configure(yscrollcommand=auto_scroll(sb, t, side="right", fill="y"))
            t.pack(side="left", fill="both", expand=True)
            return f, t

        def _logbox(self, parent, height=10):
            f = card_frame(parent)
            t = tk.Text(f, height=height, wrap="word", spacing3=self.px(3), font="TkFixedFont", state="disabled")
            sb = ttk.Scrollbar(f, orient="vertical", command=t.yview)
            t.configure(yscrollcommand=auto_scroll(sb, t, side="right", fill="y"))
            t.pack(side="left", fill="both", expand=True)
            for tag, color in (("err", "#c00000"), ("ok", "#107010"), ("warn", "#b05a00"), ("info", "#1f4e9c"), ("dim", "#777777")):
                t.tag_configure(tag, foreground=color)
            t.tag_configure("head", foreground="#000000", font=("Consolas", 10, "bold"))
            return f, t

        def _append(self, box, msg, tag=""):
            box.configure(state="normal")
            box.insert("end", time.strftime("%H:%M:%S ") + msg + "\n", tag)
            box.see("end")
            box.configure(state="disabled")

        def log(self, msg, tag=""):
            self._append(self.log_box, msg, tag)

        def _build_deploy(self):
            p = self.px(8)
            tab = ttk.Frame(self.nb, padding=p)
            self.nb.add(tab, text="  部署  ")
            r1 = ttk.Frame(tab)
            r1.pack(fill="x")
            ttk.Label(r1, text="清单目录").pack(side="left")
            self.dir_var = tk.StringVar()
            ttk.Label(r1, textvariable=self.dir_var, anchor="w").pack(side="left", fill="x", expand=True, padx=p)
            ttk.Button(r1, text="切换…", command=self.switch_dir).pack(side="left")
            ttk.Button(r1, text="重新加载", command=lambda: self.load_dir(self.dir_var.get())).pack(side="left", padx=(p, 0))

            r2 = ttk.Frame(tab)
            r2.pack(fill="x", pady=(p, 0))
            ttk.Label(r2, text="方式").pack(side="left")
            self.mode = tk.StringVar(value="full")
            ttk.Radiobutton(r2, text="完整部署（勾选的清单）", variable=self.mode, value="full").pack(side="left", padx=p)
            ttk.Radiobutton(r2, text="仅更新已有工作负载的镜像", variable=self.mode, value="image").pack(side="left")
            self.restart_var = tk.BooleanVar(value=True)
            ttk.Checkbutton(r2, text="ConfigMap/Secret 变化后自动滚动重启", variable=self.restart_var).pack(side="left", padx=p * 2)
            ttk.Label(r2, text="监视超时(秒)").pack(side="left")
            self.timeout_var = tk.IntVar(value=300)
            ttk.Spinbox(r2, from_=30, to=3600, increment=30, textvariable=self.timeout_var, width=6).pack(side="left", padx=2)

            vp = ttk.PanedWindow(tab, orient="vertical")
            vp.pack(fill="both", expand=True, pady=(p, 0))
            hp = ttk.PanedWindow(vp, orient="horizontal")
            vp.add(hp, weight=3)

            left = ttk.Frame(hp)
            hp.add(left, weight=1)
            left.columnconfigure(0, weight=1)
            left.rowconfigure(1, weight=1, uniform="lists")
            left.rowconfigure(3, weight=1, uniform="lists")
            ttk.Label(left, text="清单文件", style="Section.TLabel").grid(row=0, sticky="w")
            f, self.file_tree = self._tree(left, [("#0", "", 48), ("file", "文件", 170), ("docs", "资源", 160)],
                                           show="tree headings", height=2)
            f.grid(row=1, sticky="nsew")
            self.file_tree.bind("<Button-1>", self.on_file_click)
            ttk.Label(left, text="将部署的资源", style="Section.TLabel").grid(row=2, sticky="w", pady=(p, 0))
            f, self.res_tree = self._tree(left, [("kind", "类型", 120), ("name", "名称", 155), ("state", "线上", 70)], height=2)
            f.grid(row=3, sticky="nsew")

            right = ttk.Frame(hp)
            hp.add(right, weight=3)
            bar = ttk.Frame(right)
            bar.pack(fill="x")
            for text, cmd in (("预览 YAML", self.preview_yaml), ("恢复清单值", self.reset_selected),
                              ("所选填入线上值", self.fill_live_selected), ("占位符全部填线上值", self.fill_live_placeholders),
                              ("读取线上值", self.fetch_live)):
                ttk.Button(bar, text=text, command=cmd).pack(side="right", padx=(self.px(8), 0))
            f, self.ptree = self._tree(right, [("#0", "参数", 260), ("val", "本次值", 170), ("file", "清单值", 160),
                                              ("live", "线上值", 160)], show="tree headings", height=4, select="extended")
            self.ptree.tag_configure("need", foreground="#c00000")
            self.ptree.tag_configure("changed", foreground="#1f4ec8")
            self.ptree.tag_configure("differ", background="#fff3c4")
            self.ptree.tag_configure("group", foreground="#444444")
            self.ptree.bind("<Double-1>", lambda e: self.edit_param())
            self.ptree.bind("<<TreeviewSelect>>", self.on_param_select)
            self.pdesc = ttk.Label(right, text="", style="Hint.TLabel", wraplength=self.px(760), justify="left")
            self.pdesc.pack(side="bottom", fill="x", pady=(2, 0))
            f.pack(fill="both", expand=True, pady=(2, 0))

            bottom = ttk.Frame(vp)
            vp.add(bottom, weight=2)
            bb = ttk.Frame(bottom)
            bb.pack(fill="x", pady=(p, 2))
            self.btn_check = ttk.Button(bb, text="检查（不改集群）", command=lambda: self.start_deploy(False))
            self.btn_check.pack(side="left")
            self.btn_deploy = ttk.Button(bb, text="部署", style="Primary.TButton", command=lambda: self.start_deploy(True))
            self.btn_deploy.pack(side="left", padx=p)
            self.btn_stop = ttk.Button(bb, text="停止监视", command=self.cancel.set, state="disabled")
            self.btn_stop.pack(side="left")
            ttk.Button(bb, text="清空日志", command=lambda: self._clear(self.log_box)).pack(side="right")
            f, self.log_box = self._logbox(bottom, 4)
            f.pack(fill="both", expand=True)

        def _clear(self, box):
            box.configure(state="normal")
            box.delete("1.0", "end")
            box.configure(state="disabled")

        # ---------------------------------------------------- 环境
        def _fill_profiles(self):
            names = [p["name"] for p in self.cfg["profiles"]]
            self.prof_cb["values"] = names
            last = self.cfg.get("last_profile")
            if last in names:
                self.select_profile(last)
            elif names:
                self.select_profile(names[0])
            else:
                self.prof_var.set("")
                self.cluster_lbl.configure(text="请在环境管理中添加 Rancher 地址和 API Key", style="Hint.TLabel")

        def get_profile(self, name):
            return next((p for p in self.cfg["profiles"] if p["name"] == name), None)

        def select_profile(self, name):
            prof = self.get_profile(name)
            if not prof:
                return
            self.prof_var.set(name)
            self.profile = prof
            self.cfg["last_profile"] = name
            try:
                token = unseal(prof.get("token", ""))
            except Exception as e:
                token = ""
                self.log(f"Token 解密失败：{e}", "err")
            self.api = KubeApi(prof["server"], token, prof.get("cluster_id", ""), not prof.get("insecure")) if token else None
            label = f"集群：{prof.get('cluster_name') or prof.get('cluster_id') or '(直连)'}"
            if prof.get("prod"):
                label = "【生产环境】 " + label
            self.cluster_lbl.configure(text=label, style="Prod.TLabel" if prof.get("prod") else "TLabel")
            self.live = {}
            self.refresh_namespaces()
            if self.dir:
                self.restore_state()
                self.fetch_live(quiet=True)

        def refresh_namespaces(self):
            if not self.api:
                return
            api = self.api

            def done(names):
                if api is not self.api:
                    return
                self.ns_cb["values"] = names
                self.log(f"已连接 {self.profile['name']}，{len(names)} 个命名空间", "dim")
            self.bg(api.namespaces, done, lambda m: self.log(f"连接 {self.profile['name']} 失败：{m}", "err"))

        def on_ns_change(self):
            self.live = {}
            self.refresh_param_tree()
            if self.dir:
                self.fetch_live(quiet=True)
            if self.nb.index("current") == 1:
                self.wl_refresh()
            elif self.nb.index("current") == 2:
                self.cfg_refresh()

        def manage_profiles(self):
            ProfileDialog(self).run()
            save_config(self.cfg)
            self._fill_profiles()

        # ---------------------------------------------------- 目录与参数
        def switch_dir(self):
            d = DirDialog(self).run()
            save_config(self.cfg)
            if d:
                self.load_dir(d)

        def state_key(self):
            return f"{os.path.normcase(os.path.abspath(self.dir))}|{self.profile['name'] if self.profile else ''}"

        def load_dir(self, d):
            d = (d or "").strip().strip('"')
            if not d or not os.path.isdir(d):
                messagebox.showerror("目录不存在", d or "请选择目录", parent=self.root)
                return
            self.dir = os.path.normpath(os.path.abspath(d))
            self.dir_var.set(self.dir)
            rec = [x for x in self.cfg["recent_dirs"] if os.path.normcase(x) != os.path.normcase(self.dir)]
            self.cfg["recent_dirs"] = [self.dir] + rec[:RECENT_DIRS_MAX - 1]
            self.mfiles = scan_dir(self.dir)
            if not self.mfiles:
                self.log(f"{self.dir} 下没有 yaml 文件", "warn")
            for m in self.mfiles:
                if m.error:
                    self.log(f"读取 {m.rel} 失败：{m.error}", "err")
            self.live = {}
            self.restore_state()
            if self.api:
                self.fetch_live(quiet=True)

        def restore_state(self):
            st = self.cfg["dir_state"].get(self.state_key(), {})
            rels = {m.rel for m in self.mfiles}
            saved = set(st.get("files") or [])
            self.checked = (saved & rels) if saved & rels else default_checked(self.mfiles, bool(self.profile and self.profile.get("prod")))
            ns = st.get("namespace")
            if not ns:
                nss = [d.namespace for m in self.mfiles if m.rel in self.checked for d in m.docs if d.namespace]
                ns = nss[0] if nss else (self.ns_var.get() or "default")
            self.ns_var.set(ns)
            self.rebuild_params(st.get("values") or {})

        def rebuild_params(self, saved=None):
            old = {pid: p for pid, p in self.params.items()}
            files = [m for m in self.mfiles if m.rel in self.checked]
            self.params = build_params(files)
            for pid, p in self.params.items():
                if pid in old:
                    p.value, p.restored = old[pid].value, old[pid].restored
                elif saved and pid in saved:
                    sv = saved[pid]
                    if p.kind == "ph" or sv.get("f") == p.file_value:
                        p.value, p.restored = sv.get("v", p.value), sv.get("v") != p.file_value
            self.apply_live_values()
            self.refresh_files()
            self.refresh_param_tree()

        def refresh_files(self):
            t = self.file_tree
            t.delete(*t.get_children())
            for m in self.mfiles:
                docs = ", ".join(f"{d.kind}" for d in m.docs) or ("读取失败" if m.error else "空")
                t.insert("", "end", iid=m.rel, text="☑" if m.rel in self.checked else "☐", values=(m.rel, docs))
            rt = self.res_tree
            rt.delete(*rt.get_children())
            for m in self.mfiles:
                if m.rel not in self.checked:
                    continue
                for di, d in enumerate(m.docs):
                    live = self.live.get((m.rel, di), "?")
                    state = "未读取" if live == "?" else ("存在" if live else "不存在")
                    rt.insert("", "end", values=(d.kind, d.name, state))

        def on_file_click(self, ev):
            iid = self.file_tree.identify_row(ev.y)
            if not iid:
                return
            if iid in self.checked:
                self.checked.discard(iid)
            else:
                self.checked.add(iid)
            self.rebuild_params()
            if self.api:
                self.fetch_live(quiet=True)
            return "break"

        def refresh_param_tree(self):
            t = self.ptree
            sel = t.selection()
            t.delete(*t.get_children())
            groups = {}
            for p in self.params.values():
                g = groups.get(p.group)
                if g is None:
                    g = groups[p.group] = t.insert("", "end", iid="g:" + p.group, text=p.group, open=True, tags=("group",))
                tags = []
                if p.kind == "ph" and not p.value:
                    tags.append("need")
                elif p.value != p.file_value:
                    tags.append("changed")
                if p.live is not None and p.live != p.value:
                    tags.append("differ")
                label = p.label if p.kind == "entry" else p.pid[3:]
                t.insert(g, "end", iid=p.pid, text=label,
                         values=(self._short(p.value) + ("  (上次)" if p.restored and p.value != p.file_value else ""),
                                 self._short(p.file_value) if p.kind == "entry" else "",
                                 self._short(p.live) if p.live is not None else ""), tags=tags)
            keep = [s for s in sel if t.exists(s)]
            if keep:
                t.selection_set(keep)

        @staticmethod
        def _short(v):
            if v is None:
                return ""
            v = str(v)
            if "\n" in v:
                lines = v.split("\n")
                return lines[0][:60] + f" …（{len(lines)} 行）"
            return v if len(v) <= 90 else v[:88] + "…"

        def on_param_select(self, _e=None):
            s = self.ptree.selection()
            p = self.params.get(s[0]) if s else None
            if not p:
                self.pdesc.configure(text="")
                return
            where = ""
            if p.kind == "ph":
                where = "出现在：" + "、".join(sorted({f"{mf.rel}:{e.line + 1}" for mf, _, e in p.occ}))
            else:
                where = f"{p.ref[0].rel}:{p.ref[2].line + 1}"
            self.pdesc.configure(text=(p.desc + "    " if p.desc else "") + where)

        def selected_params(self):
            out = []
            for s in self.ptree.selection():
                if s in self.params:
                    out.append(self.params[s])
                elif s.startswith("g:"):
                    out += [self.params[c] for c in self.ptree.get_children(s) if c in self.params]
            return out

        def edit_param(self):
            s = self.ptree.selection()
            p = self.params.get(s[0]) if s else None
            if not p:
                return
            v = ParamDialog(self, p).run()
            if v is not None:
                p.value = v
                p.restored = False
                self.refresh_param_tree()

        def reset_selected(self):
            for p in self.selected_params():
                if p.kind == "entry":
                    p.value = p.file_value
                    p.restored = False
            self.refresh_param_tree()

        def fill_live_selected(self):
            n = 0
            for p in self.selected_params():
                if p.live is not None:
                    p.value, p.restored = p.live, False
                    n += 1
            if not n:
                self.log("所选参数没有线上值（先点「读取线上值」，或线上资源不存在）", "warn")
            self.refresh_param_tree()

        def fill_live_placeholders(self):
            n = 0
            for p in self.params.values():
                if p.kind == "ph" and p.live:
                    p.value, p.restored = p.live, False
                    n += 1
            self.log(f"已用线上值填写 {n} 个占位符" if n else "没有可用的线上值（线上资源不存在或尚未读取）",
                     "info" if n else "warn")
            self.refresh_param_tree()

        def fetch_live(self, quiet=False):
            if not self.api or not self.dir:
                if not quiet:
                    self.log("请先选择环境和目录", "warn")
                return
            api, ns = self.api, self.ns_var.get().strip()
            files = [m for m in self.mfiles if m.rel in self.checked]
            docs = [(m.rel, di, d) for m in files for di, d in enumerate(m.docs)]

            def work():
                out = {}
                for rel, di, d in docs:
                    if not (d.api_version and d.kind and d.name):
                        continue
                    try:
                        out[(rel, di)] = api.get(d.api_version, d.kind, ns if d.namespace else ns, d.name)
                    except ApiError as e:
                        if e.status not in (403, 404):
                            raise
                        out[(rel, di)] = None
                return out

            def done(live):
                if api is not self.api or ns != self.ns_var.get().strip():
                    return
                self.live = live
                self.apply_live_values()
                self.refresh_files()
                self.refresh_param_tree()
                n = sum(1 for v in live.values() if v)
                self.log(f"已读取线上状态：{n}/{len(live)} 个资源已存在于 {ns}", "dim")
            self.bg(work, done)

        def apply_live_values(self):
            for p in self.params.values():
                p.live = None
                if p.kind == "entry":
                    mf, di, e = p.ref
                    obj = self.live.get((mf.rel, di))
                    if obj:
                        p.live = live_str(live_get(obj, e.path, mf.docs[di]))
                else:
                    for mf, di, e in p.occ:
                        obj = self.live.get((mf.rel, di))
                        if obj:
                            v = ph_extract(e.value, p.pid[3:], live_str(live_get(obj, e.path, mf.docs[di])))
                            if v is not None:
                                p.live = v
                                break

        def render(self):
            ns = self.ns_var.get().strip()
            files = [m for m in self.mfiles if m.rel in self.checked]
            return render_all(files, self.params, ns)

        def preview_yaml(self):
            if not self.dir:
                return
            try:
                rdocs = self.render()
            except Exception as e:
                messagebox.showerror("渲染失败", str(e), parent=self.root)
                return
            text = "\n---\n".join(f"# ===== {r.rel}  {r.key}\n" + r.text.strip("\n") for r in rdocs)
            TextDialog(self, "预览渲染后的 YAML（只读，按部署顺序）", text).run()

        def save_state(self):
            self.cfg["dir_state"][self.state_key()] = {
                "files": sorted(self.checked),
                "namespace": self.ns_var.get().strip(),
                "values": {pid: {"v": p.value, "f": p.file_value} for pid, p in self.params.items()
                           if p.kind == "ph" and p.value or p.kind == "entry" and p.value != p.file_value},
            }
            save_config(self.cfg)

        # ---------------------------------------------------- 部署
        def set_deploying(self, on):
            self.deploying = on
            self.btn_check.configure(state="disabled" if on else "normal")
            self.btn_deploy.configure(state="disabled" if on else "normal")
            self.btn_stop.configure(state="normal" if on else "disabled")

        def start_deploy(self, apply):
            if self.deploying:
                return
            if not self.api:
                messagebox.showwarning("未配置环境", "请先在「环境管理」里配置 Rancher 地址、API Key 和集群。", parent=self.root)
                return
            ns = self.ns_var.get().strip()
            if not re.match(r"^[a-z0-9]([-a-z0-9]{0,61}[a-z0-9])?$", ns):
                messagebox.showwarning("命名空间", "请填写合法的命名空间名。", parent=self.root)
                return
            if not self.checked:
                messagebox.showwarning("没有清单", "请先选择目录并勾选要部署的文件。", parent=self.root)
                return
            need = [p.pid[3:] for p in self.params.values() if p.kind == "ph" and not p.value]
            if need:
                messagebox.showwarning("占位符未填写", "以下占位符还没有填写：\n\n" + "\n".join(need) +
                                       "\n\n可点「读取线上值」后「占位符全部填线上值」，或双击逐个填写。", parent=self.root)
                return
            try:
                rdocs = self.render()
            except Exception as e:
                messagebox.showerror("渲染失败", str(e), parent=self.root)
                return
            mode = self.mode.get()
            self._warn_ns_refs(rdocs, ns)
            self.set_deploying(True)
            self.cancel.clear()
            prof = self.profile
            self.log(f"===== {'部署' if apply else '检查'}：{prof['name']} / {ns} / {'仅更新镜像' if mode == 'image' else '完整部署'}"
                     f"  {len(rdocs)} 个资源", "head")
            logf = lambda m, t="": self.post(self.log, m, t)
            api = self.api

            def phase1():
                d = Deployer(api, ns, rdocs, logf, self.cancel)
                ok = d.precheck(mode)
                if ok and mode == "full":
                    ok = d.dry_run()
                return d, ok

            self.bg(phase1, lambda r: self._after_check(r, apply, mode), self._deploy_fail)

        def _warn_ns_refs(self, rdocs, ns):
            olds = {d.namespace for m in self.mfiles if m.rel in self.checked for d in m.docs if d.namespace} - {ns}
            for old in olds:
                hits = [r.key for r in rdocs
                        if re.search(rf"\.{re.escape(old)}\b(?!-)", "\n".join(e.value for e in r.doc.entries))]
                if hits:
                    self.log(f"! 命名空间已从 {old} 改为 {ns}，但 {', '.join(hits)} 中仍有「.{old}」形式的地址，请确认", "warn")

        def _deploy_fail(self, msg):
            self.log("✗ " + msg, "err")
            self.set_deploying(False)

        def _after_check(self, r, apply, mode):
            d, ok = r
            if not ok:
                self.log("✗ 检查未通过，未对集群做任何修改", "err")
                self.set_deploying(False)
                return
            if not apply:
                self.log("✓ 检查通过（服务端 dry-run 已校验，集群未修改）", "ok")
                self.set_deploying(False)
                return
            if mode == "image" and not d.image_plans:
                self.set_deploying(False)
                return
            project = None
            if d.ns_missing:
                res = NamespaceDialog(self, d.ns, d.projects).run()
                if res is None:
                    self.log("已取消", "warn")
                    self.set_deploying(False)
                    return
                project = res or None
            if not ConfirmDialog(self, d, mode).run():
                self.log("已取消", "warn")
                self.set_deploying(False)
                return
            restart, timeout = self.restart_var.get(), max(30, int(self.timeout_var.get() or 300))

            def phase2():
                if d.ns_missing:
                    d.create_namespace(project)
                works = d.update_images() if mode == "image" else d.apply_all(restart)
                self.post(self.save_state)
                return d.watch(works, timeout)

            def done(ok):
                self.log("===== 部署完成" if ok else "===== 部署结束，但有未完成/失败的发布，请查看上方日志", "ok" if ok else "err")
                self.set_deploying(False)
                self.fetch_live(quiet=True)
            self.bg(phase2, done, self._deploy_fail)

        # ---------------------------------------------------- 工作负载页
        def _build_workloads(self):
            p = self.px(6)
            tab = ttk.Frame(self.nb, padding=p)
            self.nb.add(tab, text="  工作负载  ")
            bar = ttk.Frame(tab)
            bar.pack(fill="x")
            for text, cmd in (("刷新", self.wl_refresh), ("滚动重启", self.wl_restart), ("回滚…", self.wl_rollback),
                              ("修改镜像…", self.wl_set_image), ("伸缩副本…", self.wl_scale), ("监视发布", self.wl_watch)):
                ttk.Button(bar, text=text, command=cmd).pack(side="left", padx=(0, p))
            vp = ttk.PanedWindow(tab, orient="vertical")
            vp.pack(fill="both", expand=True, pady=(p, 0))
            f, self.wl_tree = self._tree(vp, [("kind", "类型", 90), ("name", "名称", 200), ("ready", "就绪", 70),
                                             ("images", "镜像", 420), ("updated", "更新时间", 110)], height=4)
            vp.add(f, weight=2)
            self.wl_tree.bind("<<TreeviewSelect>>", lambda e: self.wl_pods())
            mid = ttk.Frame(vp)
            vp.add(mid, weight=2)
            f, self.pod_tree = self._tree(mid, [("name", "Pod", 280), ("status", "状态", 150), ("ready", "就绪", 60),
                                               ("restarts", "重启", 60), ("node", "节点", 140), ("age", "存活", 70)], height=3)
            self.pod_tree.bind("<<TreeviewSelect>>", lambda e: self.wl_pod_selected())
            lb = ttk.Frame(mid)
            lb.pack(side="bottom", fill="x", pady=(p, 0))
            f.pack(fill="both", expand=True)
            ttk.Label(lb, text="容器").pack(side="left")
            self.ct_var = tk.StringVar()
            self.ct_cb = ttk.Combobox(lb, textvariable=self.ct_var, state="readonly", width=24)
            self.ct_cb.pack(side="left", padx=p)
            ttk.Label(lb, text="行数").pack(side="left")
            self.tail_var = tk.IntVar(value=300)
            ttk.Spinbox(lb, from_=50, to=5000, increment=50, textvariable=self.tail_var, width=6).pack(side="left", padx=p)
            self.prev_var = tk.BooleanVar(value=False)
            ttk.Checkbutton(lb, text="上一次运行（崩溃前）", variable=self.prev_var).pack(side="left")
            ttk.Button(lb, text="查看日志", command=self.wl_logs).pack(side="left", padx=p)
            ttk.Button(lb, text="清空", command=lambda: self._clear(self.wl_log)).pack(side="right")
            f, self.wl_log = self._logbox(vp, 5)
            vp.add(f, weight=3)

        def on_tab(self, _e=None):
            i = self.nb.index("current")
            if i == 1 and not self.wl_tree.get_children():
                self.wl_refresh()
            elif i == 2:
                self.cfg_refresh()

        def wlog(self, msg, tag=""):
            self._append(self.wl_log, msg, tag)

        def _need_api(self):
            if not self.api:
                messagebox.showwarning("未配置环境", "请先配置并选择环境。", parent=self.root)
                return False
            return True

        def wl_refresh(self):
            if not self.api:
                return
            api, ns = self.api, self.ns_var.get().strip()

            def work():
                out = []
                for kind in WORKLOAD_KINDS:
                    out += [(kind, o) for o in api.list("apps/v1", kind, ns)]
                return out

            def done(items):
                t = self.wl_tree
                sel = t.selection()
                t.delete(*t.get_children())
                self.wl_objs = {}
                for kind, o in sorted(items, key=lambda x: x[1]["metadata"]["name"]):
                    iid = f"{kind}/{o['metadata']['name']}"
                    self.wl_objs[iid] = (kind, o)
                    st, sp = o.get("status") or {}, o.get("spec") or {}
                    if kind == "DaemonSet":
                        ready = f"{st.get('numberReady', 0)}/{st.get('desiredNumberScheduled', 0)}"
                    else:
                        ready = f"{st.get('readyReplicas', 0)}/{sp.get('replicas', st.get('replicas', 0))}"
                    imgs = ", ".join(short_image(c.get("image")) for c in pod_spec(o).get("containers") or [])
                    times = [c.get("lastUpdateTime") for c in st.get("conditions") or [] if c.get("lastUpdateTime")]
                    t.insert("", "end", iid=iid, values=(kind, o["metadata"]["name"], ready, imgs,
                                                         fmt_ts(max(times) if times else o["metadata"].get("creationTimestamp"))))
                if sel and t.exists(sel[0]):
                    t.selection_set(sel[0])
            self.bg(work, done, lambda m: self.wlog(m, "err"))

        def wl_sel(self):
            s = self.wl_tree.selection()
            if not s or s[0] not in self.wl_objs:
                messagebox.showinfo("提示", "请先选择一个工作负载。", parent=self.root)
                return None
            return self.wl_objs[s[0]]

        def wl_pods(self):
            s = self.wl_tree.selection()
            if not s or s[0] not in self.wl_objs or not self.api:
                return
            kind, o = self.wl_objs[s[0]]
            api, ns = self.api, self.ns_var.get().strip()
            sel = selector_str(((o.get("spec") or {}).get("selector") or {}).get("matchLabels"))

            def done(pods):
                t = self.pod_tree
                t.delete(*t.get_children())
                self.pod_objs = {}
                for pod in sorted(pods, key=lambda x: x["metadata"].get("creationTimestamp", ""), reverse=True):
                    nm = pod["metadata"]["name"]
                    self.pod_objs[nm] = pod
                    st = pod.get("status") or {}
                    css = st.get("containerStatuses") or []
                    status = st.get("phase", "")
                    for cs in (st.get("initContainerStatuses") or []) + css:
                        w = (cs.get("state") or {}).get("waiting")
                        if w and w.get("reason") not in (None, "PodInitializing"):
                            status = w["reason"]
                            break
                    if pod["metadata"].get("deletionTimestamp"):
                        status = "Terminating"
                    t.insert("", "end", iid=nm, values=(nm, status, f"{sum(1 for c in css if c.get('ready'))}/{len(css)}",
                                                        sum(c.get("restartCount", 0) for c in css),
                                                        (pod.get("spec") or {}).get("nodeName", ""),
                                                        age(pod["metadata"].get("creationTimestamp"))))
                kids = t.get_children()
                if kids:
                    t.selection_set(kids[0])
            self.bg(lambda: api.list("v1", "Pod", ns, selector=sel), done, lambda m: self.wlog(m, "err"))

        def wl_pod_selected(self):
            s = self.pod_tree.selection()
            pod = getattr(self, "pod_objs", {}).get(s[0]) if s else None
            if not pod:
                return
            sp = pod.get("spec") or {}
            names = [c["name"] for c in sp.get("containers") or []] + [c["name"] + "（初始化）" for c in sp.get("initContainers") or []]
            self.ct_cb["values"] = names
            if self.ct_var.get() not in names:
                self.ct_var.set(names[0] if names else "")

        def wl_logs(self):
            s = self.pod_tree.selection()
            if not s or not self.api:
                return
            pod, ct = s[0], self.ct_var.get().replace("（初始化）", "")
            api, ns, tail, prev = self.api, self.ns_var.get().strip(), int(self.tail_var.get() or 300), self.prev_var.get()

            def done(text):
                self.wlog(f"===== {pod} / {ct}{'（上一次运行）' if prev else ''}  最后 {tail} 行", "head")
                box = self.wl_log
                box.configure(state="normal")
                box.insert("end", text if text.endswith("\n") or not text else text + "\n")
                box.see("end")
                box.configure(state="disabled")
            self.bg(lambda: api.pod_log(ns, pod, ct, tail, prev), done, lambda m: self.wlog(m, "err"))

        def _wl_action(self, desc, fn):
            api, ns = self.api, self.ns_var.get().strip()
            self.wlog(desc + " …", "info")
            self.bg(lambda: fn(api, ns), lambda r: (self.wlog(r or "✓ 完成", "ok"), self.wl_refresh()),
                    lambda m: self.wlog("✗ " + m, "err"))

        def _confirm_prod(self, text):
            extra = "\n\n【注意：这是生产环境】" if self.profile and self.profile.get("prod") else ""
            return messagebox.askyesno("确认", text + extra, parent=self.root,
                                       icon="warning" if extra else "question")

        def wl_restart(self):
            w = self.wl_sel()
            if not w:
                return
            kind, o = w
            nm = o["metadata"]["name"]
            if self._confirm_prod(f"滚动重启 {kind}/{nm}？\n（逐个替换 Pod，配置/密钥改动后用这个生效）"):
                self._wl_action(f"滚动重启 {kind}/{nm}",
                                lambda api, ns: (api.patch("apps/v1", kind, ns, nm, restart_body(), "strategic"),
                                                 f"✓ 已触发 {kind}/{nm} 滚动重启，可点「监视发布」查看进度")[1])

        def wl_rollback(self):
            w = self.wl_sel()
            if not w:
                return
            kind, o = w
            if kind != "Deployment":
                messagebox.showinfo("提示", "目前只支持 Deployment 回滚。", parent=self.root)
                return
            api, ns, nm = self.api, self.ns_var.get().strip(), o["metadata"]["name"]

            def done(revs):
                if len(revs) < 2:
                    messagebox.showinfo("回滚", "没有可回滚的历史版本。", parent=self.root)
                    return
                cur = int((o["metadata"].get("annotations") or {}).get("deployment.kubernetes.io/revision", "0") or 0)
                rs = RollbackDialog(self, nm, revs, cur).run()
                if rs is None:
                    return
                if self._confirm_prod(f"把 {nm} 回滚到版本 {rs[0]}？\n镜像：{', '.join(rs[2])}"):
                    self._wl_action(f"回滚 {nm} 到版本 {rs[0]}",
                                    lambda api, ns: (api.patch("apps/v1", "Deployment", ns, nm, rollback_ops(rs[1]), "json"),
                                                     f"✓ 已回滚 {nm} 到版本 {rs[0]}，可点「监视发布」查看进度")[1])
            self.bg(lambda: list_revisions(api, ns, o), done, lambda m: self.wlog(m, "err"))

        def wl_set_image(self):
            w = self.wl_sel()
            if not w:
                return
            kind, o = w
            nm = o["metadata"]["name"]
            res = ImageDialog(self, o).run()
            if not res:
                return
            ops = []
            for lst, idx, old, new in res:
                p = f"/spec/template/spec/{lst}/{idx}/image"
                ops += [{"op": "test", "path": p, "value": old}, {"op": "replace", "path": p, "value": new}]
            if self._confirm_prod(f"修改 {kind}/{nm} 的镜像：\n" + "\n".join(f"{old} → {new}" for _, _, old, new in res)):
                self._wl_action(f"修改 {nm} 镜像", lambda api, ns: (api.patch("apps/v1", kind, ns, nm, ops, "json"),
                                                                  f"✓ 已修改 {nm} 镜像，可点「监视发布」查看进度")[1])

        def wl_scale(self):
            w = self.wl_sel()
            if not w:
                return
            kind, o = w
            if kind == "DaemonSet":
                messagebox.showinfo("提示", "DaemonSet 没有副本数。", parent=self.root)
                return
            nm = o["metadata"]["name"]
            cur = (o.get("spec") or {}).get("replicas", 1)
            n = AskDialog(self, "伸缩副本", f"{nm} 当前副本数 {cur}，改为：", cur, (0, 200)).run()
            if n is None or n == cur:
                return
            api, ns = self.api, self.ns_var.get().strip()

            def work(api, ns):
                hpas = [h for h in api.list("autoscaling/v2", "HorizontalPodAutoscaler", ns)
                        if ((h.get("spec") or {}).get("scaleTargetRef") or {}).get("name") == nm]
                api.patch("apps/v1", kind, ns, nm, {"spec": {"replicas": n}}, "merge")
                return f"✓ {nm} 副本数已改为 {n}" + ("（注意：存在 HPA，副本数会被 HPA 重新调整）" if hpas else "")
            if self._confirm_prod(f"把 {kind}/{nm} 副本数从 {cur} 改为 {n}？"):
                self._wl_action(f"伸缩 {nm}", work)

        def wl_watch(self):
            w = self.wl_sel()
            if not w:
                return
            kind, o = w
            api, ns = self.api, self.ns_var.get().strip()
            r = RDoc("", 0, f"apiVersion: apps/v1\nkind: {kind}\nmetadata:\n  name: {o['metadata']['name']}\n", ns)
            d = Deployer(api, ns, [r], lambda m, t="": self.post(self.wlog, m, t), self.cancel)
            self.cancel.clear()
            self.bg(lambda: d.watch([r], max(30, int(self.timeout_var.get() or 300))), lambda ok: self.wl_refresh(),
                    lambda m: self.wlog(m, "err"))

        # ---------------------------------------------------- 配置与密钥页
        def _build_config(self):
            p = self.px(6)
            tab = ttk.Frame(self.nb, padding=p)
            self.nb.add(tab, text="  配置与密钥  ")
            bar = ttk.Frame(tab)
            bar.pack(fill="x")
            for text, cmd in (("刷新", self.cfg_refresh), ("新建 Secret…", lambda: self.cfg_new("Secret")),
                              ("新建 ConfigMap…", lambda: self.cfg_new("ConfigMap")),
                              ("新建镜像仓库密钥…", self.cfg_registry)):
                ttk.Button(bar, text=text, command=cmd).pack(side="left", padx=(0, p))
            self.cfg_show = tk.BooleanVar(value=False)
            ttk.Checkbutton(bar, text="显示 Secret 的值", variable=self.cfg_show,
                            command=self.cfg_show_keys).pack(side="right")
            hp = ttk.PanedWindow(tab, orient="horizontal")
            hp.pack(fill="both", expand=True, pady=(p, 0))
            f, self.cfg_tree = self._tree(hp, [("kind", "类型", 80), ("name", "名称", 220), ("keys", "键数", 50),
                                              ("note", "说明", 200)], height=16)
            hp.add(f, weight=2)
            self.cfg_tree.tag_configure("missing", foreground="#c00000")
            self.cfg_tree.bind("<<TreeviewSelect>>", lambda e: self.cfg_load())
            right = ttk.Frame(hp)
            hp.add(right, weight=3)
            self.cfg_title = ttk.Label(right, text="选择左侧的 ConfigMap / Secret", font=("Microsoft YaHei UI", 10, "bold"))
            self.cfg_title.pack(anchor="w")
            f, self.key_tree = self._tree(right, [("key", "键", 200), ("val", "值", 340), ("note", "状态", 120)],
                                          height=14, select="extended")
            self.key_tree.tag_configure("dirty", foreground="#1f4ec8")
            self.key_tree.tag_configure("missing", foreground="#c00000")
            self.key_tree.bind("<Double-1>", lambda e: self.cfg_edit_key())
            kb = ttk.Frame(right)
            kb.pack(side="bottom", fill="x", pady=(p, 0))
            for text, cmd in (("添加或修改键…", self.cfg_edit_key), ("删除键", self.cfg_del_key),
                              ("批量导入…", self.cfg_import)):
                ttk.Button(kb, text=text, command=cmd).pack(side="left", padx=(0, p))
            ttk.Button(kb, text="保存到集群", style="Primary.TButton", command=self.cfg_save).pack(side="right")
            ttk.Button(kb, text="放弃修改", command=self.cfg_load).pack(side="right", padx=p)
            f.pack(fill="both", expand=True, pady=(2, 0))

        def manifest_refs(self):
            if not self.dir or not self.checked:
                return {}
            try:
                rdocs = self.render()
            except Exception:
                return {}
            refs = {}
            defined = {(r.kind, r.name) for r in rdocs}
            for r in rdocs:
                for k, v in collect_refs(r.obj).items():
                    if k in defined:
                        continue
                    x = refs.setdefault(k, {"keys": set(), "optional": True, "users": set()})
                    x["keys"] |= v["keys"]
                    x["optional"] = x["optional"] and v["optional"]
                    x["users"].add(r.name)
            return refs

        def cfg_refresh(self):
            if not self.api:
                return
            api, ns = self.api, self.ns_var.get().strip()
            refs = self.manifest_refs()

            def work():
                cms = api.list("v1", "ConfigMap", ns)
                try:
                    secs, err = api.list("v1", "Secret", ns), ""
                except ApiError as e:
                    secs, err = [], str(e)
                return cms, secs, err

            def done(r):
                cms, secs, err = r
                self.cfg_objs = {}
                t = self.cfg_tree
                t.delete(*t.get_children())
                for kind, items in (("ConfigMap", cms), ("Secret", secs)):
                    for o in sorted(items, key=lambda x: x["metadata"]["name"]):
                        nm = o["metadata"]["name"]
                        if kind == "ConfigMap" and nm == "kube-root-ca.crt" or o.get("type") in HIDDEN_SECRET_TYPES:
                            continue
                        self.cfg_objs[(kind, nm)] = o
                        note = []
                        if (kind, nm) in refs:
                            miss = refs[(kind, nm)]["keys"] - set((o.get("data") or {}).keys())
                            note.append("清单引用" + (f"，缺少 {len(miss)} 个键" if miss else ""))
                        if kind == "Secret" and o.get("type") not in (None, "Opaque"):
                            note.append(o.get("type"))
                        t.insert("", "end", iid=f"{kind}/{nm}", values=(kind, nm, len(o.get("data") or {}), "；".join(note)),
                                 tags=("missing",) if any("缺少" in x for x in note) else ())
                for (kind, nm), v in sorted(refs.items()):
                    if (kind, nm) not in self.cfg_objs and not t.exists(f"{kind}/{nm}"):
                        t.insert("", 0, iid=f"{kind}/{nm}", values=(kind, nm, "", "清单引用，集群中不存在" +
                                                                    ("（optional）" if v["optional"] else "")), tags=("missing",))
                if err:
                    self.log(f"读取 Secret 列表失败：{err}", "warn")
                self.cfg_refs = refs
            self.bg(work, done)

        def cfg_load(self):
            s = self.cfg_tree.selection()
            if not s:
                return
            kind, nm = s[0].split("/", 1)
            o = getattr(self, "cfg_objs", {}).get((kind, nm))
            data, binary = {}, set()
            for k, v in ((o or {}).get("data") or {}).items():
                if kind == "Secret":
                    try:
                        data[k] = base64.b64decode(v).decode("utf-8")
                    except (ValueError, UnicodeDecodeError):
                        binary.add(k)
                        data[k] = f"<二进制 {len(base64.b64decode(v))} 字节>"
                else:
                    data[k] = v
            self.cfg_cur = {"kind": kind, "name": nm, "exists": o is not None, "orig": dict(data), "data": data,
                            "binary": binary, "type": (o or {}).get("type") or "Opaque",
                            "need": (getattr(self, "cfg_refs", {}).get((kind, nm)) or {}).get("keys", set())}
            self.cfg_show_keys()

        def cfg_show_keys(self):
            c = self.cfg_cur
            t = self.key_tree
            t.delete(*t.get_children())
            if not c:
                return
            self.cfg_title.configure(text=f"{c['kind']} {c['name']}" + ("" if c["exists"] else "（尚未创建）"))
            show = c["kind"] == "ConfigMap" or self.cfg_show.get()
            for k in sorted(set(c["data"]) | set(c["orig"]) | set(c["need"])):
                if k in c["data"]:
                    v = c["data"][k]
                    note = "新增" if k not in c["orig"] else ("已修改" if v != c["orig"][k] else "")
                    tags = ("dirty",) if note else ()
                    shown = (self._short(v) if show or k in c["binary"] else "••••••") if v != "" else "(空)"
                elif k in c["orig"]:
                    note, tags, shown = "将删除", ("dirty",), ""
                else:
                    note, tags, shown = "清单引用，缺少", ("missing",), ""
                t.insert("", "end", iid=k, values=(k, shown, note), tags=tags)

        def cfg_new(self, kind):
            if not self._need_api():
                return
            nm = AskDialog(self, f"新建 {kind}", "名称（小写字母、数字、- 和 .）：").run()
            if not nm:
                return
            nm = nm.strip()
            if not re.match(r"^[a-z0-9]([-a-z0-9.]{0,251}[a-z0-9])?$", nm):
                messagebox.showerror("名称不合法", nm, parent=self.root)
                return
            need = (getattr(self, "cfg_refs", {}).get((kind, nm)) or {}).get("keys", set())
            self.cfg_cur = {"kind": kind, "name": nm, "exists": (kind, nm) in getattr(self, "cfg_objs", {}),
                            "orig": {}, "data": {}, "binary": set(), "type": "Opaque", "need": need}
            if self.cfg_cur["exists"]:
                self.cfg_tree.selection_set(f"{kind}/{nm}")
                return
            self.cfg_show_keys()

        def cfg_edit_key(self):
            c = self.cfg_cur
            if not c:
                return
            s = self.key_tree.selection()
            k = s[0] if s else ""
            if k in c["binary"]:
                messagebox.showinfo("提示", "二进制值不能在这里编辑。", parent=self.root)
                return
            res = KeyDialog(self, k, c["data"].get(k, "")).run()
            if res:
                nk, nv = res
                if k and nk != k and k in c["data"]:
                    del c["data"][k]
                c["data"][nk] = nv
                self.cfg_show_keys()

        def cfg_del_key(self):
            c = self.cfg_cur
            if not c:
                return
            for k in self.key_tree.selection():
                c["data"].pop(k, None)
            self.cfg_show_keys()

        def cfg_import(self):
            c = self.cfg_cur
            if not c:
                messagebox.showinfo("提示", "请先选择或新建一个 ConfigMap / Secret。", parent=self.root)
                return
            text = TextDialog(self, "批量导入：每行 KEY=VALUE（也支持 --from-literal=KEY=VALUE、export KEY=VALUE）", "",
                              editable=True).run()
            if not text:
                return
            try:
                kv = parse_dotenv(text)
            except ValueError as e:
                messagebox.showerror("格式错误", str(e), parent=self.root)
                return
            c["data"].update(kv)
            self.cfg_show_keys()

        def cfg_save(self):
            c = self.cfg_cur
            if not c or not self._need_api():
                return
            adds = {k: v for k, v in c["data"].items() if k not in c["binary"] and c["orig"].get(k) != v}
            dels = [k for k in c["orig"] if k not in c["data"]]
            if not adds and not dels and c["exists"]:
                messagebox.showinfo("提示", "没有修改。", parent=self.root)
                return
            text = (f"{'修改' if c['exists'] else '创建'} {c['kind']} {c['name']}（命名空间 {self.ns_var.get().strip()}）\n\n"
                    + ("新增/修改键：" + ", ".join(sorted(adds)) + "\n" if adds else "")
                    + ("删除键：" + ", ".join(sorted(dels)) if dels else ""))
            if not self._confirm_prod(text):
                return
            api, ns, kind, nm = self.api, self.ns_var.get().strip(), c["kind"], c["name"]
            field = "stringData" if kind == "Secret" else "data"

            def work():
                if c["exists"]:
                    body = {field: dict(adds)}
                    if dels:
                        body.setdefault("data", {}).update({k: None for k in dels})
                    api.patch("v1", kind, ns, nm, body, "merge")
                else:
                    body = {"apiVersion": "v1", "kind": kind, "metadata": {"name": nm}, field: dict(c["data"])}
                    if kind == "Secret":
                        body["type"] = "Opaque"
                    api.create("v1", kind, ns, body)
                users = []
                for wk in WORKLOAD_KINDS:
                    for o in api.list("apps/v1", wk, ns):
                        if (kind, nm) in collect_refs(pod_spec(o)):
                            users.append((wk, o["metadata"]["name"]))
                return users

            def done(users):
                self.log(f"✓ 已保存 {kind} {nm}", "ok")
                self.cfg_refresh()
                self.root.after(300, lambda: (self.cfg_tree.exists(f"{kind}/{nm}") and self.cfg_tree.selection_set(f"{kind}/{nm}")))
                if users and c["exists"] and messagebox.askyesno(
                        "滚动重启", f"已保存。以下工作负载引用了 {nm}，需要滚动重启才会读取新值：\n\n"
                        + "\n".join(f"{k}/{n}" for k, n in users) + "\n\n现在滚动重启？", parent=self.root):
                    for k, n in users:
                        self.bg(lambda k=k, n=n: api.patch("apps/v1", k, ns, n, restart_body(), "strategic"),
                                lambda _r, n=n: self.log(f"✓ 已触发 {n} 滚动重启", "ok"))
            self.ensure_ns(lambda: self.bg(work, done, lambda m: messagebox.showerror("保存失败", m, parent=self.root)))

        def ensure_ns(self, then):
            """命名空间不存在时先询问并创建（可选 Rancher 项目），再执行 then（主线程）。"""
            api, ns = self.api, self.ns_var.get().strip()

            def work():
                if api.get("v1", "Namespace", "", ns) is not None:
                    return None
                try:
                    return api.projects() if api.cid else []
                except ApiError:
                    return []

            def done(projects):
                if projects is None:
                    then()
                    return
                res = NamespaceDialog(self, ns, projects).run()
                if res is None:
                    return
                d = Deployer(api, ns, [], lambda m, t="": self.post(self.log, m, t))
                self.bg(lambda: d.create_namespace(res or None), lambda _r: (self.refresh_namespaces(), then()),
                        lambda m: messagebox.showerror("创建命名空间失败", m, parent=self.root))
            self.bg(work, done, lambda m: messagebox.showerror("读取命名空间失败", m, parent=self.root))

        def cfg_registry(self):
            if not self._need_api():
                return
            res = RegistryDialog(self).run()
            if not res:
                return
            nm, server, user, pw = res
            auth = base64.b64encode(f"{user}:{pw}".encode()).decode()
            cfgjson = json.dumps({"auths": {server: {"username": user, "password": pw, "auth": auth}}})
            data = {".dockerconfigjson": base64.b64encode(cfgjson.encode()).decode()}
            api, ns = self.api, self.ns_var.get().strip()
            exists = ("Secret", nm) in getattr(self, "cfg_objs", {})
            if exists and not messagebox.askyesno("覆盖", f"Secret {nm} 已存在，覆盖？", parent=self.root):
                return

            def work():
                if exists:
                    api.patch("v1", "Secret", ns, nm, {"data": data}, "merge")
                else:
                    api.create("v1", "Secret", ns, {"apiVersion": "v1", "kind": "Secret", "metadata": {"name": nm},
                                                    "type": "kubernetes.io/dockerconfigjson", "data": data})
            self.ensure_ns(lambda: self.bg(work, lambda _r: (self.log(f"✓ 已保存镜像仓库密钥 {nm}（在 Deployment 的 imagePullSecrets 中引用）", "ok"),
                                      self.cfg_refresh()),
                    lambda m: messagebox.showerror("保存失败", m, parent=self.root)))

        # ----------------------------------------------------
        def on_close(self):
            try:
                self.cfg["ui"]["width"] = int(self.root.winfo_width() / self.scale)
                self.cfg["ui"]["height"] = int(self.root.winfo_height() / self.scale)
                save_config(self.cfg)
            except Exception:
                pass
            self.root.destroy()

    # ======================================================== 对话框

    class ProfileDialog(Dialog):
        def __init__(self, app):
            super().__init__(app, "环境管理")
            px = app.px
            self.cur = None
            b = self.body
            left = ttk.Frame(b)
            left.pack(side="left", fill="y")
            self.lb = tk.Listbox(left, width=18, height=14, exportselection=False)
            self.lb.pack(fill="y", expand=True)
            self.lb.bind("<<ListboxSelect>>", lambda e: self.load())
            lbb = ttk.Frame(left)
            lbb.pack(fill="x", pady=(px(4), 0))
            ttk.Button(lbb, text="新增", command=self.new).pack(side="left")
            ttk.Button(lbb, text="删除", command=self.delete).pack(side="left", padx=px(4))
            form = ttk.Frame(b)
            form.pack(side="left", fill="both", expand=True, padx=(px(10), 0))
            self.v = {k: tk.StringVar() for k in ("name", "server", "ak", "token", "cluster")}
            self.insecure = tk.BooleanVar()
            self.prod = tk.BooleanVar()
            row = 0
            for key, label in (("name", "名称"), ("server", "Rancher 地址"),
                               ("ak", "Access Key"), ("token", "Secret Key")):
                ttk.Label(form, text=label).grid(row=row, column=0, sticky="w", pady=px(3))
                e = ttk.Entry(form, textvariable=self.v[key], width=52, show="•" if key == "token" else "")
                e.grid(row=row, column=1, sticky="we", pady=px(3))
                if key == "token":
                    self.sk_entry = e
                    self.sk_show = tk.BooleanVar()
                    ttk.Checkbutton(form, text="显示", variable=self.sk_show, command=lambda: self.sk_entry.configure(
                        show="" if self.sk_show.get() else "•")).grid(row=row, column=2, sticky="w", padx=(px(4), 0))
                else:
                    e.grid(columnspan=2)
                row += 1
            self.token_hint = ttk.Label(form, text="", style="Hint.TLabel")
            self.token_hint.grid(row=row, column=1, columnspan=2, sticky="w")
            row += 1
            ttk.Label(form, text="集群").grid(row=row, column=0, sticky="w", pady=px(3))
            self.cl_cb = ttk.Combobox(form, textvariable=self.v["cluster"], width=36)
            self.cl_cb.grid(row=row, column=1, sticky="we", pady=px(3))
            ttk.Button(form, text="获取集群列表", command=self.fetch_clusters).grid(row=row, column=2, padx=(px(4), 0))
            row += 1
            ttk.Checkbutton(form, text="跳过证书校验", variable=self.insecure).grid(
                row=row, column=1, columnspan=2, sticky="w")
            row += 1
            ttk.Checkbutton(form, text="生产环境", variable=self.prod).grid(
                row=row, column=1, columnspan=2, sticky="w")
            row += 1
            self.status = ttk.Label(form, text="")
            self.status.grid(row=row, column=0, columnspan=3, sticky="w", pady=(px(6), 0))
            form.columnconfigure(0, pad=px(10))
            form.columnconfigure(1, weight=1)
            self.buttons(("测试连接", self.test), ("保存", self.save), ("关闭", self.destroy), primary=1)
            self.clusters = []
            self.reload_list()
            if app.cfg["profiles"]:
                self.lb.selection_set(0)
                self.load()
            else:
                self.new()

        def reload_list(self):
            self.lb.delete(0, "end")
            for p in self.app.cfg["profiles"]:
                self.lb.insert("end", p["name"] + ("  [生产]" if p.get("prod") else ""))

        def load(self):
            s = self.lb.curselection()
            if not s:
                return
            p = self.app.cfg["profiles"][s[0]]
            self.cur = p
            self.v["name"].set(p["name"])
            self.v["server"].set(p["server"])
            self.v["token"].set("")
            saved = unseal(p["token"]) if p.get("token") else ""
            self.v["ak"].set(saved.partition(":")[0])
            self.token_hint.configure(text="Secret Key 已加密保存" if saved else "未保存密钥")
            cid, cname = p.get("cluster_id", ""), p.get("cluster_name", "")
            self.v["cluster"].set(f"{cname} ({cid})" if cname and cname != cid else cid)
            self.insecure.set(bool(p.get("insecure")))
            self.prod.set(bool(p.get("prod")))
            self.status.configure(text="")

        def new(self):
            self.cur = None
            self.lb.selection_clear(0, "end")
            for k in self.v:
                self.v[k].set("")
            self.insecure.set(False)
            self.prod.set(False)
            self.token_hint.configure(text="")

        def delete(self):
            if self.cur and messagebox.askyesno("删除", f"删除环境「{self.cur['name']}」？", parent=self):
                self.app.cfg["profiles"].remove(self.cur)
                self.reload_list()
                self.new()

        def _cluster_id(self):
            s = self.v["cluster"].get().strip()
            if "/" in s:  # 粘的是浏览器里集群页面的地址
                s = normalize_server(s)[1]
            m = re.search(r"\(([^()]+)\)\s*$", s)
            cid = m.group(1) if m else s
            name = next((n for i, n, _ in self.clusters if i == cid), s[:m.start()].strip() if m else "")
            return cid, name or cid

        def _token(self):
            """由 Access Key / Secret Key 两栏拼出持有者令牌 ak:sk；返回 (令牌, 错误提示)。"""
            # 复制时常夹带换行/空格/零宽字符，令牌本身不含任何空白
            ak, sk = ("".join(ch for ch in self.v[k].get() if ch.isprintable() and not ch.isspace())
                      for k in ("ak", "token"))
            if ak.lower().startswith("bearer") and ak[6:].startswith("token-"):  # 空白已去掉
                ak = ak[6:]
            if ":" in ak:  # 粘的是「持有者令牌」整串
                ak, _, sk2 = ak.partition(":")
                sk = sk2.strip() or sk
                ak = ak.strip()
            if ":" in sk:
                return "", "Secret Key 栏里不应有冒号：持有者令牌请粘到 Access Key 栏"
            saved = unseal(self.cur["token"]) if self.cur and self.cur.get("token") else ""
            if not sk and saved:
                s_ak, _, s_sk = saved.partition(":")
                if not ak or ak == s_ak:
                    return saved, ""
            if not ak and not sk:
                return "", "请填写 Access Key 和 Secret Key（Rancher「API 密钥: 创建」页面上的两项）"
            if not ak:
                return "", "请填写 Access Key（形如 token-xxxxx）"
            if not sk:
                return "", "请填写 Secret Key（Access Key 下面那一长串）"
            return f"{ak}:{sk}", ""

        def _api(self, with_cluster=True):
            server, cid_url = normalize_server(self.v["server"].get())
            if not server:
                raise ValueError("请填写 Rancher 地址")
            token, err = self._token()
            if err:
                raise ValueError(err)
            cid = self._cluster_id()[0] if with_cluster else ""
            return KubeApi(server, token, cid or cid_url, not self.insecure.get())

        def fetch_clusters(self):
            try:
                api = self._api(False)
            except (ValueError, OSError) as e:
                self.status.configure(text=str(e), foreground="#c00000")
                return
            self.status.configure(text="正在获取集群列表…", foreground="#444444")

            def done(cl):
                self.clusters = cl
                self.cl_cb["values"] = [f"{n} ({i})" for i, n, _ in cl]
                if cl and not self.v["cluster"].get():
                    self.v["cluster"].set(f"{cl[0][1]} ({cl[0][0]})")
                self.status.configure(text=f"找到 {len(cl)} 个集群", foreground="#107010")
            self.app.bg(api.clusters, lambda r: self.winfo_exists() and done(r),
                        lambda m: self.winfo_exists() and self.status.configure(
                            text="获取失败：" + m + ("\n可能原因：① 创建 API 密钥时作用域选了某个集群——这种密钥不能列集群，"
                                                  "请在集群栏直接填集群 ID（浏览器打开该集群时地址里 /c/ 后面那段，如 c-xxxxx，"
                                                  "也可整段粘贴地址），再点「测试连接」；② Secret Key 没粘完整（勾「显示」核对）；"
                                                  "③ 密钥已过期或已删除。"
                                                  if "401" in m or "认证失败" in m else
                                                  "（可直接填写集群 ID，如 c-xxxxx 或 local）"),
                            foreground="#c00000", wraplength=self.app.px(860), justify="left"))

        def test(self):
            try:
                api = self._api()
            except (ValueError, OSError) as e:
                self.status.configure(text=str(e), foreground="#c00000")
                return
            if not api.cid:
                self.status.configure(text="请先选择或填写集群", foreground="#c00000")
                return
            self.status.configure(text="正在连接…", foreground="#444444")

            def work():
                v = api.version()
                return v.get("gitVersion", "?"), len(api.namespaces())
            self.app.bg(work, lambda r: self.winfo_exists() and self.status.configure(
                text=f"连接成功：Kubernetes {r[0]}，{r[1]} 个命名空间", foreground="#107010"),
                lambda m: self.winfo_exists() and self.status.configure(text="连接失败：" + m, foreground="#c00000"))

        def save(self):
            name = self.v["name"].get().strip()
            server, cid_url = normalize_server(self.v["server"].get())
            if not name or not server:
                self.status.configure(text="名称和 Rancher 地址必填", foreground="#c00000")
                return
            others = [p for p in self.app.cfg["profiles"] if p is not self.cur]
            if any(p["name"] == name for p in others):
                self.status.configure(text="名称重复", foreground="#c00000")
                return
            cid, cname = self._cluster_id()
            cid = cid or cid_url
            if not cid:
                self.status.configure(text="请选择或填写集群（点「获取集群列表」）", foreground="#c00000")
                return
            p = self.cur if self.cur is not None else {}
            tok, err = self._token()
            if err:
                self.status.configure(text=err, foreground="#c00000")
                return
            p["token"] = seal(tok)
            old_name = p.get("name")
            p.update(name=name, server=server, cluster_id=cid, cluster_name=cname,
                     insecure=self.insecure.get(), prod=self.prod.get())
            if self.cur is None:
                self.app.cfg["profiles"].append(p)
            if old_name and old_name != name and self.app.cfg.get("last_profile") == old_name:
                self.app.cfg["last_profile"] = name
            self.cur = p
            save_config(self.app.cfg)
            self.reload_list()
            idx = self.app.cfg["profiles"].index(p)
            self.lb.selection_set(idx)
            self.load()
            self.status.configure(text="已保存", foreground="#107010")
            self.app.cfg["last_profile"] = name

    class ParamDialog(Dialog):
        def __init__(self, app, p):
            super().__init__(app, "修改参数")
            self.p = p
            b = self.body
            ttk.Label(b, text=p.label if p.kind == "entry" else f"占位符 {p.pid[3:]}",
                      font=("Microsoft YaHei UI", 10, "bold")).pack(anchor="w")
            ttk.Label(b, text=p.group, style="Hint.TLabel").pack(anchor="w")
            if p.desc:
                ttk.Label(b, text=p.desc, wraplength=app.px(620), justify="left", style="Hint.TLabel").pack(anchor="w", pady=(app.px(4), 0))
            info = ttk.Frame(b)
            info.pack(fill="x", pady=app.px(6))
            if p.kind == "entry":
                ttk.Label(info, text="清单值：" + App._short(p.file_value)).pack(anchor="w")
            ttk.Label(info, text="线上值：" + (App._short(p.live) if p.live is not None else "（未读取或不存在）")).pack(anchor="w")
            if p.multiline:
                self.txt = tk.Text(b, width=90, height=18, font="TkFixedFont", undo=True)
                self.txt.insert("1.0", p.value)
                self.txt.pack(fill="both", expand=True)
                self.txt.focus_set()
            else:
                self.var = tk.StringVar(value=p.value)
                e = ttk.Entry(b, textvariable=self.var, width=80)
                e.pack(fill="x")
                e.focus_set()
                e.select_range(0, "end")
                e.bind("<Return>", lambda ev: self.ok())
            btns = [("确定", self.ok)]
            if p.kind == "entry":
                btns.append(("用清单值", lambda: self.setv(p.file_value)))
            if p.live is not None:
                btns.append(("用线上值", lambda: self.setv(p.live)))
            btns.append(("取消", self.destroy))
            self.buttons(*btns)
            self.bind("<Escape>", lambda e: self.destroy())

        def setv(self, v):
            if self.p.multiline:
                self.txt.delete("1.0", "end")
                self.txt.insert("1.0", v)
            else:
                self.var.set(v)

        def ok(self):
            v = self.txt.get("1.0", "end-1c") if self.p.multiline else self.var.get().strip()
            if self.p.typ == "int" and not re.match(r"^\d+%?$", v):
                messagebox.showerror("格式", "这里需要填整数（PDB 可以是百分比，如 50%）", parent=self)
                return
            if self.p.kind == "ph" and ("\n" in v or not v):
                messagebox.showerror("格式", "占位符的值不能为空，也不能换行", parent=self)
                return
            self.result = v
            self.destroy()

    class TextDialog(Dialog):
        def __init__(self, app, title, text, editable=False):
            super().__init__(app, title)
            self.editable = editable
            f = card_frame(self.body)
            f.pack(fill="both", expand=True)
            self.txt = tk.Text(f, width=110, height=min(36, max(16, int(app.root.winfo_height() / app.scale / 16) - 8)), font="TkFixedFont", wrap="char", undo=True)
            sb = ttk.Scrollbar(f, orient="vertical", command=self.txt.yview)
            self.txt.configure(yscrollcommand=auto_scroll(sb, self.txt, side="right", fill="y"))
            self.txt.pack(side="left", fill="both", expand=True)
            self.txt.insert("1.0", text)
            if not editable:
                self.txt.configure(state="disabled")
                self.buttons(("关闭", self.destroy))
            else:
                self.txt.configure(height=16)
                self.buttons(("确定", self.ok), ("取消", self.destroy))

        def ok(self):
            self.result = self.txt.get("1.0", "end-1c")
            self.destroy()

    class DirDialog(Dialog):
        """清单目录列表：添加 / 删除 / 选中。增删即时写入 cfg，确定返回选中目录。"""

        def __init__(self, app):
            super().__init__(app, "切换清单目录")
            self.dirs = app.cfg["recent_dirs"]
            f = ttk.Frame(self.body)
            f.pack(fill="both", expand=True)
            self.lb = tk.Listbox(f, width=90, height=14, activestyle="none", exportselection=False,
                                 font="TkDefaultFont")
            sb = ttk.Scrollbar(f, orient="vertical", command=self.lb.yview)
            self.lb.configure(yscrollcommand=auto_scroll(sb, self.lb, side="left", fill="y", after=self.lb))
            self.lb.pack(side="left", fill="both", expand=True)
            side = ttk.Frame(f)
            side.pack(side="left", fill="y", padx=(app.px(8), 0))
            ttk.Button(side, text="添加…", command=self.add).pack(fill="x")
            ttk.Button(side, text="删除", command=self.remove).pack(fill="x", pady=(app.px(4), 0))
            self.lb.bind("<Double-Button-1>", lambda e: self.ok())
            self.lb.bind("<Return>", lambda e: self.ok())
            self.lb.bind("<Delete>", lambda e: self.remove())
            self.bind("<Escape>", lambda e: self.destroy())
            cur = os.path.normcase(app.dir) if app.dir else None
            self.refill(next((i for i, x in enumerate(self.dirs) if os.path.normcase(x) == cur), 0))
            self.buttons(("确定", self.ok), ("取消", self.destroy))
            self.lb.focus_set()

        def refill(self, sel=None):
            self.lb.delete(0, "end")
            for i, d in enumerate(self.dirs):
                exists = os.path.isdir(d)
                self.lb.insert("end", d if exists else f"{d}    （目录不存在）")
                if not exists:
                    self.lb.itemconfig(i, foreground="#999999")
            if self.dirs and sel is not None:
                sel = max(0, min(sel, len(self.dirs) - 1))
                self.lb.selection_set(sel)
                self.lb.activate(sel)
                self.lb.see(sel)

        def add(self):
            d = filedialog.askdirectory(parent=self, initialdir=self.app.dir or None,
                                        title="选择 k8s 清单目录（如 deploy/k8s）")
            if not d:
                return
            d = os.path.normpath(os.path.abspath(d))
            rest = [x for x in self.dirs if os.path.normcase(x) != os.path.normcase(d)]
            self.dirs[:] = ([d] + rest)[:RECENT_DIRS_MAX]
            self.refill(0)

        def remove(self):
            sel = self.lb.curselection()
            if not sel:
                return
            i = sel[0]
            del self.dirs[i]
            self.refill(i)

        def ok(self):
            sel = self.lb.curselection()
            if not sel:
                messagebox.showinfo("切换清单目录", "请选择一个目录", parent=self)
                return
            d = self.dirs[sel[0]]
            if not os.path.isdir(d):
                messagebox.showerror("目录不存在", d, parent=self)
                return
            self.result = d
            self.destroy()

    class NamespaceDialog(Dialog):
        def __init__(self, app, ns, projects):
            super().__init__(app, "创建命名空间")
            ttk.Label(self.body, text=f"命名空间 {ns} 不存在，部署前将创建它。").pack(anchor="w")
            self.projects = projects
            self.var = tk.StringVar()
            if projects:
                ttk.Label(self.body, text="归属 Rancher 项目：").pack(anchor="w", pady=(app.px(6), 0))
                vals = ["（不指定）"] + [f"{n} ({i})" for i, n in projects]
                cb = ttk.Combobox(self.body, textvariable=self.var, values=vals, state="readonly", width=50)
                cb.pack(fill="x")
                dflt = next((v for v in vals if v.lower().startswith("default ")), vals[0])
                self.var.set(dflt)
            self.buttons(("创建并继续", self.ok), ("取消", self.destroy))

        def ok(self):
            m = re.search(r"\(([^()]+)\)$", self.var.get())
            self.result = m.group(1) if m else ""
            self.destroy()

    class ConfirmDialog(Dialog):
        def __init__(self, app, d, mode):
            prod = bool(app.profile.get("prod"))
            super().__init__(app, "确认部署")
            px = app.px
            if prod:
                ttk.Label(self.body, text="⚠ 生产环境", style="Prod.TLabel", font=("Microsoft YaHei UI", 12, "bold")).pack(anchor="w")
            ttk.Label(self.body, text=f"环境：{app.profile['name']}    集群：{app.profile.get('cluster_name') or app.profile.get('cluster_id')}"
                                      f"    命名空间：{d.ns}").pack(anchor="w", pady=(px(4), 0))
            ttk.Label(self.body, text="方式：" + ("仅更新镜像" if mode == "image" else "完整部署（服务端 apply）")).pack(anchor="w")
            lines = []
            if mode == "image":
                for r, ops in d.image_plans:
                    lines.append(f"{r.key}")
                    lines += [f"    {o['path'].split('/')[4]} #{o['path'].split('/')[5]}  →  {o['value']}" for o in ops if o["op"] == "replace"]
            else:
                for r in d.rdocs:
                    lines.append(f"{'更新' if d.live.get(r.key) else '创建'}  {r.key}")
            t = tk.Text(self.body, width=96, height=min(18, len(lines) + 1), font="TkFixedFont")
            t.insert("1.0", "\n".join(lines))
            t.configure(state="disabled")
            t.pack(fill="both", expand=True, pady=px(6))
            self.ns = d.ns
            self.prod = prod
            if prod:
                ttk.Label(self.body, text=f"请输入命名空间名「{d.ns}」以确认：").pack(anchor="w")
                self.var = tk.StringVar()
                e = ttk.Entry(self.body, textvariable=self.var)
                e.pack(fill="x")
                e.focus_set()
                e.bind("<Return>", lambda ev: self.ok())
            self.buttons(("部署", self.ok), ("取消", self.destroy))

        def ok(self):
            if self.prod and self.var.get().strip() != self.ns:
                messagebox.showerror("确认", "输入的命名空间不一致", parent=self)
                return
            self.result = True
            self.destroy()

    class RollbackDialog(Dialog):
        def __init__(self, app, name, revs, cur):
            super().__init__(app, f"回滚 {name}")
            self.revs = revs
            ttk.Label(self.body, text="选择要回滚到的版本：").pack(anchor="w")
            f, self.t = app._tree(self.body, [("rev", "版本", 60), ("img", "镜像", 460), ("time", "创建时间", 110),
                                             ("cur", "", 60)], height=10)
            f.pack(fill="both", expand=True)
            for i, (rev, rs, imgs) in enumerate(revs):
                self.t.insert("", "end", iid=str(i), values=(rev, ", ".join(short_image(x) for x in imgs),
                                                              fmt_ts(rs["metadata"].get("creationTimestamp")),
                                                              "当前" if rev == cur else ""))
            if len(revs) > 1:
                self.t.selection_set("1")
            self.buttons(("回滚到所选版本", self.ok), ("取消", self.destroy))

        def ok(self):
            s = self.t.selection()
            if s:
                self.result = self.revs[int(s[0])]
            self.destroy()

    class ImageDialog(Dialog):
        def __init__(self, app, obj):
            super().__init__(app, f"修改镜像 {obj['metadata']['name']}")
            self.rows = []
            spec = pod_spec(obj)
            g = ttk.Frame(self.body)
            g.pack(fill="both", expand=True)
            r = 0
            for lst in ("initContainers", "containers"):
                for i, c in enumerate(spec.get(lst) or []):
                    ttk.Label(g, text=("初始化 " if lst == "initContainers" else "") + c["name"]).grid(row=r, column=0, sticky="w", padx=(0, app.px(6)))
                    v = tk.StringVar(value=c.get("image", ""))
                    ttk.Entry(g, textvariable=v, width=80).grid(row=r, column=1, sticky="we", pady=app.px(2))
                    self.rows.append((lst, i, c.get("image", ""), v))
                    r += 1
            self.buttons(("确定", self.ok), ("取消", self.destroy))

        def ok(self):
            self.result = [(lst, i, old, v.get().strip()) for lst, i, old, v in self.rows if v.get().strip() and v.get().strip() != old]
            self.destroy()

    class AskDialog(Dialog):
        """输入一行文字；给出 limits 时只接受该范围内的整数。取消返回 None。"""

        def __init__(self, app, title, label, value="", limits=None):
            super().__init__(app, title)
            self.limits = limits
            ttk.Label(self.body, text=label).pack(anchor="w")
            self.var = tk.StringVar(value=str(value))
            e = ttk.Entry(self.body, textvariable=self.var, width=44)
            e.pack(fill="x", pady=(app.px(6), 0))
            e.focus_set()
            e.select_range(0, "end")
            self.bind("<Return>", lambda _e: self.ok())
            self.bind("<Escape>", lambda _e: self.destroy())
            self.buttons(("确定", self.ok), ("取消", self.destroy))

        def ok(self):
            v = self.var.get().strip()
            if self.limits:
                lo, hi = self.limits
                if not re.fullmatch(r"[0-9]{1,9}", v) or not lo <= int(v) <= hi:
                    messagebox.showerror("数值不合法", f"请输入 {lo}–{hi} 之间的整数", parent=self)
                    return
                v = int(v)
            self.result = v
            self.destroy()

    class KeyDialog(Dialog):
        def __init__(self, app, key, value):
            super().__init__(app, "添加/修改键")
            ttk.Label(self.body, text="键").pack(anchor="w")
            self.k = tk.StringVar(value=key)
            ttk.Entry(self.body, textvariable=self.k, width=60).pack(fill="x")
            ttk.Label(self.body, text="值").pack(anchor="w", pady=(app.px(6), 0))
            self.txt = tk.Text(self.body, width=80, height=8, font="TkFixedFont")
            self.txt.insert("1.0", value)
            self.txt.pack(fill="both", expand=True)
            self.buttons(("确定", self.ok), ("取消", self.destroy))

        def ok(self):
            k = self.k.get().strip()
            if not re.match(r"^[-._a-zA-Z0-9]+$", k):
                messagebox.showerror("键名", "键名只能包含字母、数字、-、_、.", parent=self)
                return
            v = self.txt.get("1.0", "end-1c")
            self.result = (k, v)
            self.destroy()

    class RegistryDialog(Dialog):
        def __init__(self, app):
            super().__init__(app, "新建镜像仓库密钥（kubernetes.io/dockerconfigjson）")
            self.v = [tk.StringVar(value=x) for x in ("harbor-secret", "", "", "")]
            g = ttk.Frame(self.body)
            g.pack(fill="x")
            for i, label in enumerate(("Secret 名称", "仓库地址（如 harbor.example.com）", "用户名", "密码")):
                ttk.Label(g, text=label).grid(row=i, column=0, sticky="w", pady=app.px(3), padx=(0, app.px(6)))
                ttk.Entry(g, textvariable=self.v[i], width=44, show="•" if i == 3 else "").grid(row=i, column=1, sticky="we")
            self.buttons(("保存到集群", self.ok), ("取消", self.destroy))

        def ok(self):
            vals = [x.get().strip() for x in self.v]
            if not all(vals):
                messagebox.showerror("缺少信息", "四项都必须填写", parent=self)
                return
            if not re.match(r"^[a-z0-9]([-a-z0-9.]*[a-z0-9])?$", vals[0]):
                messagebox.showerror("名称不合法", vals[0], parent=self)
                return
            self.result = tuple(vals)
            self.destroy()

    app = App()
    app.root.mainloop()


# ============================================================ 自测

SAMPLE_DEPLOY = """\
# 示例 Deployment
apiVersion: apps/v1
kind: Deployment
metadata:
  name: demo
  namespace: wrcl
  labels:
    app: demo
spec:
  selector:
    matchLabels:
      app: demo
  template:
    metadata:
      labels:
        app: demo
    spec:
      # imagePullSecrets:
      #   - name: <harbor-secret>
      initContainers:
        - name: migrate
          image: harbor.example.com/wrcl/demo:<COMMIT_SHA>
          args: ["--role=migrate", "--migrate=up"]
          resources:
            requests: { cpu: 50m, memory: 64Mi }
      containers:
        - name: demo
          # <COMMIT_SHA> 是占位符
          image: harbor.example.com/wrcl/demo:<COMMIT_SHA>
          imagePullPolicy: IfNotPresent # 生产不可变
          envFrom:
            - configMapRef:
                name: demo-config
            - secretRef:
                name: demo-secret
          env:
            # 内存上限
            - name: GOMEMLIMIT
              value: "921MiB"
            - name: MySqlPass
              valueFrom: { secretKeyRef: { name: "<db-secret>", key: MySqlPass } }
          resources:
            limits:
              cpu: "1"
              memory: 1Gi
          readinessProbe:
            httpGet: { path: /ready, port: http }
          lifecycle:
            preStop:
              exec:
                command: ["sleep", "5"]
---
apiVersion: v1
kind: Service
metadata:
  name: demo
  namespace: wrcl
spec:
  type: NodePort
  selector:
    app: demo
  ports:
    - name: http
      port: 8080
      targetPort: http
      nodePort: 30514
"""

SAMPLE_CM = """\
apiVersion: v1
kind: ConfigMap
metadata:
  name: demo-config
  namespace: wrcl
data:
  # test 集群改为 "test"
  RUNTIME_ENVIROMENT: "prod"
  HOST: "<ADMIN_PUBLIC_HOST>"
  app.yaml: |
    server:
      port: 80  # 注释是内容
    name: x
  EMPTY: ""
"""


class _MockCluster:
    """内存版 Kubernetes API（只实现自测用到的接口）。"""

    RES = {
        "v1": [("namespaces", "Namespace", False), ("configmaps", "ConfigMap", True), ("secrets", "Secret", True),
               ("services", "Service", True), ("pods", "Pod", True), ("events", "Event", True)],
        "apps/v1": [("deployments", "Deployment", True), ("replicasets", "ReplicaSet", True),
                    ("statefulsets", "StatefulSet", True), ("daemonsets", "DaemonSet", True)],
        "autoscaling/v2": [("horizontalpodautoscalers", "HorizontalPodAutoscaler", True)],
        "policy/v1": [("poddisruptionbudgets", "PodDisruptionBudget", True)],
    }

    def __init__(self):
        self.objs = {}     # (plural, ns, name) -> obj
        self.rv = 100
        self.calls = []
        self.objs[("namespaces", "", "wrcl")] = {"metadata": {"name": "wrcl", "resourceVersion": "1"}}

    def handler(self):
        mock = self
        from http.server import BaseHTTPRequestHandler

        class H(BaseHTTPRequestHandler):
            def log_message(self, *a):
                pass

            def _send(self, code, obj):
                body = json.dumps(obj).encode() if not isinstance(obj, (bytes, str)) else (obj.encode() if isinstance(obj, str) else obj)
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def _route(self):
                if self.headers.get("Authorization") != "Bearer token-abc:secret":
                    return self._send(401, {"message": "Unauthorized"})
                u = urllib.parse.urlsplit(self.path)
                q = dict(urllib.parse.parse_qsl(u.query))
                path = u.path
                if path == "/v3/clusters":
                    return self._send(200, {"data": [{"id": "c-test", "name": "test", "state": "active"}]})
                if path.startswith("/v3/projects"):
                    return self._send(200, {"data": [{"id": "c-test:p-1", "name": "Default"}]})
                pre = "/k8s/clusters/c-test"
                if not path.startswith(pre):
                    return self._send(404, {"message": "no"})
                path = path[len(pre):]
                if path == "/version":
                    return self._send(200, {"gitVersion": "v1.28.0"})
                for gv, res in mock.RES.items():
                    base = "/api/v1" if gv == "v1" else "/apis/" + gv
                    if path == base:
                        return self._send(200, {"resources": [{"name": n, "kind": k, "namespaced": ns} for n, k, ns in res]})
                    if path.startswith(base + "/"):
                        rest = path[len(base) + 1:].split("/")
                        ns = ""
                        if rest[0] == "namespaces" and len(rest) >= 3:
                            ns, rest = rest[1], rest[2:]
                        plural = rest[0]
                        name = rest[1] if len(rest) > 1 else None
                        sub = rest[2] if len(rest) > 2 else None
                        return mock.handle(self, gv, plural, ns, name, sub, q)
                return self._send(404, {"message": "no"})

            def do_GET(self):
                self._route()

            def do_PATCH(self):
                self._route()

            def do_POST(self):
                self._route()

        return H

    def handle(self, h, gv, plural, ns, name, sub, q):
        method = h.command
        body = h.rfile.read(int(h.headers.get("Content-Length") or 0)) if method in ("PATCH", "POST") else b""
        key = (plural, ns, name)
        self.calls.append((method, plural, name, h.headers.get("Content-Type", ""), q.get("dryRun", "")))
        if sub == "log":
            return h._send(200, "line1\nline2\n")
        if method == "GET" and name:
            o = self.objs.get(key)
            return h._send(200, o) if o else h._send(404, {"message": f'{plural} "{name}" not found'})
        if method == "GET":
            items = [o for (p, n, _), o in self.objs.items() if p == plural and n == ns]
            if plural == "pods":
                items = [{"metadata": {"name": "demo-abc", "creationTimestamp": "2026-01-01T00:00:00Z"},
                          "status": {"phase": "Running", "containerStatuses": [{"name": "demo", "ready": True, "restartCount": 0, "state": {"running": {}}}]}}]
            return h._send(200, {"items": items})
        if method == "POST":
            o = json.loads(body)
            o["metadata"]["resourceVersion"] = str(self._next())
            if plural == "secrets" and "stringData" in o:
                o["data"] = {k: base64.b64encode(v.encode()).decode() for k, v in o.pop("stringData").items()}
            self.objs[(plural, ns, o["metadata"]["name"])] = o
            return h._send(201, o)
        ct = h.headers.get("Content-Type")
        old = self.objs.get(key)
        if ct == "application/apply-patch+yaml":
            docs = scan_text(body.decode("utf-8"))
            if not docs:
                return h._send(400, {"message": "bad yaml"})
            o = doc_to_obj(docs[0])
            if ph_tokens("\n".join(e.value for e in docs[0].entries)):
                return h._send(422, {"message": "placeholder left"})
            if q.get("dryRun"):
                return h._send(200, o)
            md = o.setdefault("metadata", {})
            md["namespace"] = ns
            cmp_new = json.dumps({k: v for k, v in o.items() if k != "metadata"}, sort_keys=True)
            if old and json.dumps({k: v for k, v in old.items() if k not in ("metadata", "status")}, sort_keys=True) == cmp_new:
                return h._send(200, old)
            gen = (old or {}).get("metadata", {}).get("generation", 0) + 1
            md.update(resourceVersion=str(self._next()), generation=gen, uid="uid-" + name)
            if plural == "deployments":
                rep = (o.get("spec") or {}).get("replicas", 1)
                o["status"] = {"observedGeneration": gen, "replicas": rep, "updatedReplicas": rep, "availableReplicas": rep,
                               "readyReplicas": rep}
            self.objs[key] = o
            return h._send(200, o)
        if not old:
            return h._send(404, {"message": "not found"})
        patch = json.loads(body)
        o = copy.deepcopy(old)
        if ct == "application/json-patch+json":
            for op in patch:
                parts = [p for p in op["path"].split("/") if p]
                cur = o
                for p in parts[:-1]:
                    cur = cur[int(p)] if isinstance(cur, list) else cur[p]
                last = int(parts[-1]) if isinstance(cur, list) else parts[-1]
                if op["op"] == "test" and cur[last] != op["value"]:
                    return h._send(422, {"message": "test failed"})
                if op["op"] == "replace":
                    cur[last] = op["value"]
        else:
            def merge(a, b):
                for k, v in b.items():
                    if v is None:
                        a.pop(k, None)
                    elif isinstance(v, dict) and isinstance(a.get(k), dict):
                        merge(a[k], v)
                    else:
                        a[k] = copy.deepcopy(v)
            merge(o, patch)
            if plural == "secrets" and "stringData" in o:
                o.setdefault("data", {}).update({k: base64.b64encode(v.encode()).decode() for k, v in o.pop("stringData").items()})
        o["metadata"]["resourceVersion"] = str(self._next())
        if plural == "deployments":
            o["metadata"]["generation"] = o["metadata"].get("generation", 1) + 1
            o["status"]["observedGeneration"] = o["metadata"]["generation"]
        self.objs[key] = o
        return h._send(200, o)

    def _next(self):
        self.rv += 1
        return self.rv


def selftest():
    import tempfile
    from http.server import ThreadingHTTPServer
    fails = []

    def check(cond, msg):
        print(("  ok   " if cond else "  FAIL ") + msg)
        if not cond:
            fails.append(msg)

    print("[YAML 扫描]")
    docs = scan_text(SAMPLE_DEPLOY)
    check(len(docs) == 2, "两个文档")
    d = docs[0]
    check(d.kind == "Deployment" and d.name == "demo" and d.namespace == "wrcl", "kind/name/namespace")
    img = d.entry(("spec", "template", "spec", "containers", 0, "image"))
    check(img is not None and img.value.endswith(":<COMMIT_SHA>"), "容器镜像路径")
    check(d.names.get(("spec", "template", "spec", "containers", 0, "env", 0)) == "GOMEMLIMIT", "env 项名")
    gm = d.entry(("spec", "template", "spec", "containers", 0, "env", 0, "value"))
    check(gm and gm.value == "921MiB" and gm.style == '"', "带引号标量")
    sk = d.entry(("spec", "template", "spec", "containers", 0, "env", 1, "valueFrom", "secretKeyRef", "name"))
    check(sk is not None and sk.value == "<db-secret>" and sk.kind == "flow", "flow 映射展开")
    cmd = d.entry(("spec", "template", "spec", "containers", 0, "lifecycle", "preStop", "exec", "command", 1))
    check(cmd is not None and cmd.value == "5", "flow 序列")
    pol = d.entry(("spec", "template", "spec", "containers", 0, "imagePullPolicy"))
    check(pol and pol.value == "IfNotPresent" and pol.comment == "生产不可变", "行尾注释")
    check("<harbor-secret>" not in "".join(e.value for e in d.entries), "注释里的占位符不算")
    np_ = docs[1].entry(("spec", "ports", 0, "nodePort"))
    check(np_ and np_.value == "30514", "Service nodePort")
    cm = scan_text(SAMPLE_CM)[0]
    blk = cm.entry(("data", "app.yaml"))
    check(blk and blk.kind == "block" and blk.value == "server:\n  port: 80  # 注释是内容\nname: x", "块标量")
    check(cm.entry(("data", "EMPTY")).value == "", "空字符串")
    check(cm.desc(cm.entry(("data", "RUNTIME_ENVIROMENT"))) == 'test 集群改为 "test"', "前置注释作为说明")
    obj = doc_to_obj(d)
    check(pod_spec(obj)["containers"][0]["env"][1]["valueFrom"]["secretKeyRef"]["key"] == "MySqlPass", "doc_to_obj")

    print("[标量格式化]")
    check(fmt_scalar("123", "", "prod") == '"123"', "字符串字段填数字加引号")
    check(fmt_scalar("3", "", "2") == "3", "数字字段保持")
    check(fmt_scalar("a: b", "", "x") == '"a: b"', "特殊字符加引号")
    check(fmt_scalar("v'1", "'", "x") == "'v''1'", "单引号转义")
    check(fmt_scalar("yes", "", "abc") == '"yes"', "布尔词加引号")

    print("[参数与渲染]")
    tmp = tempfile.mkdtemp(prefix="k8sdeploy_")
    os.makedirs(os.path.join(tmp, "examples"))
    with open(os.path.join(tmp, "deployment.yaml"), "w", encoding="utf-8") as f:
        f.write(SAMPLE_DEPLOY)
    with open(os.path.join(tmp, "configmap.yaml"), "w", encoding="utf-8") as f:
        f.write(SAMPLE_CM)
    with open(os.path.join(tmp, "examples", "ingress.example.yaml"), "w", encoding="utf-8") as f:
        f.write("apiVersion: networking.k8s.io/v1\nkind: Ingress\nmetadata:\n  name: x\n")
    with open(os.path.join(tmp, "test.yaml"), "w", encoding="utf-8") as f:
        f.write("apiVersion: v1\nkind: ConfigMap\nmetadata:\n  name: t\n")
    with open(os.path.join(tmp, "prod.yaml"), "w", encoding="utf-8") as f:
        f.write("apiVersion: v1\nkind: ConfigMap\nmetadata:\n  name: t\n")
    mfiles = scan_dir(tmp)
    chk = default_checked(mfiles, prod=True)
    check(chk == {"deployment.yaml", "configmap.yaml", "prod.yaml"}, f"默认勾选 {sorted(chk)}")
    files = [m for m in mfiles if m.rel in ("deployment.yaml", "configmap.yaml")]
    params = build_params(files)
    phs = [p.pid for p in params.values() if p.kind == "ph"]
    check(phs == ["ph:<COMMIT_SHA>", "ph:<db-secret>", "ph:<ADMIN_PUBLIC_HOST>"] or set(phs) == {"ph:<COMMIT_SHA>", "ph:<db-secret>", "ph:<ADMIN_PUBLIC_HOST>"}, f"占位符 {phs}")
    check(list(params.values())[0].kind == "ph", "占位符排最前")
    labels = {p.label: p for p in params.values() if p.kind == "entry"}
    for want in ("containers[demo].env[GOMEMLIMIT].value", "containers[demo].resources.limits.memory",
                 "initContainers[migrate].resources.requests.cpu", "RUNTIME_ENVIROMENT", "app.yaml", "ports[http].nodePort",
                 "containers[demo].imagePullPolicy", "type", "initContainers[migrate].args[0]"):
        check(want in labels, f"参数 {want}")
    check("containers[demo].image" not in labels, "含占位符的镜像不重复列出")
    labels["containers[demo].env[GOMEMLIMIT].value"].value = "1000MiB"
    labels["containers[demo].resources.limits.memory"].value = "2Gi"
    labels["initContainers[migrate].resources.requests.cpu"].value = "100m"
    labels["RUNTIME_ENVIROMENT"].value = "123"
    labels["app.yaml"].value = "server:\n  port: 81\n"
    labels["ports[http].nodePort"].value = "30600"
    params["ph:<COMMIT_SHA>"].value = "abc1234"
    params["ph:<db-secret>"].value = "db-secret"
    params["ph:<ADMIN_PUBLIC_HOST>"].value = "admin.example.com"
    rdocs = render_all(files, params, "wrcl2")
    check([r.kind for r in rdocs] == ["ConfigMap", "Service", "Deployment"], "按依赖排序")
    dep = next(r for r in rdocs if r.kind == "Deployment")
    cmr = next(r for r in rdocs if r.kind == "ConfigMap")
    svc = next(r for r in rdocs if r.kind == "Service")
    check('value: "1000MiB"' in dep.text and "memory: 2Gi" in dep.text, "标量改写保留引号风格")
    check("requests: { cpu: 100m, memory: 64Mi }" in dep.text, "flow 内改写")
    check("harbor.example.com/wrcl/demo:abc1234" in dep.text and "<COMMIT_SHA>" not in dep.text and "<harbor-secret>" in dep.text, "占位符替换（未登记的注释占位符保留）")
    check('name: "db-secret"' in dep.text, "flow 内占位符")
    check(dep.namespace == "wrcl2" and "namespace: wrcl2" in cmr.text, "命名空间改写")
    check('RUNTIME_ENVIROMENT: "123"' in cmr.text and "    port: 81" in cmr.text and 'EMPTY: ""' in cmr.text, "ConfigMap 改写")
    check("nodePort: 30600" in svc.text, "Service 端口")
    check("# 内存上限" in dep.text and "# 生产不可变" in dep.text, "注释保留")
    check(pod_spec(dep.obj)["initContainers"][0]["args"] == ["--role=migrate", "--migrate=up"], "未改动的 flow 序列保持")
    refs = collect_refs(dep.obj)
    check(("Secret", "db-secret") in refs and refs[("Secret", "db-secret")]["keys"] == {"MySqlPass"}, "收集 Secret 引用")
    check(("ConfigMap", "demo-config") in refs and ("Secret", "demo-secret") in refs, "收集 envFrom 引用")

    print("[线上值]")
    live = {"spec": {"template": {"spec": {"containers": [{"name": "container-0", "image": "harbor.example.com/wrcl/demo:old999",
                                                           "env": [{"name": "GOMEMLIMIT", "value": "500MiB"}]}]}}}}
    occ = params["ph:<COMMIT_SHA>"].occ[0]
    lv = live_str(live_get(live, occ[2].path, occ[0].docs[occ[1]]))
    check(lv is None, "多容器清单不按序号硬配")
    one = scan_text("kind: Deployment\nspec:\n  template:\n    spec:\n      containers:\n        - name: c\n          image: harbor.example.com/wrcl/demo:<T>\n")[0]
    e1 = one.entry(("spec", "template", "spec", "containers", 0, "image"))
    check(ph_extract(e1.value, "<T>", live_str(live_get(live, e1.path, one))) == "old999", "单容器兼容 container-0 并提取占位符")
    check(ph_extract("a-<X>-<Y>", "<Y>", "a-1-2") == "2", "多占位符提取")

    print("[部署流程（模拟 API）]")
    mock = _MockCluster()
    srv = ThreadingHTTPServer(("127.0.0.1", 0), mock.handler())
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    url = f"http://127.0.0.1:{srv.server_address[1]}"
    logs = []
    log = lambda m, t="": logs.append((t, m))
    try:
        bad = KubeApi(url, "wrong", "c-test")
        try:
            bad.version()
            check(False, "错误 Token 应报 401")
        except ApiError as e:
            check(e.status == 401 and "认证失败" in str(e), "错误 Token 报认证失败")
        api = KubeApi(*normalize_server(url + "/dashboard/c/c-test/explorer")[:1], "token-abc:secret",
                      normalize_server(url + "/dashboard/c/c-test/explorer")[1])
        check(api.cid == "c-test", "从网页地址识别集群 ID")
        check(api.clusters() == [("c-test", "test", "active")], "集群列表")
        check(api.version()["gitVersion"] == "v1.28.0", "连接")
        rdocs = render_all(files, params, "wrcl")
        dp = Deployer(api, "wrcl", rdocs, log)
        check(not dp.precheck("full"), "缺少 Secret 时检查不通过")
        check(any("demo-secret 不存在" in m for _, m in logs) and any("db-secret 不存在" in m for _, m in logs), "报告缺失的 Secret")
        api.create("v1", "Secret", "wrcl", {"apiVersion": "v1", "kind": "Secret", "metadata": {"name": "demo-secret"}, "stringData": {"A": "1"}})
        api.create("v1", "Secret", "wrcl", {"apiVersion": "v1", "kind": "Secret", "metadata": {"name": "db-secret"}, "stringData": {"Other": "1"}})
        logs.clear()
        dp = Deployer(api, "wrcl", rdocs, log)
        check(not dp.precheck("full") and any("缺少键 MySqlPass" in m for _, m in logs), "报告缺失的键")
        api.patch("v1", "Secret", "wrcl", "db-secret", {"stringData": {"MySqlPass": "x"}}, "merge")
        logs.clear()
        dp = Deployer(api, "wrcl", rdocs, log)
        check(dp.precheck("full"), "检查通过")
        check(dp.dry_run(), "dry-run 通过")
        check(not any(m[1] == "deployments" and m[4] == "" and m[0] == "PATCH" for m in mock.calls), "dry-run 不落库")
        works = dp.apply_all()
        check([w.kind for w in works] == ["Deployment"], "应用全部资源")
        check(mock.objs[("deployments", "wrcl", "demo")]["spec"]["template"]["spec"]["containers"][0]["image"].endswith(":abc1234"), "镜像已部署")
        check(any(c[3] == "application/apply-patch+yaml" for c in mock.calls), "使用服务端 apply")
        check(dp.watch(works, 10), "发布监视完成")
        # 只改 ConfigMap → 自动滚动重启
        g0 = mock.objs[("deployments", "wrcl", "demo")]["metadata"]["generation"]
        labels["RUNTIME_ENVIROMENT"].value = "test"
        rdocs = render_all(files, params, "wrcl")
        logs.clear()
        dp = Deployer(api, "wrcl", rdocs, log)
        check(dp.precheck("full"), "第二次检查通过")
        dp.apply_all(restart_on_config=True)
        dobj = mock.objs[("deployments", "wrcl", "demo")]
        check(dobj["metadata"]["generation"] == g0 + 1 and "kubectl.kubernetes.io/restartedAt" in
              dobj["spec"]["template"]["metadata"]["annotations"], "ConfigMap 变化触发滚动重启")
        check(any("无变化" in m for _, m in logs), "未变化资源提示")
        # selector 不一致
        dobj["spec"]["selector"]["matchLabels"] = {"workload.user.cattle.io/workloadselector": "x"}
        logs.clear()
        dp = Deployer(api, "wrcl", rdocs, log)
        check(not dp.precheck("full") and any("selector" in m for _, m in logs), "selector 不一致时阻止完整部署")
        # 仅更新镜像
        dobj["spec"]["template"]["spec"]["containers"][0]["name"] = "container-0"
        params["ph:<COMMIT_SHA>"].value = "def5678"
        rdocs = render_all(files, params, "wrcl")
        logs.clear()
        dp = Deployer(api, "wrcl", rdocs, log)
        check(dp.precheck("image") and len(dp.image_plans) == 1, "仅更新镜像：计划")
        dp.update_images()
        sp = mock.objs[("deployments", "wrcl", "demo")]["spec"]["template"]["spec"]
        check(sp["containers"][0]["image"].endswith(":def5678") and sp["initContainers"][0]["image"].endswith(":def5678"),
              "仅更新镜像：主容器（名称不同）和初始化容器都已更新")
        check(sp["containers"][0]["env"][0]["value"] == "1000MiB", "仅更新镜像不改其它字段")
        # 命名空间不存在
        logs.clear()
        dp = Deployer(api, "newns", render_all(files, params, "newns"), log)
        dp.precheck("full")
        check(dp.ns_missing and dp.projects == [("c-test:p-1", "Default")], "识别命名空间不存在并列出项目")
        dp.create_namespace("c-test:p-1")
        check(mock.objs[("namespaces", "", "newns")]["metadata"]["annotations"]["field.cattle.io/projectId"] == "c-test:p-1", "创建命名空间并归属项目")
        check(api.pod_log("wrcl", "demo-abc", "demo") == "line1\nline2\n", "读取日志")
    finally:
        srv.shutdown()

    print("[其它]")
    check(parse_dotenv("A=1\n# c\nexport B='x y'\n--from-literal=C=a=b\n") == {"A": "1", "B": "x y", "C": "a=b"}, "批量导入解析")
    check(image_repo("h.com:5000/a/b:tag") == "h.com:5000/a/b" and image_repo("h.com:5000/a/b") == "h.com:5000/a/b", "镜像仓库名")
    check(normalize_server("192.168.1.211") == ("https://192.168.1.211", ""), "补全协议")
    tok = seal("token-x:y")
    check(unseal(tok) == "token-x:y" and "token-x" not in tok, "Token 加密保存")
    st, msg = rollout_state("Deployment", {"metadata": {"generation": 2}, "spec": {"replicas": 2},
                                           "status": {"observedGeneration": 2, "replicas": 3, "updatedReplicas": 2, "availableReplicas": 2}})
    check(st == "wait" and "旧 Pod" in msg, "发布状态：等待旧 Pod")
    iss = pod_issues({"metadata": {"name": "p"}, "status": {"containerStatuses": [
        {"name": "c", "state": {"waiting": {"reason": "ImagePullBackOff", "message": "not found"}}}]}})
    check(iss and "ImagePullBackOff" in iss[0][1], "识别拉镜像失败")

    print()
    if fails:
        print(f"失败 {len(fails)} 项")
        return 1
    print("全部通过")
    return 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "--selftest":
        try:
            sys.stdout.reconfigure(encoding="utf-8")
        except Exception:
            pass
        sys.exit(selftest())
    run_gui(argv[0] if argv else None)


if __name__ == "__main__":
    main()
