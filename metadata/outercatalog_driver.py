#!/usr/bin/env python3
"""Strict local OuterCatalog verification. Preparation is not execution authority."""
import argparse
import ctypes
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import selectors
import signal
import stat
import subprocess
import sys
import time

SCHEMA = "p196.local.outercatalog.v1"
FLAGS = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
HANDOFF = {"bytes": 819060, "git_blob": "05ce6c73c7b9e890174323d9bced1a3f403f8bff",
           "sha256": "1b9826c6f8a7b9c7b2c7aa76d4922e67ecb05ae5b8702b31fe65bfaf9c238efc"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z")
NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
CLOEXEC = getattr(os, "O_CLOEXEC", 0)
ACTIVE = None
LIMITS = {"cpu_seconds":1200,"wall_seconds":1200,"address_space_bytes":8589934592,"stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":16777216,"total_log_bytes":855638016,"object_bytes":67108864,"native_commands":51,"preparation_seconds":600,"cleanup_seconds":5,"aggregate_wall_seconds":62055,"max_descendants":128,"max_tracked_processes":1024,"max_proc_entries":65536,"runtime_files":16384,"runtime_file_bytes":536870912,"runtime_total_bytes":8589934592}


class Refusal(Exception):
    def __init__(self, code):
        self.code = code
        super().__init__(code)


def need(value, code):
    if not value:
        raise Refusal(code)


def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True,
                       separators=(",", ":"), allow_nan=False) + "\n").encode("ascii")


def unique_pairs(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "JSON_DUPLICATE")
        out[k] = v
    return out


def parsed(raw):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_pairs,
                          parse_constant=lambda _: (_ for _ in ()).throw(Refusal("JSON_NONFINITE")))
    except (ValueError, UnicodeError):
        raise Refusal("JSON_INVALID")


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def valid_pin(p):
    need(isinstance(p, dict) and set(p) == {"bytes", "sha256", "git_blob"}, "PIN_FIELDS")
    need(type(p["bytes"]) is int and p["bytes"] >= 0, "PIN_BYTES")
    need(isinstance(p["sha256"], str) and re.fullmatch("[0-9a-f]{64}", p["sha256"]), "PIN_SHA")
    need(isinstance(p["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", p["git_blob"]), "PIN_GIT")
    return p


def match(raw, expected, code):
    need(pin(raw) == valid_pin(expected), code)


def safe_relative(value):
    need(isinstance(value, str) and value and "\\" not in value and "\0" not in value, "PATH_TEXT")
    parts = value.split("/")
    need(not value.startswith("/") and all(p not in ("", ".", "..") for p in parts), "PATH_ESCAPE")
    return parts


def canonical_dir(value, private=False):
    need(isinstance(value, str) and os.path.isabs(value), "DIRECTORY_ABSOLUTE")
    p = Path(value)
    need(str(p.resolve(strict=True)) == value, "DIRECTORY_CANONICAL")
    st = os.lstat(value)
    need(stat.S_ISDIR(st.st_mode), "DIRECTORY_TYPE")
    if private:
        need(st.st_uid == os.getuid() and st.st_mode & 0o077 == 0, "DIRECTORY_PRIVATE")
    return p


def open_beneath(root, relative):
    parts = safe_relative(relative)
    fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY | NOFOLLOW | CLOEXEC)
    try:
        for part in parts[:-1]:
            new = os.open(part, os.O_RDONLY | os.O_DIRECTORY | NOFOLLOW | CLOEXEC, dir_fd=fd)
            os.close(fd)
            fd = new
        return os.open(parts[-1], os.O_RDONLY | NOFOLLOW | CLOEXEC | os.O_NONBLOCK, dir_fd=fd)
    finally:
        os.close(fd)


def read_beneath(root, relative, cap, owned=False):
    fd = open_beneath(root, relative)
    try:
        st = os.fstat(fd)
        need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, "FILE_TYPE")
        need(not owned or st.st_uid == os.getuid(), "FILE_OWNER")
        need(st.st_size <= cap, "FILE_CAP")
        out = bytearray()
        while len(out) <= cap:
            block = os.read(fd, min(65536, cap + 1 - len(out)))
            if not block:
                break
            out.extend(block)
        end = os.fstat(fd)
        need(len(out) == st.st_size and len(out) <= cap, "FILE_LENGTH")
        need((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns) ==
             (end.st_dev, end.st_ino, end.st_size, end.st_mtime_ns, end.st_ctime_ns), "FILE_CHANGED")
        return bytes(out)
    finally:
        os.close(fd)


def read_path(path, cap, owned=False):
    p = Path(path)
    parent = canonical_dir(str(p.parent.resolve(strict=True)))
    need(str(parent / p.name) == str(p), "FILE_CANONICAL_PATH")
    return read_beneath(parent, p.name, cap, owned)


def file_pin(path, cap, owned=False):
    p = Path(path)
    parent = canonical_dir(str(p.parent.resolve(strict=True)))
    need(str(parent / p.name) == str(p), "FILE_CANONICAL_PATH")
    fd = open_beneath(parent, p.name)
    try:
        st = os.fstat(fd)
        need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, "FILE_TYPE")
        need(not owned or st.st_uid == os.getuid(), "FILE_OWNER")
        need(st.st_size <= cap, "FILE_CAP")
        h, g, count = hashlib.sha256(), hashlib.sha1(), 0
        g.update(b"blob " + str(st.st_size).encode("ascii") + b"\0")
        while True:
            block = os.read(fd, min(65536, cap + 1 - count))
            if not block:
                break
            count += len(block)
            need(count <= cap, "FILE_CAP")
            h.update(block)
            g.update(block)
        end = os.fstat(fd)
        need(count == st.st_size and (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns) ==
             (end.st_dev, end.st_ino, end.st_size, end.st_mtime_ns, end.st_ctime_ns), "FILE_CHANGED")
        return {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}
    finally:
        os.close(fd)


def write_new(path, raw):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | NOFOLLOW | CLOEXEC, 0o600)
    try:
        view = memoryview(raw)
        while view:
            n = os.write(fd, view)
            need(n > 0, "OUTPUT_SHORT_WRITE")
            view = view[n:]
        os.fsync(fd)
    finally:
        os.close(fd)
    need(file_pin(path, len(raw), True) == pin(raw), "OUTPUT_READBACK")


def checkpoint(path, value):
    raw = encoded(value)
    temp = str(path) + ".next"
    write_new(temp, raw)
    os.replace(temp, path)
    need(file_pin(path, len(raw), True) == pin(raw), "CHECKPOINT_READBACK")


def mkdir(path):
    os.mkdir(path, 0o700)
    canonical_dir(str(path), True)


def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="microseconds").replace("+00:00", "Z")


def utc(value):
    need(isinstance(value, str) and value.endswith("Z"), "TIME_UTC")
    try:
        return dt.datetime.fromisoformat(value[:-1] + "+00:00").timestamp()
    except ValueError:
        raise Refusal("TIME_INVALID")


def validate_plan(plan, handoff):
    need(plan["schema"] == SCHEMA + ".plan" and plan["execution_authorization"] is None, "PLAN_SCHEMA")
    need(plan["handoff"] == HANDOFF and handoff["target"] == plan["target"], "PLAN_HANDOFF")
    need(plan["flags"] == FLAGS and plan["external_imports"] == ["Std"], "PLAN_FLAGS")
    lim = plan["limits"]
    need(lim == LIMITS and all(type(v) is int for v in lim.values()), "PLAN_EXACT_LIMITS")
    need({k: lim[k] for k in ("cpu_seconds", "wall_seconds", "address_space_bytes", "stack_bytes", "affinity_count")} ==
         {"cpu_seconds": 1200, "wall_seconds": 1200, "address_space_bytes": 8589934592,
          "stack_bytes": 67108864, "affinity_count": 1}, "PLAN_PROCESS_LIMITS")
    need(type(lim["stream_bytes_combined"]) is int and 0 < lim["stream_bytes_combined"] <= 16777216,
         "PLAN_STREAM_CAP")
    need(lim["native_commands"] == 51 and lim["total_log_bytes"] == 51 * lim["stream_bytes_combined"],
         "PLAN_COMMAND_BUDGET")
    need(type(lim["object_bytes"]) is int and 0 < lim["object_bytes"] <= 268435456, "PLAN_OBJECT_CAP")
    need(lim["aggregate_wall_seconds"] == 51 * 1200 + lim["preparation_seconds"] +
         51 * lim["cleanup_seconds"], "PLAN_AGGREGATE")
    need(1 <= lim["preparation_seconds"] <= 600 and 1 <= lim["cleanup_seconds"] <= 10,
         "PLAN_PREP_CLEANUP")
    need(lim["max_descendants"] == 128 and lim["max_tracked_processes"] == 1024 and
         lim["max_proc_entries"] == 65536, "PLAN_PROCESS_CENSUS")
    rows = handoff["whole_canonical_source_records"]
    need(len(rows) == 25 and len(plan["modules"]) == 25, "MODULE_COUNT")
    meta = [{k: r[k] for k in ("module", "path", "mode", "identity", "imports")} for r in rows]
    need(meta == plan["modules"], "MODULE_METADATA")
    names = [r["module"] for r in rows]
    need(len(set(names)) == 25 and all(MODULE_RE.fullmatch(m) for m in names), "MODULE_NAMES")
    need(sum(r["identity"]["bytes"] for r in rows) == 486353, "SOURCE_BYTES")
    order = plan["topological_order"]
    need(order == handoff["topological_order"] and set(order) == set(names) and len(order) == 25,
         "TOPOLOGICAL_ORDER")
    need(order[-1] == plan["target"], "TARGET_LAST")
    available, edges = set(), 0
    by_name = {r["module"]: r for r in rows}
    for name in order:
        r = by_name[name]
        need(r["path"] == "lean/" + name.replace(".", "/") + ".lean" and r["mode"] == "100644",
             "MODULE_PATH")
        need(len(r["imports"]) == len(set(r["imports"])), "IMPORT_DUPLICATE")
        for imp in r["imports"]:
            if imp != "Std":
                need(imp in available, "IMPORT_CLOSURE")
                edges += 1
        raw = r["complete_utf8"].encode("utf-8")
        match(raw, r["identity"], "SOURCE_IDENTITY")
        need(imports(r["complete_utf8"]) == r["imports"], "SOURCE_ACTUAL_IMPORTS")
        plain = strip(r["complete_utf8"])
        need(not list(banned_matches(plain)) and not list(meta_matches(plain)), "SOURCE_LEXICAL_GUARD")
        available.add(name)
    need(edges == 30, "IMPORT_EDGE_COUNT")
    need(plan["target_endpoints"] == handoff["target_endpoints"] and
         len(set(plan["target_endpoints"])) == 11 and
         all(MODULE_RE.fullmatch(x) for x in plan["target_endpoints"]), "ENDPOINT_SCOPE")
    need(plan["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"], "AXIOM_POLICY")
    need(plan["source_edits"] is False and plan["resume"] is False and
         plan["historical_object_credit"] is False, "FRESH_ONLY")
    return by_name



def tree_files(root, max_files):
    root = canonical_dir(str(root))
    result = []
    pending = [("", root)]
    directories = 0
    while pending:
        prefix, directory = pending.pop()
        directories += 1
        need(directories <= max_files * 2 + 32, "TREE_DIRECTORY_CAP")
        entries = []
        with os.scandir(directory) as scan:
            for entry in scan:
                need(len(entries) < max_files * 2 + 32, "TREE_ENTRY_CAP")
                entries.append(entry)
        entries.sort(key=lambda e: e.name)
        for e in entries:
            name = prefix + e.name
            safe_relative(name)
            st = e.stat(follow_symlinks=False)
            if stat.S_ISDIR(st.st_mode):
                pending.append((name + "/", Path(e.path)))
            else:
                need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1, "TREE_SPECIAL_FILE")
                result.append(name)
                need(len(result) <= max_files, "TREE_FILE_CAP")
    return sorted(result)


def runtime_snapshot(runtime, limits, deadline):
    need(runtime["schema"] == SCHEMA + ".runtime" and runtime["version"] == "Lean4.19.0",
         "RUNTIME_SCHEMA")
    need(runtime["historical_shared_library_equality"] is None, "RUNTIME_HISTORY_UNPROVEN")
    root = canonical_dir(runtime["library_root"])
    need(str(root) == str(Path(runtime["compiler"]["path"]).parent.parent / "lib" / "lean"),
         "RUNTIME_COMPILER_LIBRARY_LAYOUT")
    need(not (root / "P196").exists(), "RUNTIME_P196_SHADOW")
    rows = runtime["library_files"]
    need(0 < len(rows) <= limits["runtime_files"], "RUNTIME_FILE_COUNT")
    names = [r["relative"] for r in rows]
    need(names == sorted(set(names)) and tree_files(root, limits["runtime_files"]) == names,
         "RUNTIME_COMPLETE_LIBRARY")
    observed, total = [], 0
    for row in rows:
        need(time.monotonic() < deadline, "RUNTIME_DEADLINE")
        safe_relative(row["relative"])
        p = file_pin(root / row["relative"], limits["runtime_file_bytes"])
        need(p == valid_pin(row["identity"]), "RUNTIME_LIBRARY_IDENTITY")
        total += p["bytes"]
        need(total <= limits["runtime_total_bytes"], "RUNTIME_BYTES")
        observed.append({"relative": row["relative"], "identity": p})
    binaries = {}
    for role, expected in (("compiler", COMPILER_SHA), ("checker", CHECKER_SHA)):
        row = runtime[role]
        canonical_dir(str(Path(row["path"]).parent))
        p = file_pin(row["path"], limits["runtime_file_bytes"])
        need(p == valid_pin(row["identity"]) and p["sha256"] == expected, "RUNTIME_" + role.upper())
        need(os.access(row["path"], os.X_OK), "RUNTIME_EXECUTABLE")
        binaries[role] = {"path": row["path"], "identity": p}
    shared = runtime["shared_libraries"]
    need(shared and len(shared) <= 128, "RUNTIME_SHARED_SCOPE")
    paths = [r["path"] for r in shared]
    need(len(paths) == len(set(paths)), "RUNTIME_SHARED_DUPLICATE")
    shared_out = []
    for row in shared:
        need(time.monotonic() < deadline, "RUNTIME_DEADLINE")
        p = file_pin(row["path"], limits["runtime_file_bytes"])
        need(p == valid_pin(row["identity"]), "RUNTIME_SHARED_IDENTITY")
        shared_out.append({"path": row["path"], "identity": p})
    need(any("libleanshared" in Path(x["path"]).name for x in shared_out), "RUNTIME_LEAN_SHARED")
    return {"library_root": str(root), "library_files": observed, "binaries": binaries,
            "shared_libraries": shared_out, "historical_shared_library_equality": None,
            "provenance": runtime["provenance"]}


def admission(plan_raw, runtime_raw, decision_raw, args, now=None):
    plan, runtime, decision = map(parsed, (plan_raw, runtime_raw, decision_raw))
    need(decision["schema"] == SCHEMA + ".execution-decision" and
         decision["decision"] == "READY_FOR_EXACT_LOCAL_RUN" and decision["enabled"] is True,
         "LOCAL_ROOT_DECISION_REQUIRED")
    need(decision["plan"] == pin(plan_raw) and decision["runtime"] == pin(runtime_raw) and
         decision["driver"] == file_pin(str(Path(__file__).resolve()), 131072, True) and
         decision["handoff"] == HANDOFF, "LOCAL_DECISION_INPUTS")
    need(decision["executor"] == 945 and type(decision["issuer"]) is int and
         decision["issuer"] > 0, "LOCAL_PARTICIPANTS")
    need(decision["execution_kind"] == "local-owned-processes" and
         decision["github_authority"] is None and decision["native_commands"] == 51,
         "LOCAL_SCOPE")
    need(decision["source_edits"] is False and decision["resume"] is False and
         decision["historical_object_credit"] is False, "LOCAL_FRESH_ONLY")
    need(decision["limits"] == plan["limits"], "LOCAL_LIMITS")
    need(decision["independent_source_review"]["decision"] == "PASS_SOURCE_ONLY" and
         decision["worker_fault_tests"]["status"] == "PASS" and
         decision["worker_fault_tests"]["native_execution"] is False, "LOCAL_REVIEW_TESTS")
    for item in (decision["independent_source_review"]["identity"],
                 decision["worker_fault_tests"]["identity"], decision["current_ownership"]):
        valid_pin(item)
    now = time.time() if now is None else now
    need(utc(decision["not_before"]) <= now and
         now + plan["limits"]["aggregate_wall_seconds"] <= utc(decision["expires_at"]),
         "LOCAL_TIME_HEADROOM")
    need(decision["output_directory"] == args.output and
         decision["claim_directory"] == args.claim_directory, "LOCAL_PATHS")
    need(type(decision["uid"]) is int and decision["uid"] == os.getuid(), "LOCAL_UID")
    need(type(decision["cpu"]) is int and decision["cpu"] in os.sched_getaffinity(0),
         "LOCAL_AFFINITY")
    need(decision["machine"] == {"hostname": os.uname().nodename,
                                "boot_id": Path("/proc/sys/kernel/random/boot_id").read_text().strip()},
         "LOCAL_MACHINE")
    return plan, runtime, decision


def claim_once(directory, authority_raw):
    root = canonical_dir(directory, True)
    path = root / (pin(authority_raw)["sha256"] + ".claim.json")
    write_new(path, encoded({"schema": SCHEMA + ".claim", "authorization": pin(authority_raw),
                            "pid": os.getpid(), "uid": os.getuid(), "created_at": stamp(),
                            "native_started_at_claim": False, "later_execution_requires_phase_ledger": True,
                            "disposition": "CONSUMED_FOR_ONE_LOCAL_ATTEMPT"}))
    return {"path": str(path), "identity": file_pin(path, 65536, True)}


def child_limits(limits, cpu):
    os.sched_setaffinity(0, {cpu})
    need(os.sched_getaffinity(0) == {cpu}, "CHILD_AFFINITY")
    for limit, value in ((resource.RLIMIT_CPU, 1200), (resource.RLIMIT_AS, 8589934592),
                         (resource.RLIMIT_STACK, 67108864), (resource.RLIMIT_CORE, 0),
                         (resource.RLIMIT_FSIZE, limits["object_bytes"])):
        resource.setrlimit(limit, (value, value))
        need(resource.getrlimit(limit) == (value, value), "CHILD_RLIMIT")


def clean_environment(runtime, work):
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LD_PRELOAD", "LD_LIBRARY_PATH"):
        need(not os.environ.get(name), "AMBIENT_RUNTIME_OVERRIDE")
    return {"PATH": str(Path(runtime["compiler"]["path"]).parent) + ":/usr/bin:/bin",
            "HOME": str(work / "home"), "TMPDIR": str(work / "tmp"),
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "LEAN_PATH": str(work / "objects") + ":" + runtime["library_root"],
            "LEAN_NUM_THREADS": "1", "LEAN_ABORT_ON_PANIC": "1"}



def proc_record(pid):
    try:
        raw = Path("/proc/" + str(pid) + "/stat").read_bytes()
    except (FileNotFoundError, ProcessLookupError):
        return None
    need(len(raw) <= 8192, "PROC_STAT_CAP")
    tail = raw.rsplit(b")", 1)[1].split()
    return {"pid": pid, "ppid": int(tail[1]), "group": int(tail[2]), "session": int(tail[3]),
            "birth": int(tail[19]), "state": tail[0].decode("ascii")}


def executable_mappings(pid):
    try:
        with open("/proc/" + str(pid) + "/maps", "rb", buffering=0) as handle:
            raw = handle.read(1048577)
    except (FileNotFoundError, ProcessLookupError):
        return set()
    need(len(raw) <= 1048576, "RUNTIME_MAP_CAP")
    result = set()
    for line in raw.decode("utf-8", errors="strict").splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and "x" in fields[1] and fields[5].startswith("/"):
            need(not fields[5].endswith(" (deleted)"), "RUNTIME_MAP_DELETED")
            path = str(Path(fields[5]).resolve(strict=True))
            result.add(path)
    return result


class Descendants:
    def __init__(self, root_pid, limits):
        self.root = root_pid
        self.limits = limits
        self.known = {}
        self.errors = []
        self.reaped = []
        self.launched = False
        if root_pid is not None:
            self.attach(root_pid)

    def error(self, code):
        if code not in self.errors:
            self.errors.append(code)

    def attach(self, pid):
        self.root = pid
        try:
            rec = proc_record(pid)
            if rec:
                self.known[(pid, rec["birth"])] = rec
        except (OSError, ValueError, Refusal):
            self.error("INITIAL_PROCESS_IDENTITY_UNKNOWN")

    def discover_direct(self):
        # This path remains usable when a full /proc census or Popen itself fails.
        path = "/proc/" + str(os.getpid()) + "/task/" + str(os.getpid()) + "/children"
        with open(path, "rb", buffering=0) as stream:
            raw = stream.read(65537)
        need(len(raw) <= 65536, "DIRECT_CHILD_CENSUS_CAP")
        for value in raw.split():
            pid = int(value)
            rec = proc_record(pid)
            if rec and rec["ppid"] == os.getpid():
                key = (pid, rec["birth"])
                if key in self.known or len(self.known) < self.limits["max_tracked_processes"]:
                    self.known[key] = rec
                else:
                    self.error("TRACKED_PROCESS_BOUND")

    def refresh(self, strict=True):
        table = {}
        with os.scandir("/proc") as entries:
            for entry in entries:
                if not entry.name.isdigit():
                    continue
                need(len(table) < self.limits["max_proc_entries"], "PROC_CENSUS_CAP")
                rec = proc_record(int(entry.name))
                if rec:
                    table[rec["pid"]] = rec
        parents = {os.getpid()}
        root = table.get(self.root)
        if root and (self.root, root["birth"]) in self.known:
            parents.add(self.root)
        chosen = {}
        changed = True
        while changed:
            changed = False
            for pid, rec in table.items():
                key = (pid, rec["birth"])
                if pid == os.getpid():
                    continue
                if rec["ppid"] in parents or key in self.known:
                    if pid not in chosen:
                        chosen[pid] = rec
                        parents.add(pid)
                        changed = True
        for rec in chosen.values():
            key = (rec["pid"], rec["birth"])
            if key in self.known or len(self.known) < self.limits["max_tracked_processes"]:
                self.known[key] = rec
        live = [r for r in chosen.values() if r["state"] != "Z"]
        over = len(live) > self.limits["max_descendants"] or len(chosen) > self.limits["max_tracked_processes"]
        if over:
            self.error("DESCENDANT_BOUND")
            if strict:
                raise Refusal("DESCENDANT_BOUND")
        return list(chosen.values()), over

    def signal_known(self, sig, root_unreaped):
        if self.launched:
            try:
                self.discover_direct()
            except (OSError, ValueError, Refusal):
                self.error("DIRECT_CHILD_CENSUS_ERROR")
        groups = set()
        if root_unreaped and self.root is not None:
            groups.add(self.root)
        for (pid, birth), old in list(self.known.items()):
            try:
                current = proc_record(pid)
                if current and current["birth"] == birth and current["state"] != "Z":
                    groups.add(current["group"])
                    os.kill(pid, sig)
            except (FileNotFoundError, ProcessLookupError):
                pass
            except (OSError, Refusal):
                self.error("SIGNAL_IDENTITY_ERROR")
        for group in groups:
            if group > 1 and group != os.getpgrp():
                try:
                    os.killpg(group, sig)
                except ProcessLookupError:
                    pass
                except OSError:
                    self.error("SIGNAL_GROUP_ERROR")

    def cleanup(self, proc, seconds, kill):
        deadline = time.monotonic() + seconds
        survivors, overflow = [], False
        if proc is not None and self.root is None:
            self.attach(proc.pid)
        if kill:
            self.signal_known(signal.SIGKILL, proc is not None and proc.returncode is None)
        while True:
            try:
                if self.launched:
                    self.discover_direct()
                current, overflow = self.refresh(strict=False)
                survivors = [r for r in current if r["state"] != "Z"]
                if survivors:
                    self.signal_known(signal.SIGKILL, proc is not None and proc.returncode is None)
            except (OSError, ValueError, Refusal):
                self.error("CLEANUP_CENSUS_ERROR")
                self.signal_known(signal.SIGKILL, proc is not None and proc.returncode is None)
                survivors = [{"pid": -1, "birth": None, "state": "UNKNOWN"}]
            if proc is not None:
                try:
                    if proc.returncode is None:
                        proc.wait(timeout=max(0.001, min(0.05, deadline - time.monotonic())))
                except subprocess.TimeoutExpired:
                    pass
                except BaseException:
                    self.error("CLEANUP_WAIT_ERROR")
            for (pid, birth), old in list(self.known.items()):
                if proc is None or pid != proc.pid:
                    try:
                        cur = proc_record(pid)
                        if cur and cur["birth"] == birth and cur["state"] == "Z":
                            waited, status = os.waitpid(pid, os.WNOHANG)
                            if waited:
                                self.reaped.append({"pid": pid, "birth": birth, "wait_status": status,
                                                    "exit_code": os.waitstatus_to_exitcode(status)})
                    except (ChildProcessError, ProcessLookupError):
                        pass
            root_done = proc is None or proc.returncode is not None
            if not survivors and not overflow and root_done:
                return {"complete": not self.errors, "survivors": [], "errors": self.errors,
                        "reaped_descendants": self.reaped}
            if time.monotonic() >= deadline:
                return {"complete": False, "survivors": survivors, "errors": self.errors,
                        "overflow": overflow, "reaped_descendants": self.reaped}
            time.sleep(0.01)


def enable_subreaper():
    need(sys.platform.startswith("linux"), "LINUX_REQUIRED")
    libc = ctypes.CDLL(None, use_errno=True)
    need(libc.prctl(36, 1, 0, 0, 0) == 0, "SUBREAPER_SETUP")
    observed = ctypes.c_int()
    need(libc.prctl(37, ctypes.byref(observed), 0, 0, 0) == 0 and observed.value == 1,
         "SUBREAPER_VERIFY")


def run_process(label, argv, cwd, env, folder, limits, cpu, aggregate_deadline, approved_paths=None):
    global ACTIVE
    started = time.monotonic()
    phase = {"schema": SCHEMA + ".phase", "label": label, "argv": argv, "cwd": str(cwd),
             "started_at": stamp(), "status": "STARTED", "exit_code": None, "failure": None,
             "limits": {k: limits[k] for k in ("cpu_seconds", "wall_seconds", "address_space_bytes",
                                             "stack_bytes", "affinity_count", "stream_bytes_combined")},
             "cpu": cpu, "stream_complete": False, "cleanup": None,
             "native_process_started": False, "spawn_outcome": "NOT_ATTEMPTED"}
    write_new(folder / (label + ".started.json"), encoded(phase))
    stdout = folder / (label + ".stdout")
    stderr = folder / (label + ".stderr")
    handles, pipe_labels = {}, {}
    selector, proc, tracking = selectors.DefaultSelector(), None, None
    consumed, overflow, failure = 0, False, None
    eof = set()
    mapped_paths = set()
    cleanup = {"complete": True, "survivors": [], "errors": []}
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    old_alarm = signal.getsignal(signal.SIGALRM)
    old_timer = signal.getitimer(signal.ITIMER_REAL)
    old_deadline = time.monotonic() + old_timer[0] if old_timer[0] else None
    def wall_alarm(signum, frame):
        raise Refusal("WALL_DEADLINE")
    signal.signal(signal.SIGALRM, wall_alarm)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, min(limits["wall_seconds"],
                                                       aggregate_deadline - time.monotonic())))
    try:
        need(time.monotonic() < aggregate_deadline, "AGGREGATE_DEADLINE")
        for key, path in (("stdout", stdout), ("stderr", stderr)):
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | NOFOLLOW | CLOEXEC, 0o600)
            handles[key] = os.fdopen(fd, "wb", buffering=0)
        guard = Descendants(None, limits)
        existing, over = guard.refresh()
        if existing or over:
            cleanup = {"complete": False, "survivors": existing, "errors": ["PREEXISTING_CHILDREN"],
                       "disposition": "NO_LAUNCH_PREEXISTING_CHILDREN_NOT_SIGNALLED"}
            raise Refusal("PREEXISTING_CHILDREN")
        tracking = guard
        tracking.launched = True
        ACTIVE = (None, tracking, limits["cleanup_seconds"])
        phase["native_process_started"] = None
        phase["spawn_outcome"] = "UNKNOWN_CONSTRUCTOR_OUTCOME"
        proc = subprocess.Popen(argv, cwd=str(cwd), env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                start_new_session=True, close_fds=True,
                                preexec_fn=lambda: child_limits(limits, cpu))
        phase["pid"] = proc.pid
        phase["native_process_started"] = True
        phase["spawn_outcome"] = "PROCESS_RETURNED"
        tracking.attach(proc.pid)
        ACTIVE = (proc, tracking, limits["cleanup_seconds"])
        phase["process_birth"] = next((r["birth"] for r in tracking.known.values()
                                       if r["pid"] == proc.pid), None)
        for name, pipe in (("stdout", proc.stdout), ("stderr", proc.stderr)):
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, name)
            pipe_labels[pipe] = name
        deadline = min(started + limits["wall_seconds"], aggregate_deadline)
        while selector.get_map() or proc.returncode is None:
            now = time.monotonic()
            need(now < deadline, "WALL_DEADLINE")
            current, _ = tracking.refresh()
            if approved_paths is not None:
                for process in current:
                    if process["state"] != "Z":
                        paths = executable_mappings(process["pid"])
                        need(paths <= approved_paths, "RUNTIME_UNAPPROVED_EXECUTABLE_MAPPING")
                        mapped_paths.update(paths)
            code = proc.poll()
            if code is not None:
                current, _ = tracking.refresh()
                need(not [r for r in current if r["pid"] != proc.pid and r["state"] != "Z"],
                     "DESCENDANT_AFTER_EXIT")
            ready = selector.select(min(0.025, deadline - now))
            for key, _ in ready:
                remaining = limits["stream_bytes_combined"] - consumed
                try:
                    block = os.read(key.fileobj.fileno(), min(65536, remaining + 1))
                except BlockingIOError:
                    continue
                if not block:
                    eof.add(key.data)
                    selector.unregister(key.fileobj)
                    continue
                accepted = block[:remaining]
                if accepted:
                    written = handles[key.data].write(accepted)
                    need(written == len(accepted), "STREAM_SHORT_WRITE")
                    consumed += len(accepted)
                if len(block) > remaining:
                    overflow = True
                    raise Refusal("STREAM_OVERFLOW")
            if code is not None and not selector.get_map():
                break
        need(proc.wait(timeout=0.01) == 0, "PROCESS_NONZERO")
        need(approved_paths is None or str(Path(argv[0]).resolve(strict=True)) in mapped_paths,
             "RUNTIME_EXECUTABLE_MAPPING_UNOBSERVED")
    except BaseException as exc:
        failure = exc.code if isinstance(exc, Refusal) else "HOST_" + type(exc).__name__.upper()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        try:
            if tracking is not None:
                cleanup = tracking.cleanup(proc, limits["cleanup_seconds"], kill=failure is not None)
        finally:
            signal.signal(signal.SIGALRM, old_alarm)
            if old_deadline is not None:
                signal.setitimer(signal.ITIMER_REAL, max(0.001, old_deadline - time.monotonic()))
        ACTIVE = None
        for pipe in list(pipe_labels):
            try:
                pipe.close()
            except OSError:
                if failure is None:
                    failure = "PIPE_CLOSE"
        selector.close()
        for handle in handles.values():
            try:
                handle.flush()
                os.fsync(handle.fileno())
                handle.close()
            except OSError:
                if failure is None:
                    failure = "STREAM_CLOSE"
    if proc is not None:
        phase["exit_code"] = proc.returncode
        phase["native_process_started"] = True
        phase["spawn_outcome"] = "PROCESS_RETURNED"
    end_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    phase.update(failure=failure, overflow=overflow, captured_bytes=consumed, cleanup=cleanup,
                 elapsed_seconds=time.monotonic() - started,
                 cpu_user_seconds=end_usage.ru_utime - usage.ru_utime,
                 cpu_system_seconds=end_usage.ru_stime - usage.ru_stime,
                 host_children_highwater_kib=end_usage.ru_maxrss)
    streams = {}
    for name, path in (("stdout", stdout), ("stderr", stderr)):
        if path.exists():
            raw = read_path(str(path), limits["stream_bytes_combined"], True)
            streams[name] = {"path": str(path), "identity": pin(raw)}
            try:
                raw.decode("utf-8", errors="strict")
            except UnicodeError:
                phase["failure"] = phase["failure"] or "STREAM_NOT_UTF8"
    phase["streams"] = streams
    phase["captured_bytes"] = sum(x["identity"]["bytes"] for x in streams.values())
    phase["observed_executable_mappings"] = sorted(mapped_paths)
    phase["runtime_mapping_enforced"] = approved_paths is not None
    phase["stream_complete"] = eof == {"stdout", "stderr"} and not overflow and len(streams) == 2
    phase["status"] = ("PASS" if phase["exit_code"] == 0 and phase["failure"] is None and
                       phase["stream_complete"] and cleanup["complete"] else "FAILED")
    write_new(folder / (label + ".result.json"), encoded(phase))
    return phase

"""Shared lexical checks for active and archived Lean source.

These checks are an early warning, not a replacement for Lean compilation,
lean4checker kernel replay, or a declaration's axiom audit.
"""
import re

_STRING = re.compile(r'"(?:\\.|[^"\\])*"', re.S)


def strip(src):
    """Remove nested comments and strings, preserving comment newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        candidates = ((src.find(t, i), t) for t in (("/-", "-/") if depth else ("/-", "--", '"')))
        j, token = min(((p, t) for p, t in candidates if p >= 0), default=(n, None))
        out.append("\n" * src.count("\n", i, j) if depth else src[i:j])
        if token is None: break
        i = j + len(token)
        if token == "/-": depth += 1
        elif depth: depth -= 1
        elif token == '"':
            string = _STRING.match(src, j)
            out.append('""'); i = string.end() if string else n
        else:  # line comment
            j = src.find("\n", i); i = n if j < 0 else j; continue
    return "".join(out)


BANNED = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s", re.M)
# The independent kernel replay remains the real guard against bypasses.
META = re.compile(r"set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|"
                  r"implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)"
                  r"(?![\w'])|@\[\s*extern", re.M)


def banned_matches(src):
    # Large generated certificates contain no candidate tokens. Native substring
    # search avoids running an anchored, Unicode-aware regex over megabytes of data.
    return BANNED.finditer(src) if any(t in src for t in ("sorry", "admit", "native_decide", "axiom")) else ()


def meta_matches(src):
    tokens = ("debug.", "run_cmd", "run_elab", "run_meta", "addDecl", "addAndCompile", "implemented_by",
              "unsafe", "modifyEnv", "setEnv", "initialize", "elab", "#eval", "extern")
    return META.finditer(src) if any(t in src for t in tokens) else ()


def imports(src):
    """Return imported module names after removing comments and strings."""
    return [m for line in re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)", strip(src), re.M)
            for m in line.split()]



def object_snapshot(work, modules, limits):
    root = work / "objects"
    expected = {m.replace(".", "/") + ".olean": m for m in modules}
    need(tree_files(root, 26) == sorted(expected), "OBJECT_FILE_SET")
    out = {}
    for relative, module in expected.items():
        path = root / relative
        st = os.lstat(path)
        need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and st.st_uid == os.getuid() and
             st.st_size > 0 and st.st_mode & 0o111 == 0, "OBJECT_TYPE")
        out[module] = {"relative": relative, "identity": file_pin(path, limits["object_bytes"], True),
                       "device": st.st_dev, "inode": st.st_ino, "mode": stat.S_IMODE(st.st_mode),
                       "mtime_ns": st.st_mtime_ns, "ctime_ns": st.st_ctime_ns}
    return out


def source_snapshot(work, rows):
    expected = sorted(r["path"][5:] for r in rows.values())
    need(tree_files(work / "sources", 25) == expected, "SOURCE_FILE_SET")
    out = {}
    for module, row in rows.items():
        p = file_pin(work / "sources" / row["path"][5:], row["identity"]["bytes"], True)
        need(p == row["identity"], "SOURCE_FINAL_IDENTITY")
        out[module] = p
    return out


def audit_text(plan):
    return ("import " + plan["target"] + "\nset_option pp.fullNames true\n"
            "set_option pp.universes true\n" +
            "".join("#check " + e + "\n#print axioms " + e + "\n" for e in plan["target_endpoints"]))


def audit_observations(raw, endpoints):
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeError:
        raise Refusal("AUDIT_UTF8")
    found = {}
    matches = list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text))
    matches += list(re.finditer(r"'([^']+)' does not depend on any axioms", text))
    for match in matches:
        name = match.group(1)
        need(name not in found, "AUDIT_DUPLICATE")
        values = ([v.strip() for v in match.group(2).split(",") if v.strip()]
                  if match.lastindex == 2 else [])
        need(len(values) == len(set(values)) and set(values) <= ALLOWED_AXIOMS, "AUDIT_FORBIDDEN_AXIOM")
        found[name] = sorted(values)
    need(set(found) == set(endpoints) and len(found) == 11, "AUDIT_ENDPOINT_COVERAGE")
    for endpoint in endpoints:
        starts = list(re.finditer(r"(?m)^" + re.escape(endpoint) + r"(?=\s|:)", text))
        need(len(starts) == 1, "AUDIT_TYPE_COVERAGE")
        section = text[starts[0].start():]
        end = re.search(r"(?m)^'" + re.escape(endpoint) + r"' ", section)
        need(end is not None and ":" in section[:end.start()], "AUDIT_TYPE_BODY")
    return found


def ensure_runtime_program(runtime, kind):
    role = "checker" if kind == "replay" else "compiler"
    row = runtime[role]
    need(file_pin(row["path"], 536870912) == row["identity"], "EXECUTABLE_CHANGED")
    for lib in runtime["shared_libraries"]:
        need(file_pin(lib["path"], 536870912) == lib["identity"], "SHARED_LIBRARY_CHANGED")
    return row["path"]


def execute_work(plan, handoff, runtime, authority, work, state, deadline, runner=run_process):
    rows = {r["module"]: r for r in handoff["whole_canonical_source_records"]}
    lim = plan["limits"]
    env = clean_environment(runtime, work)
    built = []
    accepted_objects = {}
    initial_sources = source_snapshot(work, rows)
    total_logs = 0
    approved_paths = {runtime["compiler"]["path"], runtime["checker"]["path"]}
    approved_paths.update(x["path"] for x in runtime["shared_libraries"])
    approved_paths.update(str(Path(runtime["library_root"]) / x["relative"]) for x in runtime["library_files"])

    def phase(kind, module, argv, folder, label):
        nonlocal total_logs
        need(len(state["phases"]) < 51, "NATIVE_COMMAND_COUNT")
        attempt = {"kind": kind, "module": module, "label": label,
                   "status": "PENDING_RECEIPT", "native_process_started": None}
        state.setdefault("attempts", []).append(attempt)
        checkpoint(work / "CHECKPOINT.json", state)
        rec = runner(label, argv, work / "sources", env, folder, lim, authority["cpu"], deadline,
                     approved_paths=approved_paths)
        attempt["status"] = "RECEIPT_RETAINED"
        attempt["native_process_started"] = rec["native_process_started"]
        rec["kind"], rec["module"] = kind, module
        state["phases"].append(rec)
        total_logs += rec["captured_bytes"]
        state["total_log_bytes"] = total_logs
        need(total_logs <= lim["total_log_bytes"], "TOTAL_LOG_CAP")
        checkpoint(work / "CHECKPOINT.json", state)
        need(rec["status"] == "PASS", "PHASE_FAILED_" + kind.upper())
        return rec

    for index, module in enumerate(plan["topological_order"]):
        row = rows[module]
        folder = work / "stages" / ("%02d" % index)
        mkdir(folder)
        object_path = work / "objects" / (module.replace(".", "/") + ".olean")
        object_path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        need(not object_path.exists() and not object_path.is_symlink(), "OBJECT_PREEXISTS")
        need(object_snapshot(work, built, lim) == accepted_objects, "OBJECT_BEFORE_COMPILE")
        need(file_pin(work / "sources" / row["path"][5:], row["identity"]["bytes"], True) ==
             row["identity"], "SOURCE_BEFORE_COMPILE")
        lean = ensure_runtime_program(runtime, "compile")
        state["modules"][index]["compile"] = "STARTED"
        checkpoint(work / "CHECKPOINT.json", state)
        phase("compile", module, [lean] + FLAGS + ["-o", str(object_path), row["path"][5:]],
              folder, "compile")
        state["modules"][index]["compile"] = "PASS"
        built.append(module)
        now_objects = object_snapshot(work, built, lim)
        need(all(now_objects[m] == accepted_objects[m] for m in accepted_objects),
             "PRIOR_OBJECT_CHANGED_BY_COMPILE")
        accepted_objects = now_objects
        state["modules"][index]["object"] = now_objects[module]
        checker = ensure_runtime_program(runtime, "replay")
        state["modules"][index]["replay"] = "STARTED"
        checkpoint(work / "CHECKPOINT.json", state)
        phase("replay", module, [checker, "-v", module], folder, "replay")
        need(object_snapshot(work, built, lim) == accepted_objects, "OBJECT_CHANGED_BY_REPLAY")
        state["modules"][index]["replay"] = "PASS_SAME_OBJECT"
        state["official_replay_coverage"].append(module)
        checkpoint(work / "CHECKPOINT.json", state)

    audit = work / "audit" / "ImportedAudit.lean"
    write_new(audit, audit_text(plan).encode("utf-8"))
    lean = ensure_runtime_program(runtime, "audit")
    rec = phase("audit", plan["target"], [lean] + FLAGS + [str(audit)], work / "audit", "audit")
    need(object_snapshot(work, built, lim) == accepted_objects, "OBJECT_CHANGED_BY_AUDIT")
    audit_output = (read_path(rec["streams"]["stdout"]["path"], lim["stream_bytes_combined"], True) +
                    b"\n" + read_path(rec["streams"]["stderr"]["path"], lim["stream_bytes_combined"], True))
    observations = audit_observations(audit_output, plan["target_endpoints"])
    state["target_audit"] = {"status": "PASS_IMPORTED_TYPES_AND_ALLOWED_AXIOMS",
                             "source": file_pin(audit, 65536, True), "observations": observations,
                             "target_object": accepted_objects[plan["target"]]}
    need(source_snapshot(work, rows) == initial_sources, "SOURCE_CHANGED")
    need(len(state["official_replay_coverage"]) == 25 and
         state["official_replay_coverage"] == plan["topological_order"] and
         len(state["phases"]) == 51, "COMPLETE_STAGE_COVERAGE")
    state["objects"] = accepted_objects
    state["sources"] = initial_sources
    return state



def main_run(args):
    need(sys.platform.startswith("linux") and NOFOLLOW, "SUPPORTED_HOST")
    os.umask(0o077)
    plan_raw = read_path(args.plan, 2097152, True)
    runtime_raw = read_path(args.runtime, 16777216, True)
    decision_raw = read_path(args.decision, 262144, True)
    for raw, expected in ((plan_raw, args.plan_sha256), (runtime_raw, args.runtime_sha256),
                          (decision_raw, args.decision_sha256)):
        need(re.fullmatch("[0-9a-f]{64}", expected) and pin(raw)["sha256"] == expected, "CLI_CONTROL_PIN")
    handoff_raw = read_path(args.handoff, HANDOFF["bytes"], True)
    match(handoff_raw, HANDOFF, "HANDOFF_WHOLE_IDENTITY")
    handoff = parsed(handoff_raw)
    plan, runtime, decision = admission(plan_raw, runtime_raw, decision_raw, args)
    rows = validate_plan(plan, handoff)
    parent = canonical_dir(str(Path(args.output).parent), True)
    need(str(parent / Path(args.output).name) == args.output and
         not Path(args.output).exists() and not Path(args.output).is_symlink(), "OUTPUT_FRESH")
    canonical_dir(args.claim_directory, True)
    clean_environment(runtime, Path(args.output))
    start = time.monotonic()
    deadline = min(start + plan["limits"]["aggregate_wall_seconds"],
                   start + utc(decision["expires_at"]) - time.time())
    prepared_by = min(deadline, start + plan["limits"]["preparation_seconds"])
    signal.signal(signal.SIGALRM, interrupted)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, prepared_by - time.monotonic()))
    try:
        runtime_before = runtime_snapshot(runtime, plan["limits"], prepared_by)
    finally:
        signal.setitimer(signal.ITIMER_REAL, max(0.001, deadline - time.monotonic()))
    need(time.monotonic() < prepared_by, "PREPARATION_DEADLINE")
    claim = claim_once(args.claim_directory, decision_raw)
    work = Path(args.output)
    mkdir(work)
    for name in ("sources", "objects", "stages", "audit", "home", "tmp", "controls"):
        mkdir(work / name)
    state = {"schema": SCHEMA + ".result", "status": "PREPARING", "started_at": stamp(),
             "plan": pin(plan_raw), "handoff": HANDOFF, "runtime_manifest": pin(runtime_raw),
             "execution_decision": pin(decision_raw), "claim": claim,
             "modules": [{"module": m, "compile": "NOT_ATTEMPTED", "replay": "NOT_ATTEMPTED",
                          "object": None} for m in plan["topological_order"]],
             "phases": [], "attempts": [], "official_replay_coverage": [], "target_audit": None,
             "total_log_bytes": 0, "runtime_before": runtime_before, "runtime_after": None,
             "root_acceptance": None, "historical_object_credit": False, "source_edits": False}
    for name, raw in (("plan.json", plan_raw), ("runtime.json", runtime_raw),
                      ("execution-decision.json", decision_raw), ("source-handoff.json", handoff_raw)):
        write_new(work / "controls" / name, raw)
    for module in plan["topological_order"]:
        row = rows[module]
        path = work / "sources" / row["path"][5:]
        path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        write_new(path, row["complete_utf8"].encode("utf-8"))
    failure = None
    checkpoint(work / "CHECKPOINT.json", state)
    try:
        enable_subreaper()
        need(tree_files(work / "objects", 25) == [], "FRESH_OBJECT_TREE")
        state["status"] = "RUNNING"
        checkpoint(work / "CHECKPOINT.json", state)
        execute_work(plan, handoff, runtime, decision, work, state, deadline)
        state["runtime_after"] = runtime_snapshot(runtime, plan["limits"], deadline)
        need(state["runtime_after"] == runtime_before, "RUNTIME_CHANGED")
        need(time.monotonic() <= deadline, "AGGREGATE_DEADLINE")
        state["status"] = "PASS_LOCAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOMS"
    except BaseException as exc:
        failure = exc.code if isinstance(exc, Refusal) else "HOST_" + type(exc).__name__.upper()
        state["status"] = "FAILED_NO_ACCEPTANCE"
        state["failure"] = failure
        for row in state["modules"]:
            for key in ("compile", "replay"):
                if row[key] == "STARTED":
                    row[key] = "FAILED_OR_INTERRUPTED_SEE_TRUE_PHASE"
        try:
            state["source_after_failure"] = source_snapshot(work, rows)
            state["objects_after_failure"] = [
                {"relative": relative,
                 "identity": file_pin(work / "objects" / relative, plan["limits"]["object_bytes"], True)}
                for relative in tree_files(work / "objects", 26)]
        except BaseException as capture:
            state["failure_inventory"] = capture.code if isinstance(capture, Refusal) else type(capture).__name__
    state["finished_at"] = stamp()
    state["elapsed_seconds"] = time.monotonic() - start
    unknown = sum(a["native_process_started"] is None for a in state["attempts"])
    known = sum(a["native_process_started"] is True for a in state["attempts"])
    state["native_processes_started"] = None if unknown else known
    state["known_native_processes_started"] = known
    state["attempts_with_unknown_spawn_outcome"] = unknown
    checkpoint(work / "CHECKPOINT.json", state)
    raw = encoded(state)
    write_new(work / "RESULT.json", raw)
    print(encoded({"status": state["status"], "result": pin(raw),
                   "native_processes_started": state["native_processes_started"],
                   "official_replay_count": len(state["official_replay_coverage"]),
                   "root_acceptance": None}).decode("ascii"), end="", flush=True)
    return 0 if failure is None else 1


def interrupted(signum, frame):
    raise Refusal("HOST_SIGNAL_" + str(signum))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("plan", "runtime", "decision", "handoff", "output", "claim-directory"):
        parser.add_argument("--" + name, required=True)
    for name in ("plan", "runtime", "decision"):
        parser.add_argument("--" + name + "-sha256", required=True)
    args = parser.parse_args()
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, interrupted)
    try:
        return main_run(args)
    except BaseException as exc:
        if ACTIVE is not None:
            proc, tracking, seconds = ACTIVE
            tracking.cleanup(proc, seconds, kill=True)
        code = exc.code if isinstance(exc, Refusal) else "HOST_" + type(exc).__name__.upper()
        print(encoded({"status": "FAILED_NO_ACCEPTANCE", "failure": code,
                       "root_acceptance": None}).decode("ascii"), end="", flush=True)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


if __name__ == "__main__":
    sys.exit(main())
