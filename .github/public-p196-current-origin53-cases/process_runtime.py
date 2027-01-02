#!/usr/bin/env python3
"""Bounded subprocess recording for ordinary public repository maintenance.

This module retains the general file/process primitives listed in its exact
source correspondence. It performs no native proof admission, private session
operation, protected cache restoration, publication, or network operation.
The calling maintenance job selects only the authorized public repository
commands and keeps the original repository validators unchanged.
"""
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

SCHEMA = "p196.public.repository-maintenance"
NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
CLOEXEC = getattr(os, "O_CLOEXEC", 0)
ACTIVE = None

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


def child_limits(limits, cpu):
    os.sched_setaffinity(0, {cpu})
    need(os.sched_getaffinity(0) == {cpu}, "CHILD_AFFINITY")
    for limit, value in ((resource.RLIMIT_CPU, 1200), (resource.RLIMIT_AS, 8589934592),
                         (resource.RLIMIT_STACK, 67108864), (resource.RLIMIT_CORE, 0),
                         (resource.RLIMIT_FSIZE, limits["object_bytes"])):
        resource.setrlimit(limit, (value, value))
        need(resource.getrlimit(limit) == (value, value), "CHILD_RLIMIT")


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

