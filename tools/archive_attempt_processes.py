#!/usr/bin/env python3
"""Bound archive cancellation cleanup to one recorded attempt, never a name.

Linux pidfds prevent PID reuse from redirecting signals. A subreaper retains
nested sessions started by the unchanged canonical runner. This helper makes
no compiler, proof-acceptance or cache-acceptance decision.
"""
from __future__ import annotations

import ctypes
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import select
import signal
import subprocess
import time

REPOSITORY = "taco-jpg/p196-algorithm"
CONTRACT = "f0226331937874c910faa84d6bf48c4f426e94a3"
RECORD = "attempt-processes.json"
TERMINAL = {"completed-quiescent", "cancelled-quiescent"}


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def write(path, value):
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def binding(work, diagnostics, package, fingerprint):
    work, diagnostics = Path(work).resolve(strict=True), Path(diagnostics).resolve(strict=True)
    env = {key: os.environ.get(key, "") for key in
           ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID",
            "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
    if (env["GITHUB_REPOSITORY"] != REPOSITORY
            or not env["GITHUB_REF"].startswith("refs/heads/")
            or not re.fullmatch(r"[0-9a-f]{40}", env["GITHUB_SHA"])
            or any(not re.fullmatch(r"[1-9]\d*", env[key]) for key in
                   ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"))
            or not re.fullmatch(r"[A-Za-z0-9_-]+", env["GITHUB_JOB"])):
        raise ValueError("process tracking requires an exact workflow attempt identity")
    prep = json.loads((work / "archive-preparation.json").read_bytes())
    if (not re.fullmatch(r"K[78]C\d{3}", package)
            or not re.fullmatch(r"[0-9a-f]{64}", fingerprint)
            or prep.get("input_fingerprint") != fingerprint
            or prep.get("selected_packages") != [package]):
        raise ValueError("process tracking package or preparation identity differs")
    if work == diagnostics or diagnostics.is_relative_to(work):
        raise ValueError("process records require a separate diagnostic directory")
    return {"workflow": env, "contract_commit": CONTRACT, "package": package,
            "input_fingerprint": fingerprint, "work": str(work),
            "diagnostics": str(diagnostics),
            "preparation_sha256": digest(work / "archive-preparation.json"),
            "boot_id": Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
            "uid": os.getuid(), "helper_sha256": digest(__file__)}


def identity(pid):
    """Immutable start tick and UID guard identity; command lines are evidence."""
    proc = Path("/proc") / str(pid)
    tail = (proc / "stat").read_text().rsplit(") ", 1)[1].split()
    status = (proc / "status").read_text()
    uid = next(int(line.split()[1]) for line in status.splitlines() if line.startswith("Uid:"))
    return {"pid": pid, "start_ticks": int(tail[19]), "uid": uid,
            "ppid": int(tail[1]), "process_group": int(tail[2]), "session": int(tail[3]),
            "state": tail[0],
            "cmdline_sha256": hashlib.sha256((proc / "cmdline").read_bytes()).hexdigest()}


def same_process(actual, expected):
    return all(actual.get(k) == expected.get(k) for k in ("pid", "start_ticks", "uid"))


def children(pid):
    # Some Linux sandboxes omit task/*/children. An empty glob is not evidence
    # of no children: use exact PPID relationships from /proc/*/stat instead.
    before = identity(pid)
    task = Path("/proc") / str(pid) / "task"
    paths = [thread / "children" for thread in task.iterdir()]
    result = set()
    direct = bool(paths) and all(path.is_file() for path in paths)
    if direct:
        try:
            for path in paths:
                result.update(map(int, path.read_text().split()))
        except FileNotFoundError:
            direct = False
            result.clear()
    if not direct:
        for process in Path("/proc").iterdir():
            if not process.name.isdigit():
                continue
            try:
                fields = (process / "stat").read_text().rsplit(") ", 1)[1].split()
                if int(fields[1]) == pid:
                    result.add(int(process.name))
            except FileNotFoundError:
                continue
    if not same_process(identity(pid), before):
        raise ValueError("parent identity changed during child discovery")
    return sorted(result)


def ancestors():
    result, pid = set(), os.getpid()
    while pid > 0 and pid not in result:
        result.add(pid)
        try:
            pid = identity(pid)["ppid"]
        except FileNotFoundError:
            break
    return result


def open_owned(expected, protected, parent=None):
    pid = expected.get("pid")
    if (type(pid) is not int or pid <= 1 or pid in protected
            or expected.get("uid") != os.getuid()):
        raise ValueError("refusing protected, foreign or invalid process identity")
    if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
        raise ValueError("safe cancellation requires Linux pidfd support")
    try:
        fd = os.pidfd_open(pid)
    except ProcessLookupError:
        return None
    try:
        actual = identity(pid)
        if not same_process(actual, expected) or (parent is not None and actual["ppid"] != parent):
            raise ValueError("process identity or immediate ownership changed")
        return fd, actual
    except FileNotFoundError:
        os.close(fd)
        return None
    except BaseException:
        os.close(fd)
        raise


def alive(fd):
    return not select.select([fd], [], [], 0)[0]


def send(fd, signum):
    try:
        signal.pidfd_send_signal(fd, signum)
        return True
    except ProcessLookupError:
        return False


def all_threads_stopped(pid):
    observed = 0
    for path in (Path("/proc") / str(pid) / "task").glob("*/stat"):
        try:
            state = path.read_text().rsplit(") ", 1)[1].split()[0]
            observed += 1
            if state not in ("T", "t", "Z", "X"):
                return False
        except FileNotFoundError:
            continue
    if not observed:
        raise ValueError("no readable thread state; cannot establish quiescence")
    return True


def stop_tree(anchor, include_anchor=False, timeout=4.0):
    """Freeze and stop only a proven attempt tree, including nested sessions.

    The caller is the idle subreaper or a later explicit cancellation step.
    Only exact parent relationships select descendants; no name/group match does.
    Unproved ownership aborts cleanup and resumes only processes we froze.
    """
    if not (0 < timeout <= 10):
        raise ValueError("cleanup timeout is outside the bounded range")
    actual = identity(anchor["pid"])
    if not same_process(actual, anchor) or actual["uid"] != os.getuid():
        raise ValueError("recorded supervisor identity changed")
    if not include_anchor and anchor["pid"] != os.getpid():
        raise ValueError("only the live supervisor may exclude itself from cleanup")
    protected = ancestors()
    if include_anchor and anchor["pid"] in protected:
        raise ValueError("refusing to stop the preservation caller or its ancestors")
    deadline, owned, seen = time.monotonic() + timeout, [], set()
    killed = False

    def remaining():
        if time.monotonic() >= deadline:
            raise TimeoutError("attempt process quiescence exceeded its deadline")

    def freeze(expected, parent=None):
        key = (expected["pid"], expected["start_ticks"])
        if key in seen:
            return
        remaining()
        opened = open_owned(expected, protected, parent)
        if opened is None:
            return
        fd, current = opened
        owned.append((fd, current)); seen.add(key)
        if not alive(fd):
            return
        if not send(fd, signal.SIGSTOP):
            return
        while alive(fd):
            remaining()
            try:
                now = identity(current["pid"])
            except FileNotFoundError:
                break
            if not same_process(now, current):
                raise ValueError("process changed while freezing its tree")
            if all_threads_stopped(current["pid"]):
                break
            time.sleep(0.01)
        if alive(fd):
            # Recheck after freezing descendants: a dying intermediate parent
            # can have reparented a child to this stopped subreaper.
            for _ in range(3):
                previous = len(seen)
                for child in children(current["pid"]):
                    try:
                        freeze(identity(child), current["pid"])
                    except FileNotFoundError:
                        continue
                if len(seen) == previous:
                    break
            else:
                raise ValueError("frozen parent child ownership did not stabilize")

    try:
        if include_anchor:
            freeze(anchor)
        else:
            # The subreaper also owns descendants whose intermediate parent
            # exited. This supervisor launches nothing while performing cleanup.
            for _ in range(3):
                previous = len(seen)
                for child in children(anchor["pid"]):
                    try:
                        freeze(identity(child), anchor["pid"])
                    except FileNotFoundError:
                        continue
                if len(seen) == previous:
                    break
            else:
                raise ValueError("attempt child ownership did not stabilize")
        # Every owned process is stopped before any termination. SIGKILL avoids
        # letting a cancellation handler fork a new writer during a grace period.
        # Each pidfd addresses only its exact previously checked process.
        killed = True
        for fd, _ in reversed(owned):
            if alive(fd):
                send(fd, signal.SIGKILL)
        while any(alive(fd) for fd, _ in owned):
            remaining()
            time.sleep(0.01)
        if not include_anchor:
            for pid in children(anchor["pid"]):
                try:
                    if identity(pid)["state"] not in ("Z", "X"):
                        raise ValueError("an attempt writer survived cleanup")
                except FileNotFoundError:
                    continue
            while True:
                try:
                    pid, _ = os.waitpid(-1, os.WNOHANG)
                    if pid == 0:
                        break
                except ChildProcessError:
                    break
        return {"status": "quiescent", "stopped_processes": [p for _, p in owned],
                "signals": ["SIGSTOP", "SIGKILL"], "timeout_seconds": timeout,
                "finished_at_utc": utc(), "scope": "recorded attempt tree only"}
    finally:
        for fd, _ in owned:
            try:
                if not killed and alive(fd):
                    send(fd, signal.SIGCONT)
            finally:
                os.close(fd)


def supervise(command, cwd, env, work, diagnostics, package, fingerprint):
    """Preserve argv, environment, streams and status; supervise only this attempt."""
    if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
        raise ValueError("process supervision requires Linux pidfd support")
    context = binding(work, diagnostics, package, fingerprint)
    path = Path(diagnostics) / RECORD
    if path.exists() or children(os.getpid()):
        raise ValueError("process supervision requires a fresh record and no pre-existing children")
    libc = ctypes.CDLL(None, use_errno=True)
    previous = ctypes.c_int()
    if libc.prctl(37, ctypes.byref(previous), 0, 0, 0) or libc.prctl(36, 1, 0, 0, 0):
        raise OSError(ctypes.get_errno(), "cannot establish an attempt subreaper")
    cancelled = []
    handlers = {s: signal.getsignal(s) for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
    record = {"schema": 1, "binding": context, "supervisor": identity(os.getpid()),
              "command": list(command), "cwd": str(Path(cwd).resolve()), "status": "launching",
              "subreaper": True, "started_at_utc": utc(), "quiescent": False}
    child = None
    try:
        for signum in handlers:
            signal.signal(signum, lambda number, frame: cancelled.append(number))
        write(path, record)
        child = subprocess.Popen(command, cwd=cwd, env=env, start_new_session=True)
        record.update(status="running", child=identity(child.pid))
        write(path, record)
        while child.poll() is None and not cancelled:
            time.sleep(0.05)
        if cancelled:
            record.update(status="cancelling", cancellation_signal=cancelled[0])
            write(path, record)
            record["cleanup"] = stop_tree(record["supervisor"])
            child.returncode = -signal.SIGKILL
            record.update(status="cancelled-quiescent", quiescent=True, return_code=128 + cancelled[0])
        else:
            record["return_code"] = child.returncode
            live = [identity(pid) for pid in children(os.getpid())]
            if any(p["state"] not in ("Z", "X") for p in live):
                raise ValueError("canonical command exited with live attempt descendants")
            while True:
                try:
                    pid, _ = os.waitpid(-1, os.WNOHANG)
                    if pid == 0:
                        break
                except ChildProcessError:
                    break
            record.update(status="completed-quiescent", quiescent=True)
        record["finished_at_utc"] = utc()
        write(path, record)
        return subprocess.CompletedProcess(command, record["return_code"])
    except BaseException as error:
        record.update(status="process-supervision-incomplete", quiescent=False, error=repr(error))
        write(path, record)
        raise
    finally:
        for signum, handler in handlers.items():
            signal.signal(signum, handler)
        libc.prctl(36, previous.value, 0, 0, 0)


def ensure_quiescent(work, diagnostics, package, fingerprint, cancelled=False):
    """Validate completion or stop a still-live, explicitly cancelled own tree.

    Old attempts or abruptly killed supervisors without a completed cleanup record
    cannot prove orphan ownership. They are rejected without guessing targets.
    """
    context = binding(work, diagnostics, package, fingerprint)
    path = Path(diagnostics) / RECORD
    if not path.is_file():
        raise ValueError("older attempt has no safe process identity record; automatic cleanup unavailable")
    record = json.loads(path.read_bytes())
    if record.get("schema") != 1 or record.get("binding") != context or record.get("subreaper") is not True:
        raise ValueError("process record differs from current source, host or workflow attempt")
    if record.get("status") not in TERMINAL or record.get("quiescent") is not True:
        if not cancelled:
            raise ValueError("attempt is not quiescent and is not explicitly cancelled")
        try:
            actual = identity(record["supervisor"]["pid"])
        except FileNotFoundError:
            raise ValueError("supervisor exited without complete cleanup; orphan ownership is unproved") from None
        if not same_process(actual, record["supervisor"]):
            raise ValueError("supervisor PID was reused; no process will be signalled")
        cleanup = stop_tree(record["supervisor"], include_anchor=True)
        record.update(status="cancelled-quiescent", quiescent=True, cleanup=cleanup,
                      finished_at_utc=utc(), preservation_step_completed_cleanup=True)
        write(path, record)
    supervisor = record["supervisor"]
    try:
        actual = identity(supervisor["pid"])
        if same_process(actual, supervisor) and actual["state"] not in ("Z", "X"):
            raise ValueError("recorded supervisor is still running; preservation must wait for its exit")
    except FileNotFoundError:
        pass
    return {"record_sha256": digest(path), "record_filename": RECORD,
            "status": record["status"], "binding": context, "quiescent": True,
            "verification_claimed": False}
