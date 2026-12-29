#!/usr/bin/env python3
"""Finite Linux supervisor with complete separate streams and descendant cleanup."""
import ctypes
import errno
import hashlib
import os
from pathlib import Path
import resource
import selectors
import signal
import stat
import subprocess
import time
from policy import GIB, MIB, LIMITS, need, file_identity, no_symlink, write_json

def become_subreaper():
    libc = ctypes.CDLL(None, use_errno=True)
    need(libc.prctl(36, 1, 0, 0, 0) == 0, "Linux child-subreaper setup")

def process_identity(pid):
    try:
        fields = (Path("/proc") / str(pid) / "stat").read_text().rsplit(") ", 1)[1].split()
        return {"state": fields[0], "ppid": int(fields[1]), "group": int(fields[2]),
                "session": int(fields[3]), "start": int(fields[19])}
    except (FileNotFoundError, ProcessLookupError):
        return None

def process_table():
    result = {}
    directories = list(Path("/proc").iterdir())
    need(len(directories) <= 65536, "Process-table bound")
    for path in directories:
        if not path.name.isdigit():
            continue
        try:
            raw = (path / "stat").read_text()
            fields = raw.rsplit(") ", 1)[1].split()
            result[int(path.name)] = {"state": fields[0], "ppid": int(fields[1]),
                                     "group": int(fields[2]), "session": int(fields[3]),
                                     "start": int(fields[19])}
        except (FileNotFoundError, ProcessLookupError):
            continue
    return result

def descendants(table, root):
    found, frontier = set(), {root}
    while frontier:
        next_frontier = {pid for pid, row in table.items()
                         if row["ppid"] in frontier and pid not in found and pid != root}
        found.update(next_frontier)
        frontier = next_frontier
        need(len(found) <= LIMITS["process_limit"], "Descendant process bound")
    return found

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*GIB, 8*GIB))
    resource.setrlimit(resource.RLIMIT_STACK, (64*MIB, 64*MIB))
    resource.setrlimit(resource.RLIMIT_FSIZE, (GIB, GIB))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1201))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def run(label, argv, cwd, env, output, wall, stream_limit=4*MIB,
        term_seconds=20, reap_seconds=5):
    need(label and all(c.isalnum() or c in "-_" for c in label), "Simple command label")
    need(isinstance(argv, list) and argv and all(isinstance(a, str) and "\0" not in a for a in argv),
         "Exact command argv")
    need(0 < wall <= 18000 and 0 < stream_limit <= 4*MIB and
         0 < term_seconds <= 20 and 0 < reap_seconds <= 5, "Reviewed supervisor envelope")
    output = no_symlink(output)
    output.mkdir(parents=True, exist_ok=False)
    become_subreaper()
    owner = os.getpid()
    need(not descendants(process_table(), owner), "Supervisor starts without other children")
    started = time.monotonic()
    receipt = {"schema": "p196.isolated14.command.v1", "label": label,
               "argv": argv, "cwd": str(cwd), "environment": env,
               "wall_seconds": wall, "stream_limit_each_bytes": stream_limit,
               "term_seconds": term_seconds, "reap_seconds": reap_seconds,
               "true_returncode": None, "runner_exit_code": None,
               "timed_out": False, "overflow": False, "interruption": None,
               "exception": None, "cleanup_complete": False,
               "complete_streams": False, "unexpected_descendants": False,
               "passed": False, "tracked_processes": [], "cleanup_census_error": None}
    process, selector, streams = None, selectors.DefaultSelector(), {}
    tracked, observed = {}, {"stdout": 0, "stderr": 0}
    previous, term_at, kill_at = {}, None, None

    def signal_handler(number, frame):
        receipt["interruption"] = number

    def refresh():
        table = process_table()
        ids = descendants(table, owner)
        for pid in ids:
            key = (pid, table[pid]["start"])
            if key not in tracked:
                need(len(tracked) < LIMITS["process_limit"], "Retained process identity bound")
                tracked[key] = table[pid]
        need(len(tracked) <= LIMITS["process_limit"], "Retained process identity bound")
        return table, {(pid, start) for pid, start in tracked
                       if pid in table and table[pid]["start"] == start and table[pid]["state"] != "Z"}

    def cleanup_view():
        try:
            return refresh()
        except BaseException as error:
            receipt["cleanup_census_error"] = type(error).__name__ + ": " + str(error)
            living = set()
            for pid, start in tracked:
                try:
                    current = process_identity(pid)
                    if current and current["start"] == start and current["state"] != "Z":
                        living.add((pid, start))
                except (OSError, ValueError):
                    continue
            return None, living

    def send(number):
        table, living = cleanup_view()
        if process is not None:
            current = process_identity(process.pid)
            original = next((start for pid, start in tracked if pid == process.pid), None)
            if current and current["start"] == original and current["group"] == process.pid:
                try:
                    os.killpg(process.pid, number)
                except ProcessLookupError:
                    pass
        for pid, start in sorted(living, reverse=True):
            try:
                current = process_identity(pid)
                if current and current["start"] == start and current["state"] != "Z":
                    os.kill(pid, number)
            except ProcessLookupError:
                pass

    try:
        for number in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            previous[number] = signal.signal(number, signal_handler)
        for name in observed:
            streams[name] = (output / (name + ".txt")).open("xb")
        process = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   start_new_session=True, preexec_fn=child_limits, bufsize=0)
        initial = process_identity(process.pid)
        if initial is not None:
            tracked[(process.pid, initial["start"])] = initial
        for name, pipe in (("stdout", process.stdout), ("stderr", process.stderr)):
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, name)
        while True:
            table, living = refresh()
            rc, moment = process.poll(), time.monotonic()
            if moment - started >= wall:
                receipt["timed_out"] = True
            if rc is not None and any(pid != process.pid for pid, start in living):
                receipt["unexpected_descendants"] = True
            failed = (receipt["timed_out"] or receipt["overflow"] or
                      receipt["interruption"] is not None or receipt["unexpected_descendants"])
            if failed and term_at is None:
                term_at = moment
                send(signal.SIGTERM)
            if term_at is not None and moment >= term_at + term_seconds and kill_at is None:
                kill_at = moment
                send(signal.SIGKILL)
            for key, mask in selector.select(0.05):
                block = os.read(key.fileobj.fileno(), 65536)
                if not block:
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                name = key.data
                room = max(0, stream_limit-observed[name])
                observed[name] += len(block)
                streams[name].write(block[:room])
                if observed[name] > stream_limit:
                    receipt["overflow"] = True
            if rc is not None and not living and not selector.get_map():
                break
            if kill_at is not None and moment >= kill_at + reap_seconds:
                break
    except BaseException as error:
        receipt["exception"] = type(error).__name__ + ": " + str(error)
    finally:
        try:
            table, living = cleanup_view()
            if living:
                if term_at is None:
                    term_at = time.monotonic()
                    send(signal.SIGTERM)
                while time.monotonic() < term_at + term_seconds:
                    if process is not None:
                        process.poll()
                    table, living = cleanup_view()
                    if not living:
                        break
                    time.sleep(0.02)
                if living:
                    if kill_at is None:
                        kill_at = time.monotonic()
                    send(signal.SIGKILL)
                    until = min(term_at+term_seconds+reap_seconds, kill_at+reap_seconds)
                    while time.monotonic() < until:
                        if process is not None:
                            process.poll()
                        table, living = cleanup_view()
                        if not living:
                            break
                        time.sleep(0.02)
            if process is not None:
                receipt["true_returncode"] = process.poll()
            while True:
                try:
                    pid, status = os.waitpid(-1, os.WNOHANG)
                    if pid == 0:
                        break
                except ChildProcessError:
                    break
            table, living = cleanup_view()
            receipt["cleanup_complete"] = table is not None and not living and receipt["true_returncode"] is not None
        except BaseException as error:
            receipt["exception"] = (receipt["exception"] or "") + "; cleanup: " + type(error).__name__ + ": " + str(error)
        receipt["complete_streams"] = not selector.get_map() and not receipt["overflow"]
        for key in list(selector.get_map().values()):
            key.fileobj.close()
        selector.close()
        for stream in streams.values():
            stream.flush()
            os.fsync(stream.fileno())
            stream.close()
        for number, handler in previous.items():
            signal.signal(number, handler)
        receipt["tracked_processes"] = [{"pid": pid, "start": start, **row}
                                        for (pid, start), row in sorted(tracked.items())]
        receipt["observed_stream_bytes"] = observed
        receipt["streams"] = {name: file_identity(output / (name+".txt"), stream_limit) for name in streams}
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["passed"] = (receipt["true_returncode"] == 0 and receipt["complete_streams"] and
                             receipt["cleanup_complete"] and not receipt["timed_out"] and
                             not receipt["overflow"] and receipt["interruption"] is None and
                             receipt["exception"] is None and not receipt["unexpected_descendants"])
        rc = receipt["true_returncode"]
        receipt["runner_exit_code"] = (0 if receipt["passed"] else
             124 if receipt["timed_out"] else
             128+receipt["interruption"] if receipt["interruption"] else
             (rc if rc is not None and rc > 0 else 128-rc if rc is not None and rc < 0 else 70))
        write_json(output / "receipt.json", receipt, 4*MIB)
    return receipt
