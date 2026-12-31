#!/usr/bin/env python3
"""Bounded process supervision for the exact terminal three-target CI candidate."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import subprocess
import time

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes": 8 * 1024**3, "cpu_seconds": 1200,
          "wall_seconds": 1200, "stack_bytes": 64 * 1024**2,
          "output_file_bytes": 64 * 1024**2,
          "tooling_file_bytes": 512 * 1024**2, "cpu_count": 1}
FINAL_RESERVE_NS = 2 * 10**9

class VerificationError(RuntimeError):
    pass

def require(ok, message):
    if not ok:
        raise VerificationError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": sha_bytes(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def fingerprint(path):
    path = Path(path)
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode), "Protected input is not a regular file")
    digest = hashlib.sha256()
    with path.open("rb") as inp:
        for block in iter(lambda: inp.read(1024 * 1024), b""):
            digest.update(block)
    return {"bytes": info.st_size, "sha256": digest.hexdigest(),
            "permissions": stat.S_IMODE(info.st_mode)}

def bind_file(path, pin):
    raw = Path(path).read_bytes()
    require(not Path(path).is_symlink(), "Symlink in exact text input")
    got = identity(raw)
    require(all(got[k] == pin[k] for k in ("bytes", "sha256", "git_blob")),
            "Exact file identity mismatch: " + str(path))
    return raw

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "Repeated JSON key")
            out[key] = value
        return out
    return json.loads(raw.decode("utf-8") if isinstance(raw, bytes) else raw,
                      object_pairs_hook=pairs)

def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    temp = path.with_name(path.name + ".partial")
    with temp.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)

def safe_member(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "Invalid relative path")
    value = PurePosixPath(name)
    require(not value.is_absolute() and all(x not in ("", ".", "..") for x in value.parts)
            and value.as_posix() == name, "Unsafe or noncanonical relative path")
    return value

def exact_write(path, raw, mode=0o444):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def seconds(ns):
    return ns / 10**9

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
        for match in check.finditer(text):
            events.append({"kind": "check", "name": canonical(match.group(1)),
                           "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}

class Supervisor:
    def __init__(self, evidence, report, deadline, authority_check):
        self.evidence = Path(evidence)
        self.report = report
        self.deadline = deadline
        self.stage_deadline = deadline
        self.authority_check = authority_check
        self.cpu = min(os.sched_getaffinity(0))
        self.active_pid = None

    def save(self):
        atomic_json(self.evidence / "RESULT.json", self.report)

    def remaining(self):
        return max(0, min(self.deadline, self.stage_deadline) - time.monotonic_ns())

    def check_stage_authority(self):
        self.authority_check()
        require(self.remaining() > FINAL_RESERVE_NS, "Bounded phase budget exhausted")

    def stop_group(self, pid, sig):
        try:
            os.killpg(pid, sig)
            return True
        except ProcessLookupError:
            return False

    def stage(self, label, role, kind, command, cwd, env, queries=None, protected=None):
        self.check_stage_authority()
        available = self.remaining() - FINAL_RESERVE_NS
        require(available >= 2 * 10**9, "Insufficient cumulative budget for another subprocess")
        wall_ns = min(LIMITS["wall_seconds"] * 10**9, available)
        before = {str(p): fingerprint(p) for p in (protected or [])}
        row = {
            "label": label, "role": role, "kind": kind, "command": command,
            "cwd": str(cwd), "environment": {k: env.get(k) for k in
                ("PATH", "LEAN_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "LEAN_NUM_THREADS",
                 "NO_COLOR", "TERM", "MAKEFLAGS", "CMAKE_BUILD_PARALLEL_LEVEL")},
            "effective_limits": {**LIMITS, "wall_seconds": seconds(wall_ns)},
            "selected_cpu": self.cpu, "started": False, "status": "INCOMPLETE",
            "protected_before": before, "returncode": None, "timed_out": False,
            "measured_wall_overrun": False, "output_limit_exceeded": False,
            "query_status": "NOT_EVALUATED",
            "effective_file_limit_bytes": (LIMITS["tooling_file_bytes"] if role == "tooling"
                                           else LIMITS["output_file_bytes"])}
        self.report["stages"].append(row)
        log = self.evidence / "logs" / (label + ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        begin, unix = time.monotonic_ns(), time.time_ns()
        row["launch_unix_ns"], row["launch_monotonic_ns"] = unix, begin
        self.save()
        def limits():
            os.setsid()
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS["memory_bytes"], LIMITS["memory_bytes"]))
            resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
            resource.setrlimit(resource.RLIMIT_STACK, (LIMITS["stack_bytes"], LIMITS["stack_bytes"]))
            resource.setrlimit(resource.RLIMIT_FSIZE,
                               (row["effective_file_limit_bytes"], row["effective_file_limit_bytes"]))
        proc, usage, status = None, None, None
        cleanup = []
        try:
            with log.open("xb") as output:
                proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                        stderr=subprocess.STDOUT, preexec_fn=limits)
                self.active_pid = proc.pid
                row["started"], row["pid"] = True, proc.pid
                self.save()
                deadline = begin + wall_ns
                while True:
                    pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        status, usage = observed, measured
                        break
                    output_overrun = log.stat().st_size > LIMITS["output_file_bytes"]
                    if time.monotonic_ns() >= deadline or output_overrun:
                        row["timed_out"] = time.monotonic_ns() >= deadline
                        row["output_limit_exceeded"] = output_overrun
                        cleanup.append({"signal": "SIGTERM", "unix_ns": time.time_ns(),
                                        "sent": self.stop_group(proc.pid, signal.SIGTERM)})
                        grace = time.monotonic_ns() + 2 * 10**9
                        while time.monotonic_ns() < grace:
                            pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                            if pid:
                                status, usage = observed, measured
                                break
                            time.sleep(0.02)
                        if status is None:
                            cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                            "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                            _, status, usage = os.wait4(proc.pid, 0)
                        break
                    time.sleep(0.02)
                proc.returncode = os.waitstatus_to_exitcode(status)
                row["returncode"] = proc.returncode
                row["process_end_monotonic_ns"] = time.monotonic_ns()
                row["process_end_unix_ns"] = time.time_ns()
                row["wait_elapsed_ns"] = row["process_end_monotonic_ns"] - begin
                row["wait_elapsed_seconds"] = seconds(row["wait_elapsed_ns"])
                row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns
                row["child_user_seconds"] = usage.ru_utime
                row["child_system_seconds"] = usage.ru_stime
                row["child_maxrss_kib"] = usage.ru_maxrss
                row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > LIMITS["cpu_seconds"]
                output.flush()
                os.fsync(output.fileno())
        except BaseException as error:
            row["status"] = "FAILED_SUBPROCESS_EXCEPTION"
            row["exception_type"], row["exception"] = type(error).__name__, str(error)
            if proc is not None and proc.returncode is None:
                cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    row["returncode"] = proc.returncode
                except ChildProcessError:
                    row["wait_recovery"] = "No waitable child; result not inferred"
            raise
        finally:
            if proc is not None:
                cleanup.append({"signal": "SIGKILL_REMAINING_GROUP", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
            self.active_pid = None
            row["cleanup"] = cleanup
            row["terminal_observed_unix_ns"] = time.time_ns()
            row["stage_elapsed_ns"] = time.monotonic_ns() - begin
            row["stage_elapsed_seconds"] = seconds(row["stage_elapsed_ns"])
            if log.exists():
                row["log"] = {"path": str(log.relative_to(self.evidence)), **fingerprint(log)}
            row["protected_after"] = {str(p): fingerprint(p) for p in (protected or [])}
            row["protected_unchanged"] = row["protected_after"] == before
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
        row["output_limit_exceeded"] = (row["output_limit_exceeded"] or
                                        log.stat().st_size > LIMITS["output_file_bytes"])
        rejection = []
        if row["returncode"] != 0:
            rejection.append("actual_nonzero_returncode")
        for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded"):
            if row[key]:
                rejection.append(key)
        if not row["protected_unchanged"]:
            rejection.append("protected_input_changed")
        if rejection:
            row["status"], row["rejection_reasons"] = "FAILED_ACTUAL_STAGE", rejection
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
            raise VerificationError("Subprocess rejected; actual process result retained: " + label)
        if queries is not None:
            try:
                result = parse_queries(log.read_bytes(), queries)
            except BaseException as error:
                row["status"], row["query_status"] = "FAILED_QUERY_VALIDATION", "FAILED"
                row["query_error"] = str(error)
                atomic_json(self.evidence / "resources" / (label + ".json"), row)
                self.save()
                raise
            atomic_json(self.evidence / "queries" / (label + ".json"), result)
            row["query_status"] = result["status"]
            row["query_outputs"] = len(result["events"])
        row["status"] = "PASS"
        atomic_json(self.evidence / "resources" / (label + ".json"), row)
        self.save()
        return row

