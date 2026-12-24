#!/usr/bin/env python3
"""External Linux resource monitor for the unchanged canonical Lean verifier.

This program observes real compiler/checker processes. It does not replace a
checker, alter verifier code, read/write replay ledgers, or certify mathematics.
All output belongs to its separate runtime receipt.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

LIMIT_SECONDS = 1200
MEMORY_BYTES = 6442450944
POLL_SECONDS = 0.10
CHECKPOINT_SECONDS = 5.0
TERMINATION_GRACE_SECONDS = 2.0
WORKER_ENV = {
    "LEAN_NUM_THREADS": "1",
    "KERNEL_REPLAY_JOBS": "1",
    "KERNEL_REPLAY_BATCH_SIZE": "1",
    "KERNEL_REPLAY_CHUNK_SIZE": "1",
}
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")


def utc():
    return datetime.now(timezone.utc).isoformat()


def boot_seconds():
    return time.clock_gettime(time.CLOCK_BOOTTIME)


def fingerprint(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp." + str(os.getpid()))
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def under(path, directory):
    try:
        path.relative_to(directory)
        return True
    except ValueError:
        return False


def proc_stat(pid):
    raw = Path("/proc", str(pid), "stat").read_text()
    end = raw.rfind(")")
    fields = raw[end + 2:].split()
    return {
        "pid": pid, "state": fields[0], "ppid": int(fields[1]),
        "pgrp": int(fields[2]), "session": int(fields[3]),
        "start_ticks": int(fields[19]), "vsize_bytes": int(fields[20]),
        "rss_bytes": int(fields[21]) * os.sysconf("SC_PAGE_SIZE"),
    }


def snapshot():
    result = {}
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            row = proc_stat(int(entry.name))
            result[row["pid"]] = row
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return result


def identity(row):
    return row["pid"], row["start_ticks"]


def tree_members(rows, root_pid, known):
    selected = set()
    for pid, row in rows.items():
        if (pid == root_pid or row["pgrp"] == root_pid or
                row["session"] == root_pid or identity(row) in known):
            selected.add(pid)
    while True:
        extra = {pid for pid, row in rows.items() if row["ppid"] in selected}
        before = len(selected)
        selected.update(extra)
        if len(selected) == before:
            break
    return {pid: rows[pid] for pid in selected}


class TransientProcess(Exception):
    pass


def details(row):
    base = Path("/proc", str(row["pid"]))
    command = [os.fsdecode(x) for x in (base / "cmdline").read_bytes().split(b"\0") if x]
    exe = os.readlink(base / "exe").removesuffix(" (deleted)")
    cwd = Path(os.readlink(base / "cwd"))
    peaks = {"vm_peak_bytes": row["vsize_bytes"], "rss_peak_bytes": row["rss_bytes"], "threads": 0}
    try:
        for line in (base / "status").read_text().splitlines():
            if line.startswith("VmPeak:"):
                peaks["vm_peak_bytes"] = int(line.split()[1]) * 1024
            elif line.startswith("VmHWM:"):
                peaks["rss_peak_bytes"] = int(line.split()[1]) * 1024
            elif line.startswith("Threads:"):
                peaks["threads"] = int(line.split()[1])
    except (FileNotFoundError, ProcessLookupError):
        pass
    again = [os.fsdecode(x) for x in (base / "cmdline").read_bytes().split(b"\0") if x]
    again_exe = os.readlink(base / "exe").removesuffix(" (deleted)")
    if again != command or again_exe != exe or identity(proc_stat(row["pid"])) != identity(row):
        raise TransientProcess()
    return command, Path(exe), cwd, peaks


def resolve_argument(value, cwd):
    path = Path(value)
    return (path if path.is_absolute() else cwd / path).resolve()


def output_module(command, cwd):
    output = None
    for i, arg in enumerate(command[1:], 1):
        if arg == "-o" and i + 1 < len(command):
            output = command[i + 1]
        elif arg.startswith("-o") and len(arg) > 2 and not arg.startswith("--"):
            output = arg[2:].removeprefix("=")
        elif arg.startswith("--o="):
            output = arg.split("=", 1)[1]
    if not output:
        return None
    path = resolve_argument(output, cwd)
    parts = path.parts
    candidates = [i for i in range(len(parts) - 1) if parts[i:i+2] == ("lib", "lean")]
    if not candidates or path.suffix != ".olean":
        return None
    tail = list(parts[candidates[-1] + 2:])
    tail[-1] = Path(tail[-1]).stem
    name = ".".join(tail)
    return name if MODULE_RE.fullmatch(name) else None


def explicit_threads(command):
    values = []
    for i, arg in enumerate(command[1:], 1):
        if arg in ("-j", "--threads"):
            if i + 1 == len(command):
                raise ValueError("Lean thread option lacks a value")
            values.append(command[i + 1])
        elif arg.startswith("-j") and len(arg) > 2 and not arg.startswith("--"):
            values.append(arg[2:].removeprefix("="))
        elif arg.startswith("--threads="):
            values.append(arg.split("=", 1)[1])
    if any(value != "1" for value in values):
        raise ValueError("Actual Lean invocation overrides the one-thread setting")


def classify(command, exe, cwd, repo):
    if not command:
        return None
    if exe.name == "lean4checker":
        targets = command[1:]
        if len(targets) != 1 or not MODULE_RE.fullmatch(targets[0]):
            raise ValueError("Official checker invocation must select exactly one module")
        return {"kind": "replay", "module": targets[0], "source_file": None,
                "target_key": targets[0], "mode": "compiled"}
    if exe.name != "lean":
        return None
    explicit_threads(command)
    if "--run" in command:
        pos = command.index("--run")
        if pos + 1 >= len(command):
            raise ValueError("lean --run lacks a script")
        script = resolve_argument(command[pos + 1], cwd)
        official = (repo / "lean/.lake/lean4checker/Main.lean").resolve()
        if script == official:
            targets = command[pos + 2:]
            if len(targets) != 1 or not MODULE_RE.fullmatch(targets[0]):
                raise ValueError("Interpreted official checker must select exactly one module")
            return {"kind": "replay", "module": targets[0], "source_file": str(script),
                    "target_key": targets[0], "mode": "interpreted"}
        return {"kind": "auxiliary_run", "module": None, "source_file": str(script),
                "target_key": "file:" + str(script), "mode": "lean-run"}
    sources = [resolve_argument(a, cwd) for a in command[1:] if a.endswith(".lean")]
    if not sources:
        if any(a in ("--version", "-v", "--help", "-h") for a in command[1:]):
            return None
        raise ValueError("Unclassified actual Lean invocation without a source file")
    if len(sources) != 1:
        raise ValueError("Actual Lean invocation names multiple source files")
    source = sources[0]
    lean_root = (repo / "lean").resolve()
    module = None
    if under(source, lean_root):
        relative = source.relative_to(lean_root)
        if relative.parts and relative.parts[0] != ".lake":
            candidate = ".".join(relative.with_suffix("").parts)
            if MODULE_RE.fullmatch(candidate):
                module = candidate
    out_module = output_module(command, cwd)
    if module is not None and out_module is not None and module != out_module:
        raise ValueError("Compiler source path and output module disagree")
    module = module or out_module
    if module is not None:
        return {"kind": "compile", "module": module, "source_file": str(source),
                "target_key": module, "mode": "compiler"}
    kind = "axiom_audit" if source.name.startswith("Audit") else "auxiliary_compile"
    return {"kind": kind, "module": None, "source_file": str(source),
            "target_key": "file:" + str(source), "mode": "compiler"}


class Observation:
    def __init__(self, repo, record, command, source_commit, launch_boot):
        self.repo = repo
        self.path = record
        self.command = command
        self.launch_boot = launch_boot
        self.hz = os.sysconf("SC_CLK_TCK")
        self.known = set()
        self.previous = {}
        self.active = {}
        self.rows = []
        self.last_checkpoint = 0.0
        self.last_progress = 0.0
        self.previous_overlap = set()
        self.record = {
            "schema": "p196-external-lean-resource-monitor-v1",
            "status": "running",
            "source_commit": source_commit,
            "command": command,
            "repository_root": str(repo),
            "started_at_utc": utc(),
            "canonical_returncode": None,
            "violations": [],
            "invocation_limit_seconds": LIMIT_SECONDS,
            "module_limit_seconds": LIMIT_SECONDS,
            "memory_limit_bytes": MEMORY_BYTES,
            "memory_limit_kind": "inherited RLIMIT_AS soft=hard, per process",
            "worker_environment": dict(WORKER_ENV),
            "poll_interval_seconds": POLL_SECONDS,
            "clock_ticks_per_second": self.hz,
            "module_totals_seconds": {},
            "auxiliary_totals_seconds": {},
            "max_tree_sampled_rss_bytes": 0,
            "max_tree_sampled_virtual_bytes": 0,
            "invocations": self.rows,
            "monitor_sha256": fingerprint(__file__),
            "canonical_verifier_sha256": fingerprint(repo / "tools/verify.py"),
            "canonical_receipt_checked_by_monitor": False,
            "mathematical_verification_claimed": False,
            "replay_ledger_modified_by_monitor": False,
            "timing_model": (
                "Linux CLOCK_BOOTTIME; process birth ticks for first observed invocations, "
                "previous sample as conservative start when an exec transition is seen; "
                "first absent/zombie/changed sample closes an invocation. "
                "Module totals sum compile and replay invocations, not axiom-audit import time."
            ),
            "sampling_scope": (
                "Real canonical descendants and its process session are observed through /proc. "
                "Short-lived processes can finish between samples. The inherited virtual-memory "
                "hard cap applies to every child even if no memory sample is captured. "
                "OS thread counts are recorded; the one-worker contract fixes Lean scheduler "
                "and replay settings, not the number of runtime housekeeping threads."
            ),
            "transient_proc_reads": 0,
            "termination": None,
        }

    def latch(self, kind, **fields):
        if not self.record["violations"]:
            self.record["violations"].append({
                "kind": kind, "observed_at_utc": utc(),
                "monitor_elapsed_seconds": max(0.0, boot_seconds() - self.launch_boot),
                **fields,
            })

    def refresh_totals(self, now):
        modules, auxiliary = {}, {}
        for item in self.rows:
            end = item["end_boot_seconds"]
            elapsed = max(0.0, (now if end is None else end) - item["start_boot_seconds"])
            item["elapsed_seconds"] = elapsed
            totals = modules if item["kind"] in ("compile", "replay") else auxiliary
            key = item["target_key"]
            totals[key] = totals.get(key, 0.0) + elapsed
        self.record["module_totals_seconds"] = modules
        self.record["auxiliary_totals_seconds"] = auxiliary

    def close(self, key, now, reason):
        item = self.active.pop(key)
        item["end_boot_seconds"] = now
        item["end_observed_at_utc"] = utc()
        item["end_reason"] = reason

    def observe(self, members, now):
        self.known.update(identity(r) for r in members.values())
        self.record["max_tree_sampled_rss_bytes"] = max(
            self.record["max_tree_sampled_rss_bytes"],
            sum(max(0, r["rss_bytes"]) for r in members.values()))
        self.record["max_tree_sampled_virtual_bytes"] = max(
            self.record["max_tree_sampled_virtual_bytes"],
            sum(r["vsize_bytes"] for r in members.values()))
        recognized = set()
        certain_workers = []
        for pid, row in members.items():
            key = identity(row)
            if row["state"] == "Z":
                continue
            try:
                command, exe, cwd, peaks = details(row)
            except (FileNotFoundError, ProcessLookupError):
                continue
            except TransientProcess:
                self.record["transient_proc_reads"] += 1
                if key in self.active:
                    recognized.add(key)
                continue
            except PermissionError as error:
                self.latch("unreadable_canonical_process", pid=pid, error=str(error))
                continue
            signature = (str(exe), str(cwd), tuple(command))
            old = self.previous.get(key)
            try:
                task = classify(command, exe, cwd, self.repo)
            except ValueError as error:
                self.latch("unclassified_or_nonserial_lean_invocation",
                           pid=pid, command=command, executable=str(exe), error=str(error))
                self.previous[key] = (signature, now)
                continue
            if task is None:
                self.previous[key] = (signature, now)
                continue
            recognized.add(key)
            certain_workers.append((key, task))
            current = self.active.get(key)
            if current is not None and current["_signature"] != signature:
                self.close(key, now, "exec-transition")
                current = None
            if current is None:
                if old is not None and old[0] != signature:
                    start = old[1]
                    basis = "previous-sample-before-exec"
                else:
                    start = min(now, row["start_ticks"] / self.hz)
                    basis = "process-birth-ticks"
                current = {
                    "index": len(self.rows), "pid": pid,
                    "process_start_ticks": row["start_ticks"],
                    **task, "command": command, "executable": str(exe),
                    "working_directory": str(cwd),
                    "first_observed_at_utc": utc(), "start_boot_seconds": start,
                    "start_basis": basis, "end_boot_seconds": None,
                    "end_observed_at_utc": None, "end_reason": None,
                    "elapsed_seconds": 0.0, "samples": 0,
                    "max_sampled_rss_bytes": 0, "max_sampled_virtual_bytes": 0,
                    "max_observed_kernel_rss_peak_bytes": 0,
                    "max_observed_kernel_vm_peak_bytes": 0,
                    "max_observed_os_threads": 0,
                    "_signature": signature,
                }
                self.rows.append(current)
                self.active[key] = current
            current["samples"] += 1
            current["last_observed_at_utc"] = utc()
            current["max_sampled_rss_bytes"] = max(current["max_sampled_rss_bytes"], row["rss_bytes"])
            current["max_sampled_virtual_bytes"] = max(current["max_sampled_virtual_bytes"], row["vsize_bytes"])
            current["max_observed_kernel_rss_peak_bytes"] = max(current["max_observed_kernel_rss_peak_bytes"], peaks["rss_peak_bytes"])
            current["max_observed_kernel_vm_peak_bytes"] = max(current["max_observed_kernel_vm_peak_bytes"], peaks["vm_peak_bytes"])
            current["max_observed_os_threads"] = max(current["max_observed_os_threads"], peaks["threads"])
            if row["vsize_bytes"] > MEMORY_BYTES or peaks["vm_peak_bytes"] > MEMORY_BYTES:
                self.latch("virtual_memory_limit", pid=pid, target=task["target_key"],
                           observed_bytes=max(row["vsize_bytes"], peaks["vm_peak_bytes"]))
            self.previous[key] = (signature, now)
        for key in list(self.active):
            if key not in recognized:
                self.close(key, now, "first-absent-zombie-or-non-lean-sample")
        self.refresh_totals(now)
        overlap = {key for key, _ in certain_workers}
        if len(overlap & self.previous_overlap) > 1:
            self.latch("concurrent_lean_workers", workers=[
                {"pid": key[0], "target": task["target_key"], "kind": task["kind"]}
                for key, task in certain_workers])
        self.previous_overlap = overlap if len(overlap) > 1 else set()
        for item in self.rows:
            if item["elapsed_seconds"] >= LIMIT_SECONDS:
                self.latch("invocation_wall_limit", pid=item["pid"],
                           target=item["target_key"], kind_detail=item["kind"],
                           elapsed_seconds=item["elapsed_seconds"])
        for target, elapsed in self.record["module_totals_seconds"].items():
            if elapsed >= LIMIT_SECONDS:
                self.latch("cumulative_module_wall_limit", target=target,
                           elapsed_seconds=elapsed)
        for target, elapsed in self.record["auxiliary_totals_seconds"].items():
            if elapsed >= LIMIT_SECONDS:
                self.latch("cumulative_auxiliary_file_wall_limit", target=target,
                           elapsed_seconds=elapsed)

    def checkpoint(self, now, force=False):
        if force or now - self.last_checkpoint >= CHECKPOINT_SECONDS:
            self.refresh_totals(now)
            exported = dict(self.record)
            exported["invocations"] = [
                {k: v for k, v in row.items() if k != "_signature"} for row in self.rows
            ]
            exported["last_checkpoint_at_utc"] = utc()
            atomic_json(self.path, exported)
            self.last_checkpoint = now
        if now - self.last_progress >= 60.0:
            print("[resource-monitor] observed " + str(len(self.rows)) +
                  " Lean/checker invocation(s); active=" + str(len(self.active)),
                  flush=True)
            self.last_progress = now

    def finish(self, now, canonical_returncode):
        for key in list(self.active):
            self.close(key, now, "monitor-finalization")
        self.refresh_totals(now)
        for item in self.rows:
            if item["elapsed_seconds"] >= LIMIT_SECONDS:
                self.latch("invocation_wall_limit", pid=item["pid"],
                           target=item["target_key"], elapsed_seconds=item["elapsed_seconds"])
        for category in ("module_totals_seconds", "auxiliary_totals_seconds"):
            for target, elapsed in self.record[category].items():
                if elapsed >= LIMIT_SECONDS:
                    self.latch("cumulative_wall_limit_at_finalization",
                               target=target, category=category, elapsed_seconds=elapsed)
        self.record["canonical_returncode"] = canonical_returncode
        self.record["finished_at_utc"] = utc()
        self.record["monitor_elapsed_seconds"] = max(0.0, now - self.launch_boot)
        self.record["status"] = (
            "passed" if canonical_returncode == 0 and not self.record["violations"] else "failed"
        )
        self.checkpoint(now, force=True)


def set_child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def signal_identity(key, sig):
    pid, ticks = key
    try:
        current = proc_stat(pid)
        if current["start_ticks"] == ticks and current["state"] != "Z":
            os.kill(pid, sig)
            return True
    except (FileNotFoundError, ProcessLookupError):
        pass
    return False


def terminate_tree(process, observation):
    events = []
    deadline = time.monotonic() + TERMINATION_GRACE_SECONDS
    for sig in (signal.SIGTERM, signal.SIGKILL):
        rows = snapshot()
        members = tree_members(rows, process.pid, observation.known)
        observation.known.update(identity(x) for x in members.values())
        live = [x for x in members.values() if x["state"] != "Z"]
        if any(x["pgrp"] == process.pid and identity(x) in observation.known for x in live):
            try:
                os.killpg(process.pid, sig)
                events.append({"signal": sig.name, "process_group": process.pid})
            except ProcessLookupError:
                pass
        for row in live:
            if signal_identity(identity(row), sig):
                events.append({"signal": sig.name, "pid": row["pid"], "start_ticks": row["start_ticks"]})
        if sig == signal.SIGTERM:
            while time.monotonic() < deadline:
                rows = snapshot()
                members = tree_members(rows, process.pid, observation.known)
                observation.known.update(identity(x) for x in members.values())
                if not any(x["state"] != "Z" for x in members.values()):
                    break
                time.sleep(POLL_SECONDS)
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        events.append({"error": "canonical process did not reap after SIGKILL"})
    rows = snapshot()
    remaining = tree_members(rows, process.pid, observation.known)
    survivors = [{"pid": x["pid"], "start_ticks": x["start_ticks"], "state": x["state"]}
                 for x in remaining.values() if x["state"] != "Z"]
    observation.record["termination"] = {"events": events, "live_survivors": survivors}
    if survivors:
        observation.record["violations"].append({
            "kind": "live_processes_after_termination", "observed_at_utc": utc(),
            "processes": survivors,
        })


def parse_arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--record", type=Path, required=True)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    repo = args.repo_root.resolve()
    record = args.record.resolve()
    if sys.platform != "linux" or not Path("/proc/self/stat").is_file():
        parser.error("Linux /proc is required; unmonitored execution is forbidden")
    if not hasattr(time, "CLOCK_BOOTTIME"):
        parser.error("Linux CLOCK_BOOTTIME is required")
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    driver = temp / "failed-targets.py"
    if (len(command) != 3 or command[0] != "python3" or
            resolve_argument(command[1], repo) != driver or command[2] != "run"):
        parser.error("Expected exactly the pinned failed-target diagnostic driver")
    if fingerprint(driver) != "b6c5b307499b08c10a8e55651fbc4d4d64587da6586908aa1fda0de1c2c0c401":
        parser.error("Diagnostic driver bytes differ")
    if record != temp / "w20-failed-target-diagnostics/resource-monitor.json":
        parser.error("Diagnostic resource receipt path differs")
    if under(record, (repo / "lean/.lake").resolve()) or record == driver:
        parser.error("Diagnostic receipt must be outside the original cache and driver")
    return repo, record, command


def main():
    repo, record, command = parse_arguments()
    commit = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise SystemExit("Cannot bind the exact source commit")
    if commit != "599f680b1581981b137ce3e37aa8d67f7b0ddd7a":
        raise SystemExit("Diagnostic source checkout differs")
    if not re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")):
        raise SystemExit("Diagnostic workflow identity is missing")
    launch_boot = boot_seconds()
    observation = Observation(repo, record, command, commit, launch_boot)
    observation.record.update(scope="FAILED_TARGET_DIAGNOSTICS_ONLY",
                              workflow_source_commit=os.environ["GITHUB_SHA"],
                              original_monitor_sha256="69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04")
    requested_signal = {"value": None}

    def requested_stop(sig, _frame):
        requested_signal["value"] = sig

    old_handlers = {sig: signal.getsignal(sig) for sig in (signal.SIGTERM, signal.SIGINT)}
    for sig in old_handlers:
        signal.signal(sig, requested_stop)
    process = None
    terminated = False
    returncode = None
    try:
        observation.checkpoint(boot_seconds(), force=True)
        env = dict(os.environ)
        env.update(WORKER_ENV)
        process = subprocess.Popen(
            command, cwd=repo, env=env, start_new_session=True,
            preexec_fn=set_child_limits)
        observation.record["canonical_pid"] = process.pid
        try:
            observation.known.add(identity(proc_stat(process.pid)))
        except (FileNotFoundError, ProcessLookupError):
            pass
        while True:
            now = boot_seconds()
            all_rows = snapshot()
            members = tree_members(all_rows, process.pid, observation.known)
            observation.observe(members, now)
            if requested_signal["value"] is not None:
                observation.latch("external_termination_requested",
                                  signal=signal.Signals(requested_signal["value"]).name)
            returncode = process.poll()
            if returncode is not None:
                # The preceding snapshot may predate normal child completion.
                # Re-read before deciding that any descendant outlived the verifier.
                members = tree_members(snapshot(), process.pid, observation.known)
                observation.observe(members, boot_seconds())
                live = [x for x in members.values()
                        if x["state"] != "Z" and x["pid"] != process.pid]
                if live:
                    observation.latch("canonical_exited_with_live_descendants",
                                      canonical_returncode=returncode,
                                      pids=[x["pid"] for x in live])
            if observation.record["violations"]:
                observation.record["status"] = "failed"
                observation.checkpoint(boot_seconds(), force=True)
                terminate_tree(process, observation)
                terminated = True
                returncode = process.returncode
                break
            observation.checkpoint(now)
            if returncode is not None:
                break
            if process.pid not in members:
                observation.latch("canonical_process_unobservable", pid=process.pid)
                continue
            time.sleep(POLL_SECONDS)
    except BaseException as error:
        observation.latch("monitor_failure", error_type=type(error).__name__, error=str(error))
        observation.record["status"] = "failed"
        try:
            observation.checkpoint(boot_seconds(), force=True)
        except Exception:
            pass
        if process is not None and not terminated:
            try:
                terminate_tree(process, observation)
                terminated = True
            except Exception as cleanup_error:
                observation.record["violations"].append({
                    "kind": "termination_failure", "error": str(cleanup_error),
                    "observed_at_utc": utc(),
                })
            returncode = process.poll()
    finally:
        if process is not None and process.poll() is None and not terminated:
            observation.latch("canonical_process_still_running_at_monitor_exit")
            terminate_tree(process, observation)
            returncode = process.returncode
        observation.finish(boot_seconds(), returncode)
        for sig, handler in old_handlers.items():
            signal.signal(sig, handler)
    if observation.record["violations"]:
        return 124
    if returncode is None:
        return 125
    return returncode if returncode >= 0 else 128 - returncode


if __name__ == "__main__":
    sys.exit(main())
