"""Enforce the existing per-Lean-file wall-time budget around unchanged verification.
This supervisor changes no Lean source, verifier, checker, axiom policy, or result.
"""
from pathlib import Path
import argparse
import json
import os
import signal
import subprocess
import sys
import time

def process_info(pid, ticks, uptime):
    raw = Path(f"/proc/{pid}/stat").read_text()
    fields = raw[raw.rfind(")") + 2:].split()
    executable = Path(os.readlink(f"/proc/{pid}/exe")).name
    return {
        "pid": int(pid), "parent_pid": int(fields[1]),
        "process_group": int(fields[2]), "start_ticks": int(fields[19]),
        "elapsed_seconds": max(0.0, uptime - int(fields[19]) / ticks),
        "cpu_seconds": (int(fields[11]) + int(fields[12])) / ticks,
        "executable": executable,
    }

def save(path, receipt):
    path.parent.mkdir(parents=True, exist_ok=True)
    pending = path.with_name(path.name + ".next")
    pending.write_text(json.dumps(receipt, indent=2) + "\n")
    os.replace(pending, path)

def main():
    if not __debug__:
        raise SystemExit("Optimized Python is unsupported")
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=1200)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--extra-monitored-name", action="append", default=[])
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command or args.seconds <= 0 or args.seconds > 1200:
        raise SystemExit("A command and a positive limit no greater than1200s are required")
    names = {"lean", "lean4checker", "Lean4Checker"} | set(args.extra_monitored_name)
    started = time.monotonic()
    child = subprocess.Popen(command, start_new_session=True)
    receipt = {
        "schema": "p196-unchanged-gate-per-file-supervisor-v1",
        "status": "RUNNING", "command": command,
        "per_file_wall_seconds": args.seconds,
        "monitored_executable_names": sorted(names),
        "process_group": child.pid, "observed_processes": {},
        "proof_acceptance_decided_by_supervisor": False,
    }
    interrupted = []
    def handle_signal(signum, frame):
        interrupted.append(signum)
    signal.signal(signal.SIGTERM, handle_signal)
    signal.signal(signal.SIGINT, handle_signal)
    ticks = os.sysconf("SC_CLK_TCK")
    last_save = 0.0
    exit_code = None
    try:
        while True:
            uptime = float(Path("/proc/uptime").read_text().split()[0])
            exceeded = []
            for item in Path("/proc").iterdir():
                if not item.name.isdigit():
                    continue
                try:
                    p = process_info(item.name, ticks, uptime)
                except (FileNotFoundError, ProcessLookupError, PermissionError):
                    continue
                if p["process_group"] != child.pid or p["executable"] not in names:
                    continue
                key = str(p["pid"]) + ":" + str(p["start_ticks"])
                previous = receipt["observed_processes"].get(key)
                if previous is None:
                    try:
                        p["arguments"] = Path(f"/proc/{p['pid']}/cmdline").read_bytes().decode().split("\0")[:-1]
                    except (FileNotFoundError, ProcessLookupError, PermissionError):
                        p["arguments"] = []
                else:
                    p["arguments"] = previous["arguments"]
                receipt["observed_processes"][key] = p
                if p["elapsed_seconds"] >= args.seconds:
                    exceeded.append(p)
            if exceeded or interrupted:
                receipt["status"] = "PER_FILE_TIMEOUT_INCOMPLETE" if exceeded else "INTERRUPTED_INCOMPLETE"
                receipt["exceeded_processes"] = exceeded
                receipt["received_signals"] = interrupted
                exit_code = 124 if exceeded else 128 + interrupted[0]
                try:
                    os.killpg(child.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(child.pid, signal.SIGKILL)
                    child.wait()
                receipt["verifier_returncode"] = child.returncode
                break
            result = child.poll()
            if result is not None:
                receipt["status"] = "COMMAND_COMPLETED" if result == 0 else "COMMAND_FAILED"
                receipt["verifier_returncode"] = result
                exit_code = result if result >= 0 else 128 - result
                break
            if time.monotonic() - last_save >= 5:
                receipt["elapsed_seconds"] = time.monotonic() - started
                save(args.receipt, receipt)
                last_save = time.monotonic()
            time.sleep(0.2)
    except BaseException:
        receipt["status"] = "SUPERVISOR_ERROR_INCOMPLETE"
        try:
            os.killpg(child.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            child.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid, signal.SIGKILL)
            child.wait()
        raise
    finally:
        receipt["elapsed_seconds"] = time.monotonic() - started
        save(args.receipt, receipt)
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
