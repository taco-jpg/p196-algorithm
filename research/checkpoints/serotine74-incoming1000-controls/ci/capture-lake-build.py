#!/usr/bin/env python3
"""Capture the real Lake build streams without adding or suppressing native work."""
import json, os, signal, subprocess, sys, time
from pathlib import Path
real = os.environ["P196_R17_REAL_LAKE"]
command = [real, *sys.argv[1:]]
if len(sys.argv) < 2 or sys.argv[1] != "build":
    os.execv(real, command)
out = Path(os.environ["RUNNER_TEMP"])
log_path = out / "r17-full-lake-build.log"
started = time.time()
with log_path.open("ab", buffering=0) as logfile:
    offset = logfile.tell()
    process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert process.stdout is not None
    while True:
        block = process.stdout.read1(65536)
        if not block:
            break
        logfile.write(block)
        sys.stdout.buffer.write(block)
        sys.stdout.buffer.flush()
    returncode = process.wait()
    end = logfile.tell()
record = {"command": command, "cwd": os.getcwd(), "started_epoch": started, "finished_epoch": time.time(), "returncode": returncode, "log_byte_start": offset, "log_byte_end": end, "extra_native_invocations": 0}
with (out / "r17-lake-build-invocations.jsonl").open("a") as receipt:
    receipt.write(json.dumps(record, sort_keys=True) + "\n")
if returncode < 0:
    try:
        signal.signal(-returncode, signal.SIG_DFL)
    except (OSError, ValueError):
        pass
    os.kill(os.getpid(), -returncode)
sys.exit(returncode)
