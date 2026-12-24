#!/usr/bin/env python3
"""Forward exact Lake calls with complete stream logs; deny scope expansion."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import time


def main():
    root = Path(os.environ["P196_LAKE_LOG_DIR"])
    root.mkdir(parents=True, exist_ok=True)
    stem = root / (str(time.time_ns()) + "-" + str(os.getpid()))
    real, args = Path(os.environ["P196_REAL_LAKE"]), sys.argv[1:]
    row = {"argv": [str(real), *args], "started_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "cwd": os.getcwd(), "pid": os.getpid(), "forwarded": False, "status": "BINDING"}
    def persist():
        pending = stem.with_suffix(".json.pending")
        pending.write_text(json.dumps(row, indent=2, sort_keys=True) + "\n")
        os.replace(pending, stem.with_suffix(".json"))
    persist()
    actual = hashlib.sha256(real.read_bytes()).hexdigest()
    allowed = ["build", *json.loads(os.environ["P196_ALLOWED_BUILD_JSON"])]
    reason = None
    if actual != os.environ["P196_REAL_LAKE_SHA256"] or real.resolve() == Path(__file__).resolve():
        reason = "Actual Lake binary mismatch"
    elif args and args[0] == "build" and args != allowed:
        reason = "Unexpected build scope; fail before native execution"
    elif len(args) >= 2 and args[0] == "env" and args[1] == os.environ["P196_FORBIDDEN_REPLAY"]:
        reason = "Unexpected replay; zero-fresh-replay contract requires failure"
    if reason:
        row.update(status="DENIED", returncode=78, reason=reason)
        persist()
        print(reason, file=sys.stderr)
        return 78
    process = subprocess.Popen([str(real), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    row.update(status="RUNNING", forwarded=True, child_pid=process.pid, real_lake_sha256=actual)
    persist()
    errors = []
    def forward(source, destination, suffix):
        try:
            with stem.with_suffix(suffix).open("wb", buffering=0) as log:
                while chunk := source.read(65536):
                    log.write(chunk)
                    destination.write(chunk)
                    destination.flush()
        except BaseException as error:
            errors.append({"stream": suffix, "type": type(error).__name__, "message": str(error)})
            process.terminate()
    threads = [
        threading.Thread(target=forward, args=(process.stdout, sys.stdout.buffer, ".stdout.log")),
        threading.Thread(target=forward, args=(process.stderr, sys.stderr.buffer, ".stderr.log"))]
    for t in threads:
        t.start()
    rc = process.wait()
    for t in threads:
        t.join()
    row.update(status="STREAM_FAILURE" if errors else ("PASSED" if rc == 0 else "FAILED"),
               returncode=rc, stream_errors=errors, finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
    for name in ("stdout", "stderr"):
        p = stem.with_suffix("." + name + ".log")
        raw = p.read_bytes()
        row[name] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(), "file": p.name}
    persist()
    if errors:
        return 74
    if rc < 0:
        signal.signal(-rc, signal.SIG_DFL)
        os.kill(os.getpid(), -rc)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
