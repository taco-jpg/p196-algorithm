"""Compile only five new drafts against twenty source-bound canonical imports.

This diagnostic never writes acceptance keys or rebuilds an imported module.
The unchanged repository verifier remains the final proof acceptance gate.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / "lean"
COMPILER = ROOT.parent / "toolchains/lean-4.19.0-linux/bin/lean"
PACKET = json.loads((ROOT / "exact_source_packet.json").read_text())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3,) * 2)
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (256 * 1024**2, hard))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", required=True)
    parser.add_argument("--start-module", default=PACKET["files"][0]["module"])
    parser.add_argument("--only", action="store_true")
    args = parser.parse_args()
    bound = json.loads((ROOT / "canonical_import_restoration.json").read_text())
    assert bound["status"] == "READY_FOR_FIVE_NEW_SOURCE_DIAGNOSTICS"
    assert sha(COMPILER) == bound["compiler_sha256"]
    assert len(bound["modules"]) == 20
    assert all(sha(Path(r["object_path"])) == r["object_sha256"] for r in bound["modules"])
    diagnostics = ROOT / args.output_dir
    diagnostics.mkdir(exist_ok=False)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(LEAN_ROOT)
    env["LEAN_NUM_THREADS"] = "1"
    start_index = [row["module"] for row in PACKET["files"]].index(args.start_module)
    selected = PACKET["files"][start_index:start_index + 1] if args.only else PACKET["files"][start_index:]
    for row in selected:
        path = ROOT / row["path"]
        assert sha(path) == row["source_sha256"]
        name = row["module"].rsplit(".", 1)[1]
        log = diagnostics / (name + ".log")
        command = [str(COMPILER), "-j1", "-s262144", str(path),
                   "-R", str(LEAN_ROOT), "-o", str(path.with_suffix(".olean")), "--json"]
        started = time.monotonic()
        timed_out = False
        with log.open("xb") as stream:
            process = subprocess.Popen(command, cwd=LEAN_ROOT, env=env,
                                       stdout=stream, stderr=subprocess.STDOUT,
                                       preexec_fn=limits, start_new_session=True)
            try:
                code = process.wait(timeout=1200)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
        record = {"module": row["module"], "source_sha256": sha(path),
                  "compiler_sha256": sha(COMPILER), "command": command,
                  "exit_code": code, "timed_out": timed_out,
                  "seconds": time.monotonic() - started,
                  "log_sha256": sha(log), "canonical_acceptance": False,
                  "imports_receipt_sha256": sha(ROOT / "canonical_import_restoration.json"),
                  "old_compilations": 0, "official_kernel_replays": 0,
                  "solver_queries": 0}
        if code == 0:
            record["object_sha256"] = sha(path.with_suffix(".olean"))
        (diagnostics / (name + ".json")).write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps(record), flush=True)
        if code != 0:
            print(log.read_text()[:20000], flush=True)
            return 1
    assert all(sha(Path(r["object_path"])) == r["object_sha256"] for r in bound["modules"])
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
