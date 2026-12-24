"""Isolate exact saved native22 reductions; this is not a canonical proof gate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time

def need(value, message):
    if not value:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def write_json(path, value):
    with path.open("x", encoding="utf8") as handle:
        json.dump(value, handle, indent=2)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    root = packet.parents[3]
    plan = json.loads((packet / "plan.json").read_text())
    need(plan["toolchain"] == "leanprover/lean4:v4.19.0", "Toolchain changed")
    need((root / "lean/lean-toolchain").read_text().strip() == plan["toolchain"], "Wrong runtime")
    need(plan["virtual_memory_bytes"] == 8589934592 and
         plan["compiler_execution_arguments"] == ["-j1", "-s262144"] and
         plan["os_stack_limit_bytes"] == 268435456, "Execution limits changed")
    rows = [row for row in plan["cases"] if row["name"] == args.case]
    need(len(rows) == 1, "Case must be uniquely listed")
    row = rows[0]
    need(0 < row["timeout_seconds"] <= 1200, "Per-file time limit exceeded")
    snapshot = packet / row["source_file"]
    raw = snapshot.read_bytes()
    need(len(raw) == row["source_bytes"] and digest(snapshot) == row["source_sha256"],
         "Diagnostic source differs")
    output = args.output.resolve() / row["name"]
    output.mkdir(parents=True, exist_ok=False)
    stage = output / "stage"
    source = stage / "P196/FoldedDFAMonitor/Native22Refutation/ReductionDiagnostic" / (row["name"] + ".lean")
    source.parent.mkdir(parents=True)
    source.write_bytes(raw)
    object_path = output / (row["name"] + ".olean")
    command = ["lake", "env", "lean", "-j1", "-s262144", str(source), "-R", str(stage),
               "-o", str(object_path), "-i", str(output / (row["name"] + ".ilean")),
               "-c", str(output / (row["name"] + ".c")), "--json"]
    resource.setrlimit(resource.RLIMIT_AS, (plan["virtual_memory_bytes"],) * 2)
    inherited_stack = list(resource.getrlimit(resource.RLIMIT_STACK))
    need(inherited_stack[1] == resource.RLIM_INFINITY or
         inherited_stack[1] >= plan["os_stack_limit_bytes"], "OS hard stack limit is too small")
    resource.setrlimit(resource.RLIMIT_STACK,
                       (plan["os_stack_limit_bytes"], inherited_stack[1]))
    version = subprocess.run(["lake", "env", "lean", "--version"], cwd=root / "lean",
                             text=True, capture_output=True, check=True)
    need("version 4.19.0" in version.stdout, "Unexpected compiler version")
    record = {
        "schema": "p196-native22-reduction-isolation-result-v1",
        "case": row["name"], "source_sha256": row["source_sha256"],
        "source_base": plan["source_base"], "workflow_source": os.environ.get("GITHUB_SHA"),
        "workflow_run": os.environ.get("GITHUB_RUN_ID"), "command": command,
        "virtual_memory_limit_bytes": plan["virtual_memory_bytes"],
        "stack_limit_bytes": list(resource.getrlimit(resource.RLIMIT_STACK)),
        "inherited_stack_limit_bytes": inherited_stack,
        "lean_thread_stack_kib": 262144,
        "per_file_timeout_seconds": row["timeout_seconds"],
        "compiler_version": version.stdout.strip(), "official_kernel_replay": False,
        "canonical_acceptance": False, "old_module_build_requested": False,
        "solver_calls": 0, "trajectory_probes": 0
    }
    log = output / "compiler.log"
    start = time.monotonic()
    timed_out = False
    with log.open("xb") as handle:
        process = subprocess.Popen(command, cwd=root / "lean", stdout=handle,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=row["timeout_seconds"])
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
        handle.flush()
        os.fsync(handle.fileno())
    record.update(compiler_exit_code=code, timed_out=timed_out,
                  wall_seconds=time.monotonic() - start, compiler_log_sha256=digest(log),
                  status="COMPILER_SUCCEEDED_DIAGNOSTIC_ONLY" if code == 0 else
                         "COMPILER_FAILED_DIAGNOSTIC_ONLY")
    record["outputs"] = {
        path.name: {"bytes": path.stat().st_size, "sha256": digest(path)}
        for path in output.iterdir() if path.is_file()
    }
    write_json(output / "receipt.json", record)
    durable = packet / "results"
    durable.mkdir(exist_ok=True)
    write_json(durable / (row["name"] + ".json"), record)
    (durable / (row["name"] + ".log")).write_bytes(log.read_bytes())
    print(json.dumps(record, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
