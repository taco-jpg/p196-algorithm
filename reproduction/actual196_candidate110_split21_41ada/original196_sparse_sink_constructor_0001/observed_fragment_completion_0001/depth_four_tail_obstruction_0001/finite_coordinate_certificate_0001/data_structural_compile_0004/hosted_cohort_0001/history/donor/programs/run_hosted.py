#!/usr/bin/env python3
"""Admit one reviewed hosted scope, preserve each phase before deciding whether to continue."""
import argparse
import hashlib
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HELPERS = {
    "cohort_common.py": "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c",
    "process_once.py": "bb3d1755446fa6746c7cc2cb77d74dd8eba68e46b09abf19880face5797145fc",
    "cohort_preflight.py": "b6e68b2a037db1934be772a22e5cd3ddf578d00262a7df13457f2b3ea0dd5f34"
}
for name, expected in HELPERS.items():
    path = HERE / name
    if path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("WRAPPER_HELPER_IDENTITY")
sys.path.insert(0, str(HERE))
from cohort_common import CohortError, need, read, parse, file_pin, save, HEX64
from cohort_preflight import current_context

PHASES = (("materializer", "materialize_external_inputs.py", 480),
          ("cohort", "run_cohort.py", 4500))
CONTEXT_KEYS = ("GITHUB_ACTIONS", "GITHUB_REPOSITORY", "GITHUB_EVENT_NAME",
                "GITHUB_RUN_ATTEMPT", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID",
                "GITHUB_WORKSPACE", "GITHUB_JOB")
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--dispatch", required=True)
    parser.add_argument("--dispatch-sha256", required=True)
    args = parser.parse_args()
    root = None
    entered = []
    error = None
    try:
        package = Path(args.package).resolve(strict=True)
        dispatch_path = Path(args.dispatch).absolute()
        need(dispatch_path == package / "activation/dispatch.json" and
             HEX64.fullmatch(args.dispatch_sha256), "WRAPPER_DISPATCH_PATH")
        observed = file_pin(dispatch_path)
        need(observed["sha256"] == args.dispatch_sha256, "WRAPPER_DISPATCH_BYTES")
        d, peer, adopted, reservation = current_context(
            package, read(dispatch_path, observed), {"admission_only": True})
        index = parse(read(package / "control_index.json", d["control_index"]))
        need(index["schema"] == "p196.original196_finite_data_resource_options_compile0003.control_index.v1" and
             index["status"] == "BOUND_EXACT_CURRENT_OPERATIONS", "WRAPPER_INDEX")
        entries = {x["path"]: x for x in index["files"]}
        need(len(entries) == len(index["files"]), "WRAPPER_UNIQUE_INDEX")
        read(HERE / "run_hosted.py", entries["programs/run_hosted.py"])
        for _, script, _ in PHASES:
            read(HERE / script, entries["programs/" + script])
        proposed = package / "execution_evidence/subject"
        need(not proposed.exists() and not proposed.is_symlink(), "WRAPPER_NO_REENTRY")
        proposed.mkdir(parents=True, exist_ok=False)
        root = proposed
        save(root / "wrapper_claim.json", {
            "status": "ONE_HOSTED_SCOPE_CLOSED_BEFORE_PHASES",
            "candidate": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "attempt": 1, "control_index": d["control_index"],
            "automatic_retry": False, "Root_FULL": False})
        for name, script, seconds in PHASES:
            directory = root / name
            directory.mkdir()
            argv = [sys.executable, "-B", "-E", str(HERE / script),
                    "--package", str(package), "--dispatch", str(dispatch_path),
                    "--dispatch-sha256", args.dispatch_sha256]
            env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
            env.update({key: os.environ[key] for key in CONTEXT_KEYS})
            if name == "materializer":
                need(os.environ.get("GH_TOKEN"), "WRAPPER_ARTIFACT_TOKEN")
                env["GH_TOKEN"] = os.environ["GH_TOKEN"]
            entered.append(name)
            save(directory / "intent.json", {
                "phase": name, "command": argv, "timeout_seconds": seconds,
                "call_number": 1, "retry_budget": 0, "closed_before_spawn": True,
                "credential_scope": "ARTIFACT_READ_ONLY" if name == "materializer" else "NO_CREDENTIALS"})
            started = time.monotonic()
            proc = None
            result = None
            timed_out = False
            captured_error = None
            output = directory / "output.log"
            with output.open("xb") as stream:
                try:
                    proc = subprocess.Popen(argv, stdout=stream, stderr=subprocess.STDOUT,
                        env=env, cwd=Path(os.environ["GITHUB_WORKSPACE"]), start_new_session=True)
                    result = proc.wait(timeout=seconds)
                except subprocess.TimeoutExpired:
                    timed_out = True
                except BaseException as found:
                    captured_error = type(found).__name__
                finally:
                    if proc is not None and result is None:
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        result = proc.wait()
                    stream.flush()
                    os.fsync(stream.fileno())
            save(directory / "receipt.json", {
                "phase": name, "returncode": result, "timed_out": timed_out,
                "unknown": captured_error is not None or result is None,
                "error_class": captured_error, "output": file_pin(output),
                "wall_seconds": time.monotonic() - started, "timeout_seconds": seconds,
                "call_number": 1, "outcome_closed": True, "retry_budget": 0,
                "subject_call_counts_require_saved_coordinator_ledgers": True,
                "Root_FULL": False})
            need(result == 0 and not timed_out and captured_error is None,
                 "PHASE_FAILED_OR_UNKNOWN_NO_LATER_ENTRY")
        save(root / "wrapper_disposition.json", {
            "status": "COORDINATOR_FINISHED_PENDING_INDEPENDENT_STAGE_ACCEPTANCE",
            "entered_phases": entered, "Root_FULL": False, "retry_budget": 0})
    except BaseException as found:
        error = found
        if root is not None:
            try:
                save(root / "wrapper_failure.json", {
                    "status": "STOPPED_AT_FIRST_FAILED_OR_UNKNOWN_PHASE",
                    "entered_phases": entered, "error_class": type(found).__name__,
                    "code": str(found) if isinstance(found, CohortError) else "UNEXPECTED_EXCEPTION",
                    "later_phases": [x[0] for x in PHASES if x[0] not in entered],
                    "retry_budget": 0, "Root_FULL": False})
            except BaseException:
                pass
    print('{"scope":"original196_finite_data_resource_options_compile0003","phase":"hosted_wrapper","Root_FULL":false,"exit":' +
          str(0 if error is None else 1) + '}')
    raise SystemExit(0 if error is None else 1)
if __name__ == "__main__":
    main()
