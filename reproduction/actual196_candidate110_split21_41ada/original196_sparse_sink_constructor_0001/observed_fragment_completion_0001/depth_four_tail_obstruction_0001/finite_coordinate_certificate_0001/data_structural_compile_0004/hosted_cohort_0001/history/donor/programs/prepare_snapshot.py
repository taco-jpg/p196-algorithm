#!/usr/bin/env python3
"""Create one stable byte snapshot after the reviewed subject step has terminated."""
import argparse
import hashlib
import os
from pathlib import Path
import signal
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HELPERS = {
    "cohort_common.py": "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c",
    "process_once.py": "bb3d1755446fa6746c7cc2cb77d74dd8eba68e46b09abf19880face5797145fc",
    "cohort_preflight.py": "b6e68b2a037db1934be772a22e5cd3ddf578d00262a7df13457f2b3ea0dd5f34",
    "snapshot_export.py": "a04f0e99f7599bf5ff7d649f5bfc929c2fdacd6a71ad3b2f452908f2cae33d46"
}
for name, expected in HELPERS.items():
    path = HERE / name
    if path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("SNAPSHOT_CALLER_HELPER_IDENTITY")
sys.path.insert(0, str(HERE))
from cohort_common import CohortError, need, read, parse, file_pin, save, HEX64
from cohort_preflight import current_context, source_authority_gate
from snapshot_export import snapshot, OWNED_ROOTS, SNAPSHOT_OUTPUT

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--dispatch", required=True)
    parser.add_argument("--dispatch-sha256", required=True)
    args = parser.parse_args()
    package = Path(args.package).resolve(strict=True)
    dispatch_path = Path(args.dispatch).absolute()
    need(dispatch_path == package / "activation/dispatch.json" and
         HEX64.fullmatch(args.dispatch_sha256), "SNAPSHOT_DISPATCH_PATH")
    observed = file_pin(dispatch_path)
    need(observed["sha256"] == args.dispatch_sha256, "SNAPSHOT_DISPATCH_IDENTITY")
    dispatch, peer, root, reservation = current_context(
        package, read(dispatch_path, observed), {"admission_only": True})
    index = parse(read(package / "control_index.json", dispatch["control_index"]))
    need(index["schema"] == "p196.original196_finite_data_resource_options_compile0003.control_index.v1" and
         index["status"] == "BOUND_EXACT_CURRENT_OPERATIONS", "SNAPSHOT_CONTROL_INDEX")
    entries = {x["path"]: x for x in index["files"]}
    need(len(entries) == len(index["files"]), "SNAPSHOT_UNIQUE_CONTROLS")
    for name, expected in entries.items():
        read(package / name, expected)
    source_authority_gate(package, entries)
    fields = parse(read(package / "review_fields.json", entries["review_fields.json"]))["required_fields"]
    for record in (peer, root):
        need(record["reviewed_control_index_sha256"] == dispatch["control_index"]["sha256"] and
             record["all_current_fields_pass"] is True, "SNAPSHOT_CURRENT_OPERATIONS")
        for key, expected in fields.items():
            need(key in record and record[key] == expected, "SNAPSHOT_REVIEW_FIELD")
    need(reservation["control_index"] == dispatch["control_index"] and
         reservation["snapshot"] == {
             "snapshot_calls": 1, "maximum_seconds": 420,
             "payload_files_maximum": 2047, "regular_files_including_manifest": 2048,
             "expanded_bytes_including_manifest": 1140850688,
             "manifest_bytes": 4194304, "entry_count": 8192,
             "subject_calls": 0, "retry_budget": 0},
         "SEPARATE_RESERVED_STABLE_SNAPSHOT")
    binding = {
        "schema": "p196.third.staged.snapshot_binding.v1",
        "scope": "original196_finite_data_resource_options_compile0003", "repository": "taco-jpg/p196-algorithm",
        "candidate_sha": os.environ["GITHUB_SHA"],
        "source_parent_sha": dispatch["expected_source_parent"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1, "event": "push",
        "branch": dispatch["branch"], "workflow_path": dispatch["workflow_path"],
        "control_index_sha256": dispatch["control_index"]["sha256"],
        "subject_job_key": "finite-stages", "export_job_key": "publish-custody"}
    save(package / "execution_evidence/snapshot_binding.json", binding)
    def deadline(_signum, _frame):
        raise TimeoutError("SNAPSHOT_PHASE_DEADLINE")
    signal.signal(signal.SIGALRM, deadline)
    signal.setitimer(signal.ITIMER_REAL, 420)
    try:
        snapshot(binding, {k: str(v) for k, v in OWNED_ROOTS.items()}, SNAPSHOT_OUTPUT)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    return 0

if __name__ == "__main__":
    try:
        code = main()
    except BaseException as error:
        code = 1
        print('{"scope":"original196_finite_data_resource_options_compile0003","phase":"stable_snapshot","ready":false,"retry":false,"error_class":"' +
              type(error).__name__ + '"}', flush=True)
    raise SystemExit(code)
