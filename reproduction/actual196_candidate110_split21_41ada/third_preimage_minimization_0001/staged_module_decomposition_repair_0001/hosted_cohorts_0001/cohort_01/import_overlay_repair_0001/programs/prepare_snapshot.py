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
    "process_once.py": "d9dafa29e2ce7254fcbe7009cd25a1c4e0de0b209238f26ab24685e4e0a0ad52",
    "cohort_preflight.py": "294229aa4430ef89a9b8fe7aef7a55ecac54c866ceb34bf4854e2f58ff952fb2",
    "snapshot_export.py": "9921c7aaf1f5c3d1940ce8583d753b9ce81d3c50eb4ae6b4afc6e90a3ec659c7"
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
    need(index["schema"] == "p196.third_staged_c01_import_overlay_repair1.control_index.v1" and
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
             "snapshot_calls": 1, "maximum_seconds": 300,
             "payload_files_maximum": 1023, "regular_files_including_manifest": 1024,
             "expanded_bytes_including_manifest": 570425344,
             "manifest_bytes": 1048576, "entry_count": 4096,
             "subject_calls": 0, "retry_budget": 0},
         "SEPARATE_RESERVED_STABLE_SNAPSHOT")
    binding = {
        "schema": "p196.third.staged.snapshot_binding.v1",
        "scope": "third_staged_0001_c01_import_overlay_r1", "repository": "taco-jpg/p196-algorithm",
        "candidate_sha": os.environ["GITHUB_SHA"],
        "source_parent_sha": dispatch["expected_source_parent"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": 1, "event": "push",
        "branch": dispatch["branch"], "workflow_path": dispatch["workflow_path"],
        "control_index_sha256": dispatch["control_index"]["sha256"],
        "subject_job_key": "third-stages", "export_job_key": "publish-custody"}
    save(package / "execution_evidence/snapshot_binding.json", binding)
    def deadline(_signum, _frame):
        raise TimeoutError("SNAPSHOT_PHASE_DEADLINE")
    signal.signal(signal.SIGALRM, deadline)
    signal.setitimer(signal.ITIMER_REAL, 300)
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
        print('{"scope":"third_staged_0001_c01_import_overlay_r1","phase":"stable_snapshot","ready":false,"retry":false,"error_class":"' +
              type(error).__name__ + '"}', flush=True)
    raise SystemExit(code)
