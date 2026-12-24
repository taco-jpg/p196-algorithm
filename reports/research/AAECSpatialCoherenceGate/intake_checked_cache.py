"""Validate and reuse exact accepted leaves from a pinned prior hosted cache."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil

parser = argparse.ArgumentParser()
parser.add_argument("--cache-index", type=int, default=0)
args = parser.parse_args()
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
TEMP = Path(os.environ["RUNNER_TEMP"])
PREFIX = ROOT / "reports/research/AAECSpatialCoherenceGate"
MANIFEST = PREFIX / "manifest.json"
CONFIG = json.loads(MANIFEST.read_bytes())
PRIOR = TEMP / "aaec-spatial-checked-target-cache"
OUT = TEMP / "aaec-spatial-target-evidence"
OVERLAY = OUT / "overlay"

def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()

assert sha(Path(__file__)) == CONFIG["cache_intake_sha256"]
entry = CONFIG["accepted_cache_intakes"][args.cache_index]
assert PRIOR.is_dir(), "Exact accepted cache was not restored"
prior_manifest_path = ROOT / entry["prior_manifest_path"]
assert sha(prior_manifest_path) == entry["prior_manifest_sha256"]
prior_manifest = json.loads(prior_manifest_path.read_bytes())
report_path = PRIOR / "TARGET_GATE_REPORT.json"
assert sha(report_path) == entry["report_sha256"]
report = json.loads(report_path.read_bytes())
assert report["source_commit"] == entry["source_commit"]
assert str(report["run_id"]) == str(entry["run_id"])
assert report["input_manifest_sha256"] == entry["prior_manifest_sha256"]
assert report["runner_sha256"] == entry["runner_sha256"]
assert report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
assert report["compiler_binary_sha256"] == CONFIG["expected_compiler_binary_sha256"]
assert report["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
assert report["official_checker_commit"] == CONFIG["official_checker_commit"]
assert report["protected_baseline_dependency_rebuilds"] == 0
assert report["invented_lake_traces"] == 0
assert report["canonical_whole_closure_gate"] is False
assert report["validated_previous_dependency_objects"] == entry["prior_ready_modules"]
assert report["validated_pending_targets"] == len(prior_manifest["pending_modules"])
assert report["requested_modules"] == prior_manifest["pending_modules"]
for module, previous in prior_manifest["modules"].items():
    if module in prior_manifest["pending_modules"]:
        continue
    current = CONFIG["modules"][module]
    for field in ["source_sha256", "olean_sha256", "imports"]:
        assert current[field] == previous[field], (module, field, "baseline changed")

index = json.loads((PRIOR / "CACHE_CONTENTS.json").read_bytes())
assert index["gate_report_sha256"] == entry["report_sha256"]
assert index["unaccepted_objects_copied"] is False
accepted_index = {row["module"]: row for row in index["accepted"]}
assert len(accepted_index) == len(index["accepted"])
assert set(accepted_index) == set(entry["modules"])
assert {name for name, row in report["targets"].items() if row.get("passed")} == set(entry["modules"])
validated = []
for module in entry["modules"]:
    current = CONFIG["modules"][module]
    previous = prior_manifest["modules"][module]
    row = report["targets"][module]
    assert current["status"] == "previously_verified"
    assert module not in CONFIG["pending_modules"]
    assert module not in {item["module"] for item in CONFIG["added_sources"]}
    assert row["passed"] is True and row["source_unchanged"] is True
    assert row["module"] == module
    assert row["source_commit"] == entry["source_commit"]
    assert str(row["run_id"]) == str(entry["run_id"])
    assert row["source_sha256"] == current["source_sha256"] == previous["source_sha256"]
    assert row["compiled_olean_sha256"] == row["post_replay_olean_sha256"] == current["olean_sha256"]
    assert row["official_checker_commit"] == CONFIG["official_checker_commit"]
    assert row["official_checker_binary_sha256"] == CONFIG["expected_checker_binary_sha256"]
    assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
    assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
    assert set(row["axioms"]) == set(current["expected_endpoints"]) == set(previous["expected_endpoints"])
    assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} for axioms in row["axioms"].values())
    assert accepted_index[module]["source_sha256"] == current["source_sha256"]
    assert accepted_index[module]["object_sha256"] == current["olean_sha256"]
    for dependency, pins in row["dependency_source_object_hashes"].items():
        selected = CONFIG["modules"][dependency]
        assert pins["source_sha256"] == selected["source_sha256"]
        assert pins["olean_sha256"] == selected["olean_sha256"]
    relative = Path(*module.split("."))
    src = PRIOR / "overlay" / relative.with_suffix(".lean")
    obj = PRIOR / "overlay" / relative.with_suffix(".olean")
    assert sha(src) == current["source_sha256"]
    assert sha(obj) == current["olean_sha256"]
    validated.append((module, src, obj))

OUT.mkdir(parents=True, exist_ok=True)
for module, src, obj in validated:
    for original in [src, obj]:
        target = OVERLAY / original.relative_to(PRIOR / "overlay")
        assert not target.exists(), (target, "would overwrite an existing input")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
        assert sha(target) == sha(original)
history = OUT / "accepted_cache_history" / (str(entry["run_id"]) + "-" + str(entry["run_attempt"]))
assert not history.exists(), "Would overwrite prior cache evidence"
history.parent.mkdir(parents=True, exist_ok=True)
shutil.move(str(PRIOR), str(history))
assert not PRIOR.exists()
receipt = {
    "schema": "p196.exact_accepted_cache_intake.v1",
    "passed": True,
    "cache_key": entry["cache_key"],
    "prior_source_commit": entry["source_commit"],
    "prior_gate_report_sha256": entry["report_sha256"],
    "prior_manifest_sha256": entry["prior_manifest_sha256"],
    "intake_helper_sha256": sha(Path(__file__)),
    "copied": [{"module": module,
               "source_sha256": CONFIG["modules"][module]["source_sha256"],
               "object_sha256": CONFIG["modules"][module]["olean_sha256"]}
              for module, _, _ in validated],
    "recompiled_or_replayed": [],
    "full_prior_cache_evidence_preserved": str(history),
    "new_run_cache_destination_left_empty": True,
}
destination = OUT / ("CACHE_INTAKE_" + str(args.cache_index) + ".json")
destination.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, sort_keys=True), flush=True)
