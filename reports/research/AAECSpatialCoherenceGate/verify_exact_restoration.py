"""Require exact old RightAlignedParity bytes before accepting the new leaf.

This reads the already completed strict gate. It launches no subprocess and
does not change proof sources, imported objects, or the gate report.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import resource

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
parser = argparse.ArgumentParser()
parser.add_argument("--manifest", type=Path, required=True)
parser.add_argument("--repository", type=Path, required=True)
parser.add_argument("--output", type=Path, required=True)
args = parser.parse_args()
RESTORED = "P196.UniformCapGluing.RightAlignedParity"
NEW = "P196.UniformCapGluing.RightLowNineExact"
SOURCE = "3e5c3dcc391040b5b60ed8ea8269307264fc66d2c7254fc066dd013b934c66a3"
OBJECT = "e9e598c6bad5ed7683b5069f72c80ab5f343877f0b5a81e9521e014919562332"
NEW_SOURCE = "9e5f07a2f131eff5a83174ca8b7e13963fe6991ad84d7f5f6a8ca23d21dbb217"
PRIOR_RECEIPT = "fa831d26cc54357bebadff5fdb3ea2e64ae954ef6f447802a087fa30df23a583"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def data(path, limit):
    assert path.is_file() and path.stat().st_size <= limit
    value = path.read_bytes()
    assert len(value) <= limit
    return value

def digest(value):
    return hashlib.sha256(value).hexdigest()

def safe_relative(value):
    path = Path(value)
    assert value and not path.is_absolute() and ".." not in path.parts
    assert "\\" not in value and str(path) == value
    return path

manifest_raw = data(args.manifest, 8 * 1024**2)
manifest = json.loads(manifest_raw)
assert digest(Path(__file__).read_bytes()) == manifest["exact_restoration_postcheck_sha256"]
spec = manifest["exact_object_restoration"]
assert spec["module"] == RESTORED and spec["source_sha256"] == SOURCE
assert spec["required_object_sha256"] == OBJECT
assert spec["prior_receipt_sha256"] == PRIOR_RECEIPT
assert manifest["pending_modules"] == [RESTORED, NEW]
assert len(manifest["modules"]) == 101
assert manifest["modules"][RESTORED]["recovery_of_previously_verified_object"] is True
assert manifest["modules"][RESTORED]["prior_object_sha256"] == OBJECT
assert manifest["modules"][NEW]["recovery_of_previously_verified_object"] is False
assert manifest["modules"][NEW]["source_sha256"] == NEW_SOURCE
assert manifest["resource_limits"] == {
    "one_cpu": True, "lean_threads": 1, "address_space_bytes": 8589934592,
    "cpu_seconds_per_command": 1200, "wall_seconds_per_command": 1200}
prior_raw = data(args.repository / safe_relative(spec["prior_receipt_path"]), 256 * 1024)
assert digest(prior_raw) == PRIOR_RECEIPT
prior = json.loads(prior_raw)
assert prior["module"] == RESTORED and prior["passed"] is True
assert prior["source_sha256"] == SOURCE and prior["object_sha256"] == OBJECT
assert prior["compiler_sha256"] == manifest["expected_compiler_binary_sha256"]
assert prior["checker_sha256"] == manifest["expected_checker_binary_sha256"]
assert prior["source_unchanged"] is True and prior["dependencies_unchanged"] is True
assert prior["contract_unchanged"] is True and prior["object_unchanged_during_replay"] is True
assert prior["dependency_rebuilds"] == 0
assert [s["name"] for s in prior["steps"]] == ["compile", "kernel_replay"]
assert all(s["exit"] == s["native_returncode"] == 0 for s in prior["steps"])
assert len(prior["dependencies"]) == 98
seen = set()
for dep in prior["dependencies"]:
    module = dep["module"]
    assert module not in seen
    seen.add(module)
    current = manifest["modules"][module]
    assert current["status"] == "previously_verified"
    assert dep["source_sha256"] == current["source_sha256"]
    assert dep["object_sha256"] == current["olean_sha256"]
    assert dep["imports"] == current["imports"]
report_raw = data(args.output / "TARGET_GATE_REPORT.json", 512 * 1024)
report = json.loads(report_raw)
assert report["schema"] == "p196.standalone_target_gate.v1"
assert report["status"] == "passed"
assert report["input_manifest_sha256"] == digest(manifest_raw)
assert report["runner_sha256"] == manifest["runner_sha256"]
assert report["compiler_binary_sha256"] == manifest["expected_compiler_binary_sha256"]
assert report["official_checker_binary_sha256"] == manifest["expected_checker_binary_sha256"]
assert report["official_checker_commit"] == manifest["official_checker_commit"]
assert report["dependency_rebuilds"] == 1 and report["protected_baseline_dependency_rebuilds"] == 0
assert report["previous_dependencies_unchanged"] is True
assert report["validated_previous_dependency_objects"] == 99
assert report["validated_pending_targets"] == 2
assert report["requested_modules"] == [RESTORED, NEW]
assert set(report["targets"]) == {RESTORED, NEW}
if os.environ.get("GITHUB_SHA"):
    assert report["source_commit"] == os.environ["GITHUB_SHA"]
if os.environ.get("GITHUB_RUN_ID"):
    assert str(report["run_id"]) == os.environ["GITHUB_RUN_ID"]
validated = []
for module in (RESTORED, NEW):
    row = report["targets"][module]
    current = manifest["modules"][module]
    assert row["module"] == module and row["passed"] is True
    assert row["source_commit"] == report["source_commit"]
    assert str(row["run_id"]) == str(report["run_id"])
    assert row["source_unchanged"] is True
    assert row["source_sha256"] == current["source_sha256"]
    assert row["olean_sha256"] == row["compiled_olean_sha256"] == row["post_replay_olean_sha256"]
    assert [s["step"] for s in row["steps"]] == ["compile", "kernel_replay"]
    assert all(s["exit"] == s["native_returncode"] == 0 for s in row["steps"])
    assert set(row["axioms"]) == set(current["expected_endpoints"])
    assert all(set(v) <= ALLOWED for v in row["axioms"].values())
    base = args.output / "overlay" / module.replace(".", "/")
    assert digest(data(base.with_suffix(".lean"), 1024**2)) == row["source_sha256"]
    assert digest(data(base.with_suffix(".olean"), 8 * 1024**2)) == row["olean_sha256"]
    direct = {m for m in current["imports"] if m.startswith("P196.") or m == "InteriorEncodingReflection"}
    assert set(row["dependency_source_object_hashes"]) == direct
    for dep, pins in row["dependency_source_object_hashes"].items():
        dep_spec = manifest["modules"][dep]
        expected_object = report["targets"][dep]["olean_sha256"] if dep in report["targets"] else dep_spec["olean_sha256"]
        assert pins == {"source_sha256": dep_spec["source_sha256"], "olean_sha256": expected_object}
    compile_text = None
    for step in row["steps"]:
        log = data(args.output / safe_relative(step["log"]), 128 * 1024)
        assert digest(log) == step["log_sha256"]
        if step["step"] == "compile":
            compile_text = log.decode("utf-8")
    axioms = {name: [a.strip() for a in values.split(",") if a.strip()]
              for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_text)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", compile_text):
        axioms[name] = []
    assert axioms == row["axioms"]
    validated.append({"module": module, "source_sha256": row["source_sha256"],
                      "object_sha256": row["olean_sha256"], "axioms": row["axioms"]})
restored = report["targets"][RESTORED]
assert restored["recovery_of_previously_verified_object"] is True
assert restored["prior_accepted_object_sha256"] == OBJECT
assert restored["recovered_object_matches_prior"] is True
assert restored["object_provenance"] == "fresh_recovery_compile_exact_prior_bytes"
assert restored["olean_sha256"] == OBJECT
assert restored["axioms"] == prior["axioms"]
result = {
    "schema": "p196.low9_exact.restoration_postcheck.v1", "status": "passed",
    "helper_sha256": digest(Path(__file__).read_bytes()),
    "input_manifest_sha256": digest(manifest_raw),
    "gate_report_sha256": digest(report_raw), "source_commit": report["source_commit"],
    "run_id": report["run_id"], "prior_receipt_sha256": PRIOR_RECEIPT,
    "exact_old_object_required_and_matched": OBJECT,
    "old_dependency_pairs_compared": len(seen),
    "restoration_is_not_new_mathematics": True,
    "new_leaf_acceptance_requires_this_pass": True,
    "accepted": validated, "compiler_or_checker_calls": 0, "native_queries": 0}
destination = args.output / "EXACT_RESTORATION_POSTCHECK.json"
assert not destination.exists()
destination.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True), flush=True)
