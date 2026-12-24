#!/usr/bin/env python3
"""Bind the actual Guarded/T11 hosted result using data checks only."""
from pathlib import Path
import hashlib
import json
import re

B = Path(__file__).resolve().parent
A = B / "artifact"
COMMIT = "2fad85f15e19e9419c9d82c6f208089fa67948e1"
RUN, JOB, ARTIFACT = 51673616726, 159731758207, 17804017753
MANIFEST = "9f5eaefff9e5c34d5a376c205edcd7a60f8989cc5e46f9bd578b9a48042c491c"
WORKFLOW = "72603e6997c9aa15dc852810c45c5151458d4a3d03530bf056140d21bd91df1c"
ZIP = "ce7504179e87bd7921e74113825dfdf62d1c9a6fb1f8370819554784d5cbdb2f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path): return json.loads(path.read_text())
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".pending")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

assert (B / "artifact.zip").stat().st_size == 17892309 and sha(B / "artifact.zip") == ZIP
files = load(B / "emitted-files.json")
pins = {r["path"]: r for r in files}
assert len(files) == len(pins) == 546
assert set(pins) == {p.relative_to(A).as_posix() for p in A.rglob("*") if p.is_file()}
for name, row in pins.items():
    path = A / name
    assert not path.is_symlink() and path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
emitted = {r["path"]: r for r in load(A / "emitted-files.json")}
assert len(emitted) == 545 and emitted == {k: v for k, v in pins.items() if k != "emitted-files.json"}

packet = A / "controls/packet"
assert sha(packet / "input-manifest.json") == MANIFEST
assert sha(A / "controls/serotine57-t5-gauge-verify.yml") == WORKFLOW
c = load(packet / "input-manifest.json")
for row in c["files"]:
    path = packet / row["path"]
    assert path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
assert sha(packet / "gate.py") == "4a8a7d62a4d82030e6a8d5df138d9783fcbcc3c5c9786e1f2e16b6c99f134d04"
assert sha(packet / "intake.py") == "e59364710b0313330745b7b50b27f7aec1ec7a343f2b5ad5d1edd0001548561f"
scope = load(A / "source-scope.json")
assert scope["status"] == "SOURCE_SCOPE_BOUND" and scope["source_commit"] == COMMIT
assert scope["manifest_sha256"] == MANIFEST and scope["workflow_sha256"] == WORKFLOW
assert scope["accepted_inputs"] == 55 and scope["new_endpoint_count"] == 5 and not scope["canonical_gate"]

r = load(A / "gate/receipt.json")
assert r["status"] == "PASS_SCOPED" and r["source_commit"] == COMMIT and r["run_id"] == str(RUN)
assert r["manifest_sha256"] == MANIFEST and not r["canonical_gate"] and not r["p196_decided"]
assert r["new_canonical_kernel_key"] is r["new_trace_sha256"] is None
assert (r["accepted_input_count"], r["accepted_new_module_count"], r["audited_endpoint_count"]) == (55, 2, 5)
assert r["old_dependency_builds"] == r["old_dependency_replays"] == 0 and not r["canonical_ledger_mutations"]
assert r["all_55_accepted_input_pairs_preserved"]
runtime = load(A / "runtime-receipt.json")
assert sha(A / "runtime-receipt.json") == r["runtime_receipt_sha256"]
assert runtime["workflow_commit"] == COMMIT and runtime["workflow_run_id"] == str(RUN)
assert runtime["lean_binary"]["sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
assert runtime["checker_binary"]["sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
assert runtime["checker_source_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
assert runtime["install_provenance"]["archive_sha256"] == "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
assert runtime["install_provenance"]["archive_bytes"] == 343842845
assert runtime["checker_build_log_sha256"] == sha(A / "checker-build.log")

context = load(A / "inputs/input-context.json")
assert context["status"] == "EXACT_55_ACCEPTED_INPUTS_READY" and context["manifest_sha256"] == MANIFEST
assert len(context["accepted_imports"]) == 55 and not context["native_invocations"]
assert context["overlap_variant_provenance"] == c["overlap_variant_provenance"]
old = {x["module"]: x for x in context["accepted_imports"]}
assert set(old) == {x["module"] for x in c["accepted_imports"]}
for row in c["accepted_imports"]:
    actual = old[row["module"]]
    assert all(actual[k] == v for k, v in row.items())
    for kind in ("source", "object"):
        path = A / "inputs" / row[kind + "_path"]
        assert sha(path) == row[kind + "_sha256"] and path.stat().st_size == actual[kind + "_bytes"]
scalar = load(packet / "scalar-intake.json")
assert len(scalar["members"]) == 14
for row in scalar["members"]:
    path = A / "inputs/evidence/scalar71/original" / row["path"]
    assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"]
prior = load(A / "inputs/evidence/corewidth/gate/receipt.json")
assert prior["status"] == "PASS_SCOPED" and prior["source_commit"] == "a7267ae61891f25197d53c13bb23aed3fde154f8"
assert (prior["accepted_input_count"], prior["accepted_new_module_count"], prior["audited_endpoint_count"]) == (53, 2, 8)
assert "P196.X07FiveReturnFullGauge.IncomingFourWidth" not in old
assert "P196.X07FiveReturnFullGauge.IncomingFourCore" in old and "P196.X07FiveReturnMinimality.Scalar" in old
post = load(A / "input-postcheck.json")
assert post["status"] == "ALL_55_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED"
assert post["accepted_module_count"] == 55 and set(post["checked_modules"]) == set(old)
assert not post["native_invocations"] and post["old_dependency_builds"] == post["old_dependency_replays"] == 0
assert not list((A / "inputs/lean").rglob("*.trace"))
assert not list((A / "inputs/lean").rglob("kernel-replay-ok.json"))

base = {"source_commit": COMMIT, "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT,
        "artifact_zip_sha256": ZIP, "artifact_bytes": 17892309,
        "raw_gate_receipt_sha256": sha(A / "gate/receipt.json"),
        "runtime_receipt_sha256": sha(A / "runtime-receipt.json"),
        "manifest_sha256": MANIFEST, "workflow_sha256": WORKFLOW,
        "data_intake_native_invocations": 0, "canonical_gate": False}
new_rows, objects, endpoints = [], {}, {}
assert [x["module"] for x in r["modules"]] == [x["module"] for x in c["targets"]]
for item, target in zip(r["modules"], c["targets"]):
    module = item["module"]
    assert item == load(A / "gate" / module / "receipt.json")
    assert item["status"] == "PASS_SCOPED" and item["same_object_official_replay"]
    assert item["imported_complete_type_ascriptions_passed"] and not item["canonical_gate"]
    assert item["canonical_kernel_key"] is item["trace_sha256"] is None
    assert item["input_context_sha256"] == sha(A / "inputs/input-context.json")
    assert item["previous_new_module_objects"] == objects
    src = A / "inputs" / target["source_path"]
    obj = src.with_suffix(".olean")
    assert sha(src) == item["source_sha256"] == target["source_sha256"]
    assert src.stat().st_size == item["source_bytes"] == target["source_bytes"]
    assert sha(obj) == item["object_sha256"] and obj.stat().st_size == item["object_bytes"]
    objects[module] = {"object_sha256": sha(obj), "object_bytes": obj.stat().st_size}
    assert len(item["retained_generated_files"]) == 3
    for row in item["retained_generated_files"]:
        file = A / "inputs" / row["path"]
        assert row["accepted"] and sha(file) == row["sha256"] and file.stat().st_size == row["bytes"]
    assert [s["name"] for s in item["stages"]] == ["compile", "official-replay", "imported-audit"]
    for stage in item["stages"]:
        assert stage == load(A / "gate" / module / (stage["name"] + ".json"))
        assert stage["status"] == "PASSED" and stage["returncode"] == 0
        assert stage["process_group_cleanup"] == "KILLED_AND_REAPED" and stage["wall_seconds"] < 1200
        log = A / "gate" / stage["log"]
        assert sha(log) == stage["log_sha256"] and log.stat().st_size == stage["log_bytes"]
    replay = (A / "gate" / module / "official-replay.log").read_text()
    assert re.findall(r"(?m)^replaying\s+(\S+)\s*$", replay) == [module]
    snippet = A / "gate" / module / "ImportedAudit.lean"
    assert sha(snippet) == item["audit_sha256"] == target["audit_sha256"]
    text = (A / "gate" / module / "imported-audit.log").read_text()
    matches = list(re.finditer(r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text))
    assert [m.group(1) for m in matches] == item["endpoints"] == target["endpoints"]
    axioms = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in matches}
    assert axioms == item["observed_axioms"] and all(set(a) <= ALLOWED for a in axioms.values())
    if target["predicate_type_and_body_print"]:
        assert "def X07FiveReturnFullGauge.FourFamilySource : Bool → Nat → Nat → Prop :=" in text
        assert item["predicate_body_equality_separately_proved"] is False
    for suffix in ("after-compile", "after-replay", "after-audit"):
        check = load(A / "gate" / module / (suffix + ".json"))
        assert check["status"] == "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED"
        assert check["accepted_input_count"] == 55 and check["generated"] == objects
    endpoints.update(axioms)
    new_rows.append({"module": module, "source_path": target["source_path"],
        "source_sha256": sha(src), "source_bytes": src.stat().st_size,
        "object_path": target["source_path"].removesuffix(".lean") + ".olean",
        "object_sha256": sha(obj), "object_bytes": obj.stat().st_size,
        "donor_kind": "SEROTINE57_ACCEPTED_STANDALONE", "trace_sha256_provenance": None,
        "canonical_key_provenance": None, "actual_receipt_path": "gate/" + module + "/receipt.json",
        "actual_receipt_sha256": sha(A / "gate" / module / "receipt.json")})
    save(B / "receipts" / (module + ".json"), {**base, **item,
         "schema": "p196-actual-new-standalone-module-acceptance-v1",
         "raw_module_receipt_sha256": sha(A / "gate" / module / "receipt.json")})
assert len(endpoints) == 5

run, timing = load(B / "run-metadata.json"), load(B / "run-timing.json")
jobs = load(B / "terminal-metadata.json")["jobs"]["jobs"]
assert run["head_sha"] == COMMIT and run["status"] == "completed" and run["conclusion"] == "success"
assert len(jobs) == 1 and jobs[0]["id"] == JOB and jobs[0]["conclusion"] == "success"
assert all(s["conclusion"] == "success" for s in jobs[0]["steps"])
save(B / "terminal-intake.json", {**base, "status": "EXACT_GUARDED_AND_T11_STANDALONE_ACCEPTANCE_INTAKE_PASSED",
    "emitted_file_count": 546, "accepted_input_count": 55, "new_module_count": 2,
    "new_endpoint_count": 5, "old55_preserved": True, "scalar_evidence_files_preserved": 14, "prior_core_module_receipts_preserved": 2,
    "accepted_context_count": 57, "new_objects": objects, "observed_axioms": endpoints,
    "old_dependency_builds": 0, "old_dependency_replays": 0,
    "p196_decided": False, "new_canonical_keys": None, "new_traces": None,
    "scope": "Scoped standalone acceptance of two modules and five endpoints. Canonical activation and unrestricted P196 remain outside this result."})
save(B / "accepted-context.json", {"schema": "p196-standalone-accepted-context-v1",
    "accepted_modules": list(old.values()) + new_rows, "module_count": 57,
    "canonical_gate": False, "old_objects_rebuilt_or_replayed": False,
    "overlap_variant_provenance": c["overlap_variant_provenance"]})
save(B / "accepted-guarded-donor.json", {**base, "schema": "p196-accepted-guarded-donor-v1",
    "artifact_name": "p196-serotine57-guarded-51673616726-1", "artifact_zip_sha256": ZIP,
    "files": files, "accepted_modules": list(old.values()) + new_rows,
    "new_module_order": [x["module"] for x in new_rows], "old55_source_context_sha256": sha(A / "inputs/input-context.json"),
    "accepted_context_sha256": sha(B / "accepted-context.json"), "raw_input_postcheck_sha256": sha(A / "input-postcheck.json")})
save(B / "execution-cost-observables.json", {"status": "ACTUAL_API_AND_STAGE_OBSERVATIONS",
    "run_id": RUN, "job_id": JOB, "run_duration_ms": timing["run_duration_ms"],
    "billable_api_payload": timing["billable"], "dollar_cost": None,
    "new_proof_stage_wall_seconds": {x["module"]: {s["name"]: s["wall_seconds"] for s in x["stages"]} for x in r["modules"]},
    "resource_limits_are_not_measured_usage": True, "local_native_proof_executions": 0})
for name in ("terminal-intake.json", "accepted-context.json", "accepted-guarded-donor.json"):
    print(name, sha(B / name))
