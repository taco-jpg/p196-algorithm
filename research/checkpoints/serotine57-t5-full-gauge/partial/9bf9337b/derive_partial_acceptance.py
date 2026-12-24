#!/usr/bin/env python3
"""Bind the actual accepted Residue prefix and failed FourReturn hosted result using data checks only."""
from pathlib import Path
import hashlib
import json
import re

B = Path(__file__).resolve().parent
A = B / "artifact"
COMMIT = "9bf9337bea9c683d2e00ab07068cf2d24c40edbf"
RUN, JOB, ARTIFACT = 51677981781, 159746153905, 17805297291
MANIFEST = "f2824ebe2e3a3debfa1dbdfe44bdbbc939f7d2de5a1846f101a6c9d27a3ffa14"
WORKFLOW = "c96d875847f9dc552890ed9c628790170a53e722bd5cdabb120ae9e12d0f4211"
ZIP = "a0420c3e01ad08a535ed5bec704bbb8c6c4de92c7a8e2d60b5c5747e5d8f4f3f"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path): return json.loads(path.read_text())
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".pending")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

assert (B / "artifact.zip").stat().st_size == 19328671 and sha(B / "artifact.zip") == ZIP
files = load(B / "emitted-files.json")
pins = {r["path"]: r for r in files}
assert len(files) == len(pins) == 696
assert set(pins) == {p.relative_to(A).as_posix() for p in A.rglob("*") if p.is_file()}
for name, row in pins.items():
    path = A / name
    assert not path.is_symlink() and path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
emitted = {r["path"]: r for r in load(A / "emitted-files.json")}
assert len(emitted) == 695 and emitted == {k: v for k, v in pins.items() if k != "emitted-files.json"}

packet = A / "controls/packet"
assert sha(packet / "input-manifest.json") == MANIFEST
assert sha(A / "controls/serotine57-t5-gauge-verify.yml") == WORKFLOW
c = load(packet / "input-manifest.json")
for row in c["files"]:
    path = packet / row["path"]
    assert path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
assert sha(packet / "gate.py") == "c41f7017e67f605a2d765f3da4010ada7b2e1692d9981ed57e14250ea7d9d965"
assert sha(packet / "intake.py") == "307f7403dde4eb8f0079c9aac56c1aabdc8c1a2e8cf97096bd1dd7847b55010b"
scope = load(A / "source-scope.json")
assert scope["status"] == "SOURCE_SCOPE_BOUND" and scope["source_commit"] == COMMIT
assert scope["manifest_sha256"] == MANIFEST and scope["workflow_sha256"] == WORKFLOW
assert scope["accepted_inputs"] == 60 and scope["new_endpoint_count"] == 6 and not scope["canonical_gate"]

r = load(A / "gate/receipt.json")
assert r["status"] == "FAILED_NOT_ACCEPTED" and r["source_commit"] == COMMIT and r["run_id"] == str(RUN)
assert r["manifest_sha256"] == MANIFEST and not r["canonical_gate"] and not r["p196_decided"]
assert r["new_canonical_kernel_key"] is r["new_trace_sha256"] is None
assert (r["accepted_input_count"], r["new_module_count"], r["endpoint_count"]) == (60, 2, 6)
assert "accepted_new_module_count" not in r and "audited_endpoint_count" not in r
assert r["old_dependency_builds"] == r["old_dependency_replays"] == 0 and not r["canonical_ledger_mutations"]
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
assert context["status"] == "EXACT_60_ACCEPTED_INPUTS_READY" and context["manifest_sha256"] == MANIFEST
assert len(context["accepted_imports"]) == 60 and not context["native_invocations"]
assert context["overlap_variant_provenance"] == c["overlap_variant_provenance"]
old = {x["module"]: x for x in context["accepted_imports"]}
assert set(old) == {x["module"] for x in c["accepted_imports"]}
for row in c["accepted_imports"]:
    actual = old[row["module"]]
    assert all(actual[k] == v for k, v in row.items())
    for kind in ("source", "object"):
        path = A / "inputs" / row[kind + "_path"]
        assert sha(path) == row[kind + "_sha256"] and path.stat().st_size == actual[kind + "_bytes"]
donor = load(packet / "accepted-fourboundary-donor.json")
assert donor["artifact_id"] == 17804636388 and len(donor["files"]) == 596
prior_root = A / "inputs/evidence/fourboundary"
prior_evidence_count = 0
for row in donor["files"]:
    if row["path"].startswith("inputs/lean/"):
        continue
    path = prior_root / row["path"]
    assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"]
    prior_evidence_count += 1
prior = load(prior_root / "gate/receipt.json")
assert sha(prior_root / "gate/receipt.json") == donor["raw_gate_receipt_sha256"]
assert prior["status"] == "PASS_SCOPED" and prior["source_commit"] == "72b496dd4b17179bc2abe3ea018d7ac61cd719e9"
assert (prior["accepted_input_count"], prior["accepted_new_module_count"], prior["audited_endpoint_count"]) == (55, 2, 7)
common = load(packet / "accepted-eight-donor.json")
common_report = A / "inputs/evidence/common2/verification.json"
assert sha(common_report) == common["canonical_report_sha256"]
for name in ("Ancestry", "Exit", "FastAbsorption"):
    module = "P196.X07FiveReturnFullGauge." + name
    trace = A / "inputs/evidence/common2/selected-traces" / (module + ".trace")
    obj = A / "inputs" / old[module]["object_path"]
    assert sha(trace) == old[module]["trace_sha256_provenance"]
    assert hashlib.sha256(b"leanprover/lean4:v4.19.0" + obj.read_bytes() + trace.read_bytes()).hexdigest() == old[module]["canonical_key_provenance"] == common["accepted_eight_keys"][module]
for name, key in common["old38_keys"].items():
    assert old[name]["canonical_key_provenance"] == key
assert "P196.X07FiveReturnFullGauge.IncomingFourWidth" not in old
assert "P196.X07FiveReturnFullGauge.IncomingFourCore" in old and "P196.X07FiveReturnMinimality.Scalar" in old
post = load(A / "input-postcheck.json")
assert post["status"] == "ALL_60_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED"
assert post["accepted_module_count"] == 60 and set(post["checked_modules"]) == set(old)
assert not post["native_invocations"] and post["old_dependency_builds"] == post["old_dependency_replays"] == 0
assert not list((A / "inputs/lean").rglob("*.trace"))
assert not list((A / "inputs/lean").rglob("kernel-replay-ok.json"))

base = {"source_commit": COMMIT, "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT,
        "artifact_zip_sha256": ZIP, "artifact_bytes": 19328671,
        "raw_gate_receipt_sha256": sha(A / "gate/receipt.json"),
        "runtime_receipt_sha256": sha(A / "runtime-receipt.json"),
        "manifest_sha256": MANIFEST, "workflow_sha256": WORKFLOW,
        "data_intake_native_invocations": 0, "canonical_gate": False,
        "whole_run_conclusion": "failure", "whole_gate_status": "FAILED_NOT_ACCEPTED", "accepted_prefix_only": True}
new_rows, objects, endpoints = [], {}, {}
assert [x["module"] for x in r["modules"]] == [x["module"] for x in c["targets"]]
assert r["modules"][0]["module"] == "P196.X07FiveReturnFullGauge.ResidueTimeAncestry"
failed = r["modules"][1]
assert failed["module"] == "P196.X07FiveReturnFullGauge.FourReturnIntake"
assert failed["status"] == "FAILED_NOT_ACCEPTED" and failed == load(A / "gate" / failed["module"] / "receipt.json")
failed_target = c["targets"][1]
failed_source = A / "inputs" / failed_target["source_path"]
assert sha(failed_source) == failed["source_sha256"] == failed_target["source_sha256"]
assert failed_source.stat().st_size == failed["source_bytes"] == failed_target["source_bytes"]
assert failed["endpoints"] == failed_target["endpoints"]
assert [x["name"] for x in failed["stages"]] == ["compile"] and failed["stages"][0]["returncode"] == 1
assert failed["stages"][0]["status"] == "FAILED" and "object_sha256" not in failed
assert failed["stages"][0] == load(A / "gate" / failed["module"] / "compile.json")
assert failed["stages"][0]["process_group_cleanup"] == "KILLED_AND_REAPED"
assert not (A / "inputs/lean/P196/X07FiveReturnFullGauge/FourReturnIntake.olean").exists()
failure_log = A / "gate" / failed["module"] / "compile.log"
assert sha(failure_log) == failed["stages"][0]["log_sha256"]
assert "39:4: error: tactic 'simp' failed" in failure_log.read_text() and "49:4: error: tactic 'simp' failed" in failure_log.read_text()
for row in failed["retained_generated_files"]:
    file = A / "inputs" / row["path"]
    assert row["accepted"] is False and sha(file) == row["sha256"] and file.stat().st_size == row["bytes"]
for item, target in zip(r["modules"][:1], c["targets"][:1]):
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
        assert check["accepted_input_count"] == 60 and check["generated"] == objects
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
assert len(endpoints) == 2

run, timing = load(B / "run-metadata.json"), load(B / "run-timing.json")
jobs = load(B / "terminal-metadata.json")["jobs"]["jobs"]
assert run["head_sha"] == COMMIT and run["status"] == "completed" and run["conclusion"] == "failure"
assert len(jobs) == 1 and jobs[0]["id"] == JOB and jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "failure"
outcomes = load(A / "job-outcomes.json")
assert outcomes["gate"]["outcome"] == "failure" and outcomes["postcheck"]["outcome"] == "success"
save(B / "terminal-intake.json", {**base, "status": "EXACT_RESIDUE_PREFIX_ACCEPTED_FOUR_RETURN_COMPILE_FAILED",
    "emitted_file_count": 696, "accepted_input_count": 60, "target_module_count": 2,
    "accepted_new_module_count": 1, "accepted_endpoint_count": 2, "failed_module_count": 1, "unaccepted_endpoint_count": 4,
    "old60_preserved": True, "prior_donor_evidence_files_preserved": prior_evidence_count,
    "accepted_context_count": 61, "new_objects": objects, "observed_axioms": endpoints,
    "old_dependency_builds": 0, "old_dependency_replays": 0, "p196_decided": False,
    "new_canonical_keys": None, "new_traces": None, "failed_module": failed["module"],
    "failed_compile_log_sha256": sha(failure_log), "unaccepted_generated_files": failed["retained_generated_files"],
    "scope": "The first module and its two endpoints passed compile, same-object replay and imported audit. The second module failed compilation and has no accepted object. The whole workflow remains failed."})
save(B / "accepted-context.json", {"schema": "p196-standalone-accepted-context-v1",
    "accepted_modules": list(old.values()) + new_rows, "module_count": 61,
    "canonical_gate": False, "old_objects_rebuilt_or_replayed": False,
    "overlap_variant_provenance": c["overlap_variant_provenance"], "whole_run_conclusion": "failure", "accepted_prefix_only": True})
save(B / "accepted-residue-donor.json", {**base, "schema": "p196-accepted-residue-prefix-donor-v1",
    "artifact_name": "p196-serotine57-four-return-51677981781-1", "artifact_zip_sha256": ZIP,
    "files": files, "accepted_modules": list(old.values()) + new_rows,
    "new_module_order": [x["module"] for x in new_rows], "failed_module_order": [failed["module"]],
    "old60_source_context_sha256": sha(A / "inputs/input-context.json"),
    "accepted_context_sha256": sha(B / "accepted-context.json"), "raw_input_postcheck_sha256": sha(A / "input-postcheck.json")})
save(B / "execution-cost-observables.json", {"status": "ACTUAL_API_AND_STAGE_OBSERVATIONS",
    "run_id": RUN, "job_id": JOB, "run_duration_ms": timing["run_duration_ms"],
    "billable_api_payload": timing["billable"], "dollar_cost": None,
    "new_proof_stage_wall_seconds": {x["module"]: {s["name"]: s["wall_seconds"] for s in x["stages"]} for x in r["modules"]},
    "resource_limits_are_not_measured_usage": True, "local_native_proof_executions": 0})
for name in ("terminal-intake.json", "accepted-context.json", "accepted-residue-donor.json"):
    print(name, sha(B / name))
