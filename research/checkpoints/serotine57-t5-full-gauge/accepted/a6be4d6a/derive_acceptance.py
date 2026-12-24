#!/usr/bin/env python3
"""Bind the actual FourReturn-only hosted acceptance; data checks, no proof execution."""
from pathlib import Path
import hashlib
import json
import re

B = Path(__file__).resolve().parent
A = B / "artifact"
COMMIT = "a6be4d6a76d2a482535af1ebed9d783d7baa8893"
RUN, JOB, ARTIFACT = 51680866226, 159755694464, 17806454654
MANIFEST = "d1771f6a9b9936d5ec37ba7b69f3863981ed017304106f3983f014e513586d6f"
WORKFLOW = "ee548da28e92162c2d98a064905ed9ac09d5f460871c9f3021e3e3df88e0dddc"
ZIP = "e99b7bab47e4b417daf1f4ea55e13b4fe2fedc56e748868b042d92a0bbbd2171"
MODULE = "P196.X07FiveReturnFullGauge.FourReturnIntake"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path): return json.loads(path.read_text())
def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".pending")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)

assert (B / "artifact.zip").stat().st_size == 36199129 and sha(B / "artifact.zip") == ZIP
files = load(B / "emitted-files.json")
pins = {r["path"]: r for r in files}
assert len(files) == len(pins) == 860
assert set(pins) == {p.relative_to(A).as_posix() for p in A.rglob("*") if p.is_file()}
for name, row in pins.items():
    path = A / name
    assert not path.is_symlink() and path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
emitted = {r["path"]: r for r in load(A / "emitted-files.json")}
assert len(emitted) == 859 and emitted == {k: v for k, v in pins.items() if k != "emitted-files.json"}

packet = A / "controls/packet"
assert sha(packet / "input-manifest.json") == MANIFEST
assert sha(A / "controls/serotine57-t5-gauge-verify.yml") == WORKFLOW
c = load(packet / "input-manifest.json")
assert c["publication_parent"] == "9d2a91b4d21be2bf3f0095f1427fc3f52b855bfd"
assert len(c["targets"]) == 1 and c["targets"][0]["module"] == MODULE
for row in c["files"]:
    path = packet / row["path"]
    assert path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
assert sha(packet / "gate.py") == "ac6d729bff1f8fd2b4f8fca9720510a8c1b71a663a99bd6cfac57270f73c059e"
assert sha(packet / "intake.py") == "97df8a595da0c0659a9403521db0d039b7a224c538621450325802efa3511604"
scope = load(A / "source-scope.json")
assert scope["status"] == "SOURCE_SCOPE_BOUND" and scope["source_commit"] == COMMIT
assert scope["manifest_sha256"] == MANIFEST and scope["workflow_sha256"] == WORKFLOW
assert scope["accepted_inputs"] == 61 and scope["new_endpoint_count"] == 4 and not scope["canonical_gate"]

r = load(A / "gate/receipt.json")
assert r["status"] == "PASS_SCOPED" and r["source_commit"] == COMMIT and r["run_id"] == str(RUN)
assert r["manifest_sha256"] == MANIFEST and not r["canonical_gate"] and not r["p196_decided"]
assert r["new_canonical_kernel_key"] is r["new_trace_sha256"] is None
assert (r["accepted_input_count"], r["new_module_count"], r["endpoint_count"],
        r["accepted_new_module_count"], r["audited_endpoint_count"]) == (61, 1, 4, 1, 4)
assert r["all_61_accepted_input_pairs_preserved"]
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
assert r["resource_limits"]["address_space_bytes"] == 8589934592
assert len(r["resource_limits"]["cpu_affinity"]) == 1
assert r["resource_limits"]["module_proof_budget_seconds"] == 1190
assert r["resource_limits"]["total_per_module_proof_wall_seconds_upper_bound"] == 1195

context = load(A / "inputs/input-context.json")
assert context["status"] == "EXACT_61_ACCEPTED_INPUTS_READY" and context["manifest_sha256"] == MANIFEST
assert len(context["accepted_imports"]) == 61 and not context["native_invocations"]
assert context["accepted_imports"] == c["accepted_imports"]
assert context["overlap_variant_provenance"] == c["overlap_variant_provenance"]
old = {x["module"]: x for x in context["accepted_imports"]}
assert len(old) == 61 and MODULE not in old
for row in c["accepted_imports"]:
    for kind in ("source", "object"):
        path = A / "inputs" / row[kind + "_path"]
        assert sha(path) == row[kind + "_sha256"] and path.stat().st_size == row[kind + "_bytes"]
donor = load(packet / "accepted-residue-donor.json")
assert sha(packet / "accepted-residue-donor.json") == "5a4188ca222b50cbb82bd00f9b6c3b306f90a89853fe51ea715000cff334642c"
assert donor["artifact_id"] == 17805297291 and len(donor["files"]) == 696
assert donor["accepted_modules"] == c["accepted_imports"] and donor["accepted_prefix_only"] is True
assert donor["whole_run_conclusion"] == "failure" and donor["whole_gate_status"] == "FAILED_NOT_ACCEPTED"
prior_root = A / "inputs/evidence/fourreturn1"
assert {p.relative_to(prior_root).as_posix() for p in prior_root.rglob("*") if p.is_file()} == {x["path"] for x in donor["files"]}
for row in donor["files"]:
    path = prior_root / row["path"]
    assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"]
prior = load(prior_root / "gate/receipt.json")
assert sha(prior_root / "gate/receipt.json") == donor["raw_gate_receipt_sha256"]
assert prior["status"] == "FAILED_NOT_ACCEPTED" and prior["source_commit"] == "9bf9337bea9c683d2e00ab07068cf2d24c40edbf"
assert [m["status"] for m in prior["modules"]] == ["PASS_SCOPED", "FAILED_NOT_ACCEPTED"]
residue = old["P196.X07FiveReturnFullGauge.ResidueTimeAncestry"]
assert residue["object_sha256"] == "310afe0669485a5355a46c17da3cfd684c6acf9f875fca6c864957616335a3e0"
assert not (prior_root / "inputs/lean/P196/X07FiveReturnFullGauge/FourReturnIntake.olean").exists()
post = load(A / "input-postcheck.json")
assert post["status"] == "ALL_61_ACCEPTED_INPUTS_AND_NEW_SOURCES_UNCHANGED"
assert post["accepted_module_count"] == 61 and set(post["checked_modules"]) == set(old)
assert not post["native_invocations"] and post["old_dependency_builds"] == post["old_dependency_replays"] == 0
assert not list((A / "inputs/lean").rglob("*.trace"))
assert not list((A / "inputs/lean").rglob("kernel-replay-ok.json"))

base = {"source_commit": COMMIT, "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT,
        "artifact_zip_sha256": ZIP, "artifact_bytes": 36199129,
        "raw_gate_receipt_sha256": sha(A / "gate/receipt.json"),
        "runtime_receipt_sha256": sha(A / "runtime-receipt.json"),
        "manifest_sha256": MANIFEST, "workflow_sha256": WORKFLOW,
        "data_intake_native_invocations": 0, "canonical_gate": False,
        "whole_run_conclusion": "success", "whole_gate_status": "PASS_SCOPED"}
assert len(r["modules"]) == 1
item, target = r["modules"][0], c["targets"][0]
assert item["module"] == MODULE and item == load(A / "gate" / MODULE / "receipt.json")
assert item["status"] == "PASS_SCOPED" and item["same_object_official_replay"]
assert item["imported_complete_type_ascriptions_passed"] and not item["canonical_gate"]
assert item["canonical_kernel_key"] is item["trace_sha256"] is None
assert item["input_context_sha256"] == sha(A / "inputs/input-context.json")
assert item["previous_new_module_objects"] == {}
src = A / "inputs" / target["source_path"]
obj = src.with_suffix(".olean")
assert sha(src) == item["source_sha256"] == target["source_sha256"] == "751fe504640c1360f15471547e16d06549c0e049b10caa71bebb123832398eab"
assert src.stat().st_size == item["source_bytes"] == target["source_bytes"] == 8083
assert sha(obj) == item["object_sha256"] == "ba770924cb9b1ee8b32c8e425897b9cd19e3c9e54d4945712e8d03ffe5f68399"
assert obj.stat().st_size == item["object_bytes"] == 438776
objects = {MODULE: {"object_sha256": sha(obj), "object_bytes": obj.stat().st_size}}
assert len(item["retained_generated_files"]) == 3
for row in item["retained_generated_files"]:
    file = A / "inputs" / row["path"]
    assert row["accepted"] and sha(file) == row["sha256"] and file.stat().st_size == row["bytes"]
assert [s["name"] for s in item["stages"]] == ["compile", "official-replay", "imported-audit"]
for stage in item["stages"]:
    assert stage == load(A / "gate" / MODULE / (stage["name"] + ".json"))
    assert stage["status"] == "PASSED" and stage["returncode"] == 0
    assert stage["process_group_cleanup"] == "KILLED_AND_REAPED" and stage["wall_seconds"] < 1200
    log = A / "gate" / stage["log"]
    assert sha(log) == stage["log_sha256"] and log.stat().st_size == stage["log_bytes"]
assert item["stages"][0]["command"][-1] == "P196/X07FiveReturnFullGauge/FourReturnIntake.lean"
assert item["stages"][1]["command"][-2:] == ["--verbose", MODULE]
assert re.findall(r"(?m)^replaying\s+(\S+)\s*$", (A / "gate" / MODULE / "official-replay.log").read_text()) == [MODULE]
snippet = A / "gate" / MODULE / "ImportedAudit.lean"
assert sha(snippet) == item["audit_sha256"] == target["audit_sha256"]
text = (A / "gate" / MODULE / "imported-audit.log").read_text()
matches = list(re.finditer(r"'([^'\n]+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text))
assert [m.group(1) for m in matches] == item["endpoints"] == target["endpoints"]
axioms = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in matches}
assert len(axioms) == 4 and axioms == item["observed_axioms"] and all(set(a) <= ALLOWED for a in axioms.values())
for suffix in ("after-compile", "after-replay", "after-audit"):
    check = load(A / "gate" / MODULE / (suffix + ".json"))
    assert check["status"] == "EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED"
    assert check["accepted_input_count"] == 61 and check["generated"] == objects
expected_objects = {x["object_path"] for x in c["accepted_imports"]} | {target["source_path"].removesuffix(".lean") + ".olean"}
assert {p.relative_to(A / "inputs").as_posix() for p in (A / "inputs/lean").rglob("*.olean")} == expected_objects
new_row = {"module": MODULE, "source_path": target["source_path"],
    "source_sha256": sha(src), "source_bytes": src.stat().st_size,
    "object_path": target["source_path"].removesuffix(".lean") + ".olean",
    "object_sha256": sha(obj), "object_bytes": obj.stat().st_size,
    "donor_kind": "SEROTINE57_ACCEPTED_STANDALONE", "trace_sha256_provenance": None,
    "canonical_key_provenance": None, "actual_receipt_path": "gate/" + MODULE + "/receipt.json",
    "actual_receipt_sha256": sha(A / "gate" / MODULE / "receipt.json")}
save(B / "receipts" / (MODULE + ".json"), {**base, **item,
     "schema": "p196-actual-new-standalone-module-acceptance-v1",
     "raw_module_receipt_sha256": sha(A / "gate" / MODULE / "receipt.json")})

run, timing = load(B / "run-metadata.json"), load(B / "run-timing.json")
meta = load(B / "terminal-metadata.json")
jobs = meta["jobs"]["jobs"]
assert run["head_sha"] == COMMIT and run["status"] == "completed" and run["conclusion"] == "success"
assert len(jobs) == 1 and jobs[0]["id"] == JOB and jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success"
artifact = meta["artifacts"]["artifacts"][0]
assert artifact["id"] == ARTIFACT and artifact["size_in_bytes"] == 36199129 and artifact["digest"] == "sha256:" + ZIP
assert artifact["workflow_run"]["head_sha"] == COMMIT and artifact["workflow_run"]["id"] == RUN
outcomes = load(A / "job-outcomes.json")
assert outcomes["gate"]["outcome"] == outcomes["postcheck"]["outcome"] == "success"
save(B / "terminal-intake.json", {**base, "status": "EXACT_FOUR_RETURN_STANDALONE_ACCEPTANCE",
    "emitted_file_count": 860, "accepted_input_count": 61, "target_module_count": 1,
    "accepted_new_module_count": 1, "accepted_endpoint_count": 4, "failed_module_count": 0,
    "old61_preserved": True, "prior_donor_files_preserved_outside_LEAN_PATH": 696,
    "accepted_context_count": 62, "new_objects": objects, "observed_axioms": axioms,
    "old_dependency_builds": 0, "old_dependency_replays": 0, "p196_decided": False,
    "new_canonical_keys": None, "new_traces": None,
    "scope": "FourReturnIntake and its four imported endpoints passed strict compile, same-object official replay and imported complete-type/axiom audit. The prior failed attempt remains failed evidence; its accepted Residue object was reused unchanged."})
save(B / "accepted-context.json", {"schema": "p196-standalone-accepted-context-v1",
    "accepted_modules": list(old.values()) + [new_row], "module_count": 62,
    "canonical_gate": False, "old_objects_rebuilt_or_replayed": False,
    "overlap_variant_provenance": c["overlap_variant_provenance"], "whole_run_conclusion": "success",
    "inherited_input_evidence_root": "inputs/evidence/fourreturn1",
    "inherited_input_donor_sha256": sha(packet / "accepted-residue-donor.json")})
save(B / "accepted-fourreturn-donor.json", {**base, "schema": "p196-accepted-four-return-donor-v1",
    "artifact_name": artifact["name"], "files": files, "accepted_modules": list(old.values()) + [new_row],
    "new_module_order": [MODULE], "old61_source_context_sha256": sha(A / "inputs/input-context.json"),
    "accepted_context_sha256": sha(B / "accepted-context.json"), "raw_input_postcheck_sha256": sha(A / "input-postcheck.json"),
    "prior_donor_files_preserved_outside_LEAN_PATH": 696,
    "inherited_input_evidence_root": "inputs/evidence/fourreturn1",
    "inherited_input_donor_sha256": sha(packet / "accepted-residue-donor.json")})
save(B / "execution-cost-observables.json", {"status": "ACTUAL_API_AND_STAGE_OBSERVATIONS",
    "run_id": RUN, "job_id": JOB, "run_duration_ms": timing["run_duration_ms"],
    "billable_api_payload": timing["billable"], "dollar_cost": None,
    "new_proof_stage_wall_seconds": {MODULE: {s["name"]: s["wall_seconds"] for s in item["stages"]}},
    "resource_limits_are_not_measured_usage": True, "local_native_proof_executions": 0})
for name in ("terminal-intake.json", "accepted-context.json", "accepted-fourreturn-donor.json"):
    print(name, sha(B / name))
