"""Offline byte-only exercise of the new adapter against actual accepted carriers."""
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import shutil
import types
import zipfile

ROOT = Path("/workspace/scratch/50a84d17bc9c")
PREP = ROOT / "integration/accepted54_recovery"
ORIGIN = ROOT / "evidence/ci51668838721/original"
FIXTURE = Path("/tmp/serotine68-publication54-fixture-v2")
CP = "research/checkpoints/serotine68-k1-parityflip"
CHECKPOINT = "9becd60df979a3f26b9de7aad42f02224b22d2ac"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value


def unzip(path):
    with zipfile.ZipFile(path) as z:
        return {n: z.read(n) for n in z.namelist()}


def main():
    assert not FIXTURE.exists(), "Use a fresh finite fixture directory"
    repo, output = FIXTURE / "repo", FIXTURE / "output"
    repo.mkdir(parents=True); output.mkdir()
    plan = json.loads((PREP / "integration_plan.json").read_bytes())
    index = json.loads((ROOT / "recovery54/source_index.json").read_bytes())
    run_raw = (ORIGIN / "run.json").read_bytes()
    assert sha(run_raw) == plan["carry"]["run_sha256"]
    run = json.loads(run_raw)
    for module in run["source_sha256"]:
        path = "lean/" + module.replace(".", "/") + ".lean"
        row = run["retained_files"][path]
        raw = (ORIGIN / row["artifact_path"]).read_bytes()
        assert len(raw) == row["bytes"] and sha(raw) == row["sha256"] == run["source_sha256"][module]
        target = repo / path; target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(raw)
    indexed = {x["source_path"]: x for x in index["files"]}
    for item in plan["payload"][51:]:
        source = indexed[item["source_path"]]
        local = Path(source["local_path"]) if source["local_path"] else ROOT / "recovery54/parts" / Path(source["source_path"]).name
        raw = local.read_bytes()
        assert len(raw) == item["bytes"] and sha(raw) == item["sha256"]
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == item["git_blob"]
        target = repo / item["path"]; target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists(): assert target.read_bytes() == raw
        target.write_bytes(raw)
    core_raw = (ORIGIN / "accepted-core.zip").read_bytes()
    assert sha(core_raw) == plan["extension"]["archive_sha256"]
    (output / "accepted_products.zip").write_bytes(core_raw)
    core = unzip(ORIGIN / "accepted-core.zip")
    core_report = json.loads(core["original/canonical.json"])
    prior_keys = json.loads(core["recovery.json"])["accepted_module_keys"]
    assert len(prior_keys) == 6
    prior = {"scope": "accepted36", "endpoint_count": 36, "actual_accepted_object_keys": prior_keys}
    gate_path = ROOT / "recovery54/inputs/run_gate.py"
    assert sha(gate_path.read_bytes()) == plan["helpers"]["run_gate.py"]
    gate = load(gate_path, "fixture_original_gate")
    adapter = load(PREP / "carry_acceptance.py", "fixture_carry_adapter")
    assert sha((PREP / "carry_acceptance.py").read_bytes()) == plan["carry"]["adapter_sha256"]
    original_parts_raw = (ROOT / "recovery54/inputs/PARTS.json").read_bytes()
    assert sha(original_parts_raw) == plan["carry"]["dependency_carriers"]["original11"]["parts_sha256"]
    original_parts = json.loads(original_parts_raw)
    original_raw = (ORIGIN / "accepted-dependencies.zip").read_bytes()
    assert sha(original_raw) == original_parts["archive_sha256"]
    git_bytes = {CP + "/carry/inputs/PARTS.json": original_parts_raw}
    offset = 0
    for part in original_parts["parts"]:
        raw = original_raw[offset:offset + part["bytes"]]; offset += part["bytes"]
        assert sha(raw) == part["sha256"]
        git_bytes[part["path"]] = raw
    assert offset == len(original_raw)
    for row in index["files"]:
        if not row["source_path"].startswith(CP + "/carry/recovered32/"): continue
        local = Path(row["local_path"]) if row["local_path"] else ROOT / "recovery54/parts" / Path(row["source_path"]).name
        raw = local.read_bytes()
        assert len(raw) == row["bytes"] and sha(raw) == row["sha256"]
        git_bytes[row["source_path"]] = raw
    def fixture_git(_repo, *args):
        assert len(args) == 2 and args[0] == "show" and args[1].startswith(CHECKPOINT + ":")
        return git_bytes[args[1].split(":", 1)[1]]
    result = adapter.validate(repo, repo, output, plan, gate, core_report, prior, fixture_git, sha)
    assert result["additional_endpoints"] == 18 and result["fresh_main_closure_sources_checked"] == 51
    tests = []
    def expect_failure(label, modified_plan, text):
        try:
            adapter.validate(repo, repo, output, modified_plan, gate, core_report, prior, fixture_git, sha)
        except ValueError as exc:
            assert text in str(exc), str(exc)
            tests.append({"case": label, "status": "rejected", "reason": str(exc)})
        else:
            raise AssertionError("Accepted invalid fixture: " + label)
    for module in ["P196.Foundations.IncomingCarry", "P196.K1Finite.StoredComplementCarries"]:
        target = repo / ("lean/" + module.replace(".", "/") + ".lean")
        original = target.read_bytes(); target.write_bytes(original + b"\n-- fixture-only mismatch\n")
        try: expect_failure("changed-source:" + module, plan, "Fresh main changes the accepted carry import context")
        finally: target.write_bytes(original)
    extra = copy.deepcopy(plan); extra["active_modules"].append("P196.K1Finite.IndependentComplementGlides")
    expect_failure("scope-beyond-frozen54", extra, "exactly seven accepted modules")
    part = repo / Path(plan["carry"]["parts_path"]).parent / "accepted18.zip.part000"
    original = part.read_bytes(); part.write_bytes(bytes([original[0] ^ 1]) + original[1:])
    try: expect_failure("changed-accepted-product-part", plan, "Actual evidence hash differs")
    finally: part.write_bytes(original)
    review = {"schema": "r68-publication54-offline-adapter-fixture-v1", "status": "passed",
        "adapter_sha256": sha((PREP / "carry_acceptance.py").read_bytes()),
        "plan_sha256": sha((PREP / "integration_plan.json").read_bytes()),
        "actual_carry_source": run["source_commit"], "actual_carry_run_receipt_sha256": sha(run_raw),
        "positive_result": result, "negative_cases": tests,
        "git_reader_fixture": "Exact manifest-bound archived bytes, including all original33 and recovered19 parts. No remote read was performed; the publication adapter uses actual immutable Git show.",
        "prior36_input": "Actual six-module recovery carrier result. Unchanged legacy16+20 validation is preserved separately; no new legacy proof acceptance is asserted by this fixture.",
        "native_proof_commands": 0, "network_calls": 0, "remote_mutations": 0,
        "main_maintenance_gates_run": False}
    (PREP / "fixture_review.json").write_text(json.dumps(review, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "passed", "additional_endpoints": 18, "dependency_modules": 49,
                     "source_closure": 51, "negative_cases": len(tests),
                     "review_sha256": sha((PREP / "fixture_review.json").read_bytes())}))


if __name__ == "__main__":
    main()
