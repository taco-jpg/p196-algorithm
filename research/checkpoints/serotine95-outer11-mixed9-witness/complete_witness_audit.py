#!/usr/bin/env python3
"""Complete only the imported audit of the exact original canonical witness proof."""
from pathlib import Path
import json, shutil, sys, tarfile
import prepare_witness_gate as prior

ROOT, PACKET, TEMP, EVIDENCE = prior.ROOT, prior.PACKET, prior.TEMP, prior.EVIDENCE
PROOF_COMMIT = "76d3e26ec5aded5791cd79e953632c575a86409b"
PROOF_RUN, PROOF_JOB = 51671024144, 159723152803
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenMixedNineWitness"
SOURCE = Path("lean/P196/Actual196NongrowthAdjacency/OuterElevenMixedNineWitness.lean")
KEY = "060da798c251a138b46e54d58735ae3bdbc1484d135292eda298ec1cc2089f8e"
SOURCE_SHA = "d3e6b3595c901edc21d9e5f76b94a3d2b99485896f6f63befba751be7b479645"
REPORT_SHA = "3f123c7d3c4e1e786467d103a8c522414892ae51c95d0a7aae58514cdca1e212"
AUDIT_SHA = "9052ff32b3df87aae9f21c92e2f65c2ae26451361159f9f9b51434c334af456f"
ARCHIVE_SHA = "587b4a1bfec8c689124576affc55cd4479678111d1d5860beb77bd31ab892894"
ARCHIVE_BYTES = 746422
ARCHIVE = PACKET / "canonical-proof-51671024144.tar.gz"
sha, digest, git, record = prior.sha, prior.digest, prior.git, prior.record

def proof_report():
    path = TEMP / "r95-witness-verification.json"
    assert digest(path) == REPORT_SHA
    result = json.loads(path.read_text())
    assert result["status"] == "passed"
    assert result["source_commit"] == PROOF_COMMIT
    assert result["toolchain"] == prior.TOOLCHAIN
    assert result["mode"] == "changed" and result["base"] == prior.BASE
    assert result["requested_build_modules"] == [MODULE]
    assert result["requested_audit_projects"] == [prior.PROJECT]
    assert result["source_modules_sha256"][MODULE] == SOURCE_SHA
    assert result["phases"]["build"]["status"] == "passed"
    assert result["phases"]["build"]["returncode"] == 0
    replay = result["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and replay["module_count"] == 1
    assert replay["requested_replay_count"] == 1 and replay["incomplete_count"] == 0
    assert replay["errors"] == [] and replay["accepted_module_keys"][MODULE] == KEY
    names = json.loads((ROOT / prior.REGISTRY).read_text())[prior.PROJECT]["endpoints"]
    ax = result["endpoint_audits"][prior.PROJECT]
    assert ax["requested"] == names and len(names) == 7
    assert set(ax["observed_axioms"]) == set(names)
    assert all(set(v) <= {"propext", "Classical.choice", "Quot.sound"}
               for v in ax["observed_axioms"].values())
    assert digest(ROOT / "tools/verify.py") == result["verification_script_sha256"]
    return result, names, ax

def restore():
    prior.restore()
    assert ARCHIVE.is_file() and ARCHIVE.stat().st_size == ARCHIVE_BYTES
    assert digest(ARCHIVE) == ARCHIVE_SHA
    bodies = {}
    with tarfile.open(ARCHIVE, "r:gz") as tar:
        members = tar.getmembers()
        assert len(members) == 51 and len({m.name for m in members}) == 51
        for member in members:
            assert member.isfile()
            assert not Path(member.name).is_absolute() and ".." not in Path(member.name).parts
            fp = tar.extractfile(member)
            assert fp is not None
            bodies[member.name] = fp.read()
    binding = json.loads(bodies["artifact-bindings.json"])
    assert binding["head"] == PROOF_COMMIT and binding["base"] == prior.BASE
    assert len(binding["files"]) == 50
    assert set(bodies) == set(binding["files"]) | {"artifact-bindings.json"}
    for name, pin in binding["files"].items():
        assert sha(bodies[name]) == pin, name
    assert sha(bodies[str(SOURCE)]) == SOURCE_SHA
    assert (ROOT / SOURCE).read_bytes() == bodies[str(SOURCE)]
    assert (PACKET / "sources/OuterElevenMixedNineWitness.lean.txt").read_bytes() == bodies[str(SOURCE)]
    for name in ["prepare_witness_gate.py", "capture_witness_verifier.py"]:
        assert (PACKET / name).read_bytes() == bodies[name]
    assert json.loads(bodies["imported-audit.json"])["returncode"] == 1
    assert "accepted-target.json" not in bodies
    old = json.loads((EVIDENCE / "accepted-imports.json").read_text())
    files = dict(old["files"])
    files[str(SOURCE)] = {"bytes": len(bodies[str(SOURCE)]), "sha256": SOURCE_SHA}
    rels = []
    for suffix in [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"]:
        rels.append(Path("lean/.lake/build/lib/lean") /
                    Path(*MODULE.split(".")).with_suffix(suffix))
    for suffix in [".c", ".c.hash"]:
        rels.append(Path("lean/.lake/build/ir") /
                    Path(*MODULE.split(".")).with_suffix(suffix))
    for rel in rels:
        data = bodies[str(rel)]
        target = ROOT / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        files[str(rel)] = {"bytes": len(data), "sha256": sha(data)}
    obj, trace = ROOT / rels[0], ROOT / rels[4]
    assert sha(prior.TOOLCHAIN.encode() + obj.read_bytes() + trace.read_bytes()) == KEY
    ledger = ROOT / "lean/.lake/kernel-replay-ok.json"
    original92_ledger = bodies["original92/actual-kernel-replay-ok.json"]
    canonical_ledger = bodies["original-replay-ledger.json"]
    assert original92_ledger == ledger.read_bytes()
    assert json.loads(original92_ledger) == {prior.F9: prior.IMPORT_KEYS[prior.F9]}
    assert json.loads(canonical_ledger) == {prior.F9: prior.IMPORT_KEYS[prior.F9], MODULE: KEY}
    assert sha(original92_ledger) == "b2f3bf6a3a48d9f00bc5d783cc8b966ac3ccad65f7a384a9d81942cea8c67a00"
    assert sha(canonical_ledger) == "c6b4a0e4f9b16daf3186791cef519b19471d596fdf7514b730f8265c23598bf2"
    ledger.write_bytes(canonical_ledger)
    original = EVIDENCE / "original-canonical-proof"
    original.mkdir(exist_ok=True)
    for name in ["artifact-bindings.json", "preflight.json", "imported-audit.json",
                 "imported-audit.stdout.log", "imported-audit.stderr.log",
                 "ImportedAudit.lean.txt", "original-replay-ledger.json"]:
        (original / name).write_bytes(bodies[name])
    for name, data in bodies.items():
        if name.startswith("raw-native-logs/"):
            target = original / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    for name in ["r95-witness-verification.json", "r95-witness-verification.log"]:
        (TEMP / name).write_bytes(bodies[name])
    shutil.copyfile(ARCHIVE, EVIDENCE / "original-canonical-proof.tar.gz")
    proof_report()
    assert len(files) == 32
    for rel, pin in files.items():
        assert (ROOT / rel).stat().st_size == pin["bytes"]
        assert digest(ROOT / rel) == pin["sha256"]
    record("reused-canonical-proof.json", {
        "status": "ORIGINAL_CANONICAL_PASS_RESTORED",
        "original_source_commit": PROOF_COMMIT, "original_run_id": PROOF_RUN,
        "original_job_id": PROOF_JOB, "original_archive_sha256": ARCHIVE_SHA,
        "original_report_sha256": REPORT_SHA, "actual_replay_key": KEY,
        "audit_completion_commit": git("rev-parse", "HEAD").decode().strip(),
        "new_target_compilations": 0, "new_target_replays": 0,
        "ledger_synthesized": False, "target_key_in_original_ledger": True,
        "runtime_ledger_restored_verbatim_from": "original-replay-ledger.json",
        "original92_ledger_sha256": sha(original92_ledger),
        "ledger_sha256": digest(ledger), "files": files})
    print("R95_WITNESS_REUSED_CANONICAL_PROOF " + KEY)

def audit():
    assert digest(PACKET / "sources/ImportedAudit.lean.txt") == AUDIT_SHA
    prior.audit()

def post():
    prior.preflight()
    old = json.loads((EVIDENCE / "reused-canonical-proof.json").read_text())
    for rel, pin in old["files"].items():
        assert (ROOT / rel).stat().st_size == pin["bytes"]
        assert digest(ROOT / rel) == pin["sha256"], rel
    assert digest(ROOT / "lean/.lake/kernel-replay-ok.json") == old["ledger_sha256"]
    actual, names, ax = proof_report()
    audit_receipt = json.loads((EVIDENCE / "imported-audit.json").read_text())
    assert audit_receipt["returncode"] == 0 and audit_receipt["source_sha256"] == AUDIT_SHA
    obj = ROOT / "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/OuterElevenMixedNineWitness.olean"
    trace = obj.with_suffix(".trace")
    assert sha(prior.TOOLCHAIN.encode() + obj.read_bytes() + trace.read_bytes()) == KEY
    completion = git("rev-parse", "HEAD").decode().strip()
    record("accepted-target.json", {
        "status": "PASS", "source_commit": PROOF_COMMIT,
        "completion_audit_commit": completion, "original_run_id": PROOF_RUN,
        "original_job_id": PROOF_JOB,
        "bindings": {MODULE: {
            "source_sha256": digest(ROOT / SOURCE), "object_sha256": digest(obj),
            "trace_sha256": digest(trace), "actual_replay_key": KEY}},
        "endpoints": names, "observed_axioms": ax["observed_axioms"],
        "canonical_report_sha256": REPORT_SHA, "imported_audit_sha256": AUDIT_SHA,
        "explicit_imported_types": 9, "old_dependency_credit": 0,
        "new_target_compilations": 0, "new_target_replays": 0,
        "original_target_compilations": 1, "original_target_replays": 1,
        "unchanged_source_and_companion_files": 32,
        "original_archive_sha256": ARCHIVE_SHA, "ledger_synthesized": False})
    print("R95_WITNESS_ACCEPTED " + (EVIDENCE / "accepted-target.json").read_text())

def collect():
    shutil.copyfile(PACKET / "complete_witness_audit.py", EVIDENCE / "complete_witness_audit.py")
    prior.collect()

if __name__ == "__main__":
    globals()[sys.argv[1]]()
