from pathlib import Path
import base64, gzip, hashlib, json

ROOT = Path(__file__).resolve().parent
WORK = Path("/workspace/scratch/2636d75f0462")
MODULE = "TenNineElevenPrefixExclusion"
NAMESPACE = "P196.Direct196Nongrowth." + MODULE

def identity(path):
    path = Path(path)
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

stages = {tag: json.loads((ROOT / "logs" / (tag + ".result.json")).read_text())
          for tag in ["compile_v1", "replay_v1", "audit_v1"]}
assert all(stage["exit_code"] == 0 for stage in stages.values())
assert all(stage["providers_unchanged"] for stage in stages.values())
assert all(stage["providers_before"] == stages["compile_v1"]["providers_before"]
           for stage in stages.values())
assert all(stage["source"] == stages["compile_v1"]["source"] for stage in stages.values())
object_id = stages["compile_v1"]["object_after"]
assert stages["replay_v1"]["object_before"] == stages["replay_v1"]["object_after"] == object_id
assert stages["audit_v1"]["object_before"] == stages["audit_v1"]["object_after"] == object_id
assert identity(ROOT / (MODULE + ".lean")) == stages["compile_v1"]["source"]
assert identity(ROOT / "objects" / (MODULE + ".olean")) == object_id
for provider in stages["compile_v1"]["providers_before"]:
    assert identity(provider["source"]["path"]) == provider["source"]
    assert identity(provider["object"]["path"]) == provider["object"]

transport = ROOT / "transport" / (MODULE + ".olean.gz.b64")
transport.parent.mkdir(exist_ok=True)
object_data = Path(object_id["path"]).read_bytes()
transport.write_bytes(base64.encodebytes(gzip.compress(object_data, mtime=0)))
assert gzip.decompress(base64.decodebytes(transport.read_bytes())) == object_data

def review_record(folder):
    paths = [folder / "STATEMENT_REVIEW.md", folder / "STATEMENT_REVIEW.json"]
    if not all(path.exists() for path in paths):
        return {"status": "PENDING", "directory": str(folder)}
    record = json.loads(paths[1].read_text())
    status = record.get("review_status", record.get("status"))
    assert status in ["STATIC_SPECIFICATION_REVIEW_ACCEPTED", "ACCEPTED"]
    assert record.get("specification_problems_found", record.get("findings", [])) == []
    for item in record.get("files", []):
        assert identity(item["path"])["sha256"] == item["sha256"]
    defaults = {"source": folder / (MODULE + ".lean"),
                "audit": folder / "ImportedAudit.lean",
                "report": folder / "STATEMENT_REVIEW.md",
                "review": folder / "STATEMENT_REVIEW.md",
                "readme": folder / "README.md"}
    for key, default in defaults.items():
        if key in record:
            item = record[key]
            assert identity(item.get("path", default))["sha256"] == item["sha256"]
    return {"status": "ACCEPTED", "files": [identity(path) for path in paths],
            "record": record}

review = review_record(ROOT)
raw_review = review_record(WORK / "o10911_prefix")
ready = review["status"] == raw_review["status"] == "ACCEPTED"
result = {
    "schema": "p196-local-proof-package-v1",
    "status": "THREEPASS_AND_INDEPENDENT_REVIEWS" if ready else "THREEPASS_PENDING_STATEMENT_REVIEWS",
    "publication_ready": ready, "module": MODULE, "namespace": NAMESPACE,
    "public_theorems": [NAMESPACE + ".canonical_ten_nine_eleven_parents",
                        NAMESPACE + ".numeric_after_six_no_ten_nine_eleven",
                        NAMESPACE + ".decimal196_all_time_no_ten_nine_eleven"],
    "source": identity(ROOT / (MODULE + ".lean")), "object": object_id,
    "audit": identity(ROOT / "ImportedAudit.lean"),
    "audit_contracts": "All three complete imported types, both Prefix predicates expanded; SAME supplied adjacent rows, terminal carry, equal widths, every normalized column, six correlated fringe carries, general positive-seed age6 and unrestricted literal196 all-age exclusions",
    "runtime": {"lean": "/tmp/lean-4.19.0-linux/bin/lean",
                "official_checker": "/workspace/scratch/b18db2e8ff6b/work/checker/lean4checker",
                "LEAN_NUM_THREADS": "1"},
    "provider_intake": identity(ROOT / "PROVIDER_INTAKE.json"),
    "readme": identity(ROOT / "README.md"),
    "packaging_schema_note": identity(ROOT / "logs/package_review_schema_note.json"),
    "providers": stages["compile_v1"]["providers_before"],
    "stages": {tag: identity(ROOT / "logs" / (tag + ".result.json")) for tag in stages},
    "successful_stage_seconds": {tag: stage["wall_seconds"] for tag, stage in stages.items()},
    "failed_attempts": [], "object_unchanged_through_replay_and_audit": True,
    "accepted_provider_compilations": 0, "accepted_provider_replays": 0,
    "new_inverse_enumerations": 0, "new_rank_propagations": 0, "finite_orbit_replays": 0,
    "old_O2_five_column_classifier_imported": False,
    "axioms": ["propext", "Classical.choice", "Quot.sound"],
    "accepted_proof_holes_or_custom_axioms": [], "transport": identity(transport),
    "independent_review": review, "raw_provider_review": raw_review,
    "coordination": "Root530 claim Serotine15253; root owns independent consumer review and publication, lean_environment owns raw inverse, research_intake handles research docs",
    "retained_scope": "Complete prefix[10,9,11], no fourth/fifth-column premises; every supplied canonical target after age6 for any positive seed, or at every age for literal196",
    "P196": "OPEN: excluding this entire prefix does not prove palindrome avoidance",
    "integration": "Only this new consumer compiled, replayed and audited; all seventeen accepted provider source/object pairs unchanged; sparse /tmp workdir has workspace symlink"
}
(ROOT / "RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"result": identity(ROOT / "RESULT.json"), "transport": identity(transport),
                  "publication_ready": ready, "providers": len(result["providers"])}, indent=2))
