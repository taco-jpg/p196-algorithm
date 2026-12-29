from pathlib import Path
import base64, gzip, hashlib, json

ROOT = Path(__file__).resolve().parent
MODULE = "P5AllTime196Exclusion"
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
review_paths = [ROOT / "STATEMENT_REVIEW.md", ROOT / "STATEMENT_REVIEW.json"]
review = {"status": "PENDING", "role": "independent read-only statement review"}
if all(path.exists() for path in review_paths):
    record = json.loads(review_paths[1].read_text())
    assert record["review_status"] == "STATIC_SPECIFICATION_REVIEW_ACCEPTED"
    assert record["specification_problems_found"] == []
    for item in record.get("files", []):
        assert identity(item["path"])["sha256"] == item["sha256"]
    review = {"status": "ACCEPTED", "role": "independent read-only statement review",
              "files": [identity(path) for path in review_paths],
              "record": record}
result = {
    "schema": "p196-local-proof-package-v1",
    "status": "THREEPASS_AND_INDEPENDENT_REVIEW" if review["status"] == "ACCEPTED" else "THREEPASS",
    "publication_ready": review["status"] == "ACCEPTED",
    "module": MODULE, "namespace": NAMESPACE,
    "public_theorems": [NAMESPACE + ".early196_no_prefix_five_four_fifteen",
                        NAMESPACE + ".decimal196_all_time_no_p5"],
    "source": identity(ROOT / (MODULE + ".lean")), "object": object_id,
    "audit": identity(ROOT / "ImportedAudit.lean"),
    "audit_contracts": "Both complete imported theorem types; Prefix expanded; seed196 and unrestricted all-age quantifier explicit",
    "runtime": {"lean": "/tmp/lean-4.19.0-linux/bin/lean",
                "official_checker": "/workspace/scratch/b18db2e8ff6b/work/checker/lean4checker"},
    "providers": stages["compile_v1"]["providers_before"],
    "stages": {tag: identity(ROOT / "logs" / (tag + ".result.json")) for tag in stages},
    "successful_stage_seconds": {tag: stage["wall_seconds"] for tag, stage in stages.items()},
    "failed_attempts": [],
    "object_unchanged_through_replay_and_audit": True,
    "accepted_provider_compilations": 0, "accepted_provider_replays": 0,
    "new_inverse_enumerations": 0, "new_rank_propagations": 0, "finite_orbit_replays": 0,
    "axioms": {"early196_no_prefix_five_four_fifteen": ["propext", "Quot.sound"],
               "decimal196_all_time_no_p5": ["propext", "Classical.choice", "Quot.sound"]},
    "accepted_proof_holes_or_custom_axioms": [], "transport": identity(transport),
    "independent_review": review,
    "coordination": "Root530 owns publication; research_intake owns independent statement review; no separate claim",
    "retained_scope": "Every supplied canonical row of orbit196; t<=4 excludes prefix5415, all t excludes each target5415913/14 of width>=5",
    "P196": "OPEN: these column-sum exclusions do not settle palindrome avoidance",
    "integration": "Only new module compiled, replayed and audited; all eleven accepted provider source/object pairs unchanged"
}
(ROOT / "RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"result": identity(ROOT / "RESULT.json"), "transport": identity(transport),
                  "review_status": review["status"], "providers": len(result["providers"])}, indent=2))
