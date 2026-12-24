"""Preserve one exact GitHub gate artifact and failed-run receipt; no compiler."""
import hashlib, json, stat, sys, urllib.request, zipfile
from pathlib import Path, PurePosixPath

def digest(data):
    return hashlib.sha256(data).hexdigest()

m = json.load(sys.stdin)
root = Path(m["destination"])
root.mkdir(parents=True, exist_ok=True)
try:
    archive = urllib.request.urlopen(m["download_url"], timeout=120).read()
except Exception as exc:
    print(json.dumps({"download_error_type": type(exc).__name__}))
    sys.exit(2)
assert digest(archive) == m["artifact_sha256"], "artifact digest mismatch"
zip_name = "Direct196Overflow_" + m["short"] + "_full.zip"
(root / zip_name).write_bytes(archive)
report_name = None
for_archive = {}
with zipfile.ZipFile(root / zip_name) as z:
    for info in z.infolist():
        rel = PurePosixPath(info.filename)
        assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in info.filename
        assert not stat.S_ISLNK(info.external_attr >> 16)
        if info.is_dir():
            continue
        data = z.read(info)
        path = root.joinpath(*rel.parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        for_archive[info.filename] = {"bytes": len(data), "sha256": digest(data)}
        if info.filename.endswith(".json"):
            assert report_name is None, "ambiguous report"
            report_name = info.filename
            report = json.loads(data)
assert report_name and report["source_commit"] == m["source_commit"]
assert report["status"] == "failed", "unexpected status"
log_name = "workflow_job" + str(m["job_id"]) + ".log"
(root / log_name).write_bytes(m["log"].encode("utf-8"))
(root / "direct196-e764-research.yml").write_bytes(m["workflow"].encode("utf-8"))
(root / "Direct196Overflow.registry.json").write_bytes(m["registry_text"].encode("utf-8"))
matched = {}
for module, source in m["sources"].items():
    data = source.encode("utf-8")
    h = digest(data)
    assert h == report["source_modules_sha256"][module], ("source mismatch", module)
    path = root / "inputs" / (module.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    matched[module] = {"sha256": h, "bytes": len(data)}
registry = json.loads(m["registry_text"])["Direct196Overflow"]
files = {}
for name in [zip_name, report_name, log_name, "direct196-e764-research.yml"]:
    data = (root / name).read_bytes()
    files[name] = {"bytes": len(data), "sha256": digest(data)}
receipt = {
    "schema": "direct196-evidence-v1",
    "status": "FAILED_UNACCEPTED",
    "repository": "taco-jpg/p196-algorithm",
    "source_commit": report["source_commit"],
    "baseline": report["base"],
    "branch": "research/direct196-overflow-e764",
    "run_id": m["run_id"], "job_id": m["job_id"],
    "run_attempt": 1, "artifact_id": m["artifact_id"],
    "artifact_digest_verified": True,
    "files": files,
    "requested_modules": report["requested_build_modules"],
    "requested_module_count": len(report["requested_build_modules"]),
    "requested_endpoints": registry["endpoints"],
    "requested_endpoint_count": len(registry["endpoints"]),
    "matched_pinned_sources": matched,
    "report_status": report["status"],
    "reported_phase_status": {
        k: {x:y for x,y in v.items() if not isinstance(y,(dict,list)) and len(str(y)) < 500}
        for k,v in report["phases"].items()
    },
    "source_tree_sha256_reported": report["source_tree_sha256"],
    "registry_sha256_reported": report["registry_sha256"],
    "verification_script_sha256_reported": report["verification_script_sha256"],
    "verification_support_sha256_reported": report["verification_support_sha256"],
    "toolchain": report["toolchain"],
    "compiler_version": report["compiler_version"],
    "genuine_errors": m["errors"],
    "partial_build_observation": m["partial_build_observation"],
    "official_kernel_replay": {
        "status": "not_reached", "fresh_replays_observed": 0,
        "cached_replays_observed": 0, "binary_key_recomputation": False
    },
    "standalone_axiom_audit": "not_reached; complete compile diagnostics retained",
    "limitations": [
        "No module-group PASS is inferred from this failed run.",
        "The original artifact contains the full verifier JSON but no binary object cache.",
        "No local build, replay, rerun, ref mutation, or binary-key recomputation was performed.",
        "Requested source byte hashes were matched; the repository-wide digest is retained as reported."
    ]
}
receipt_path = root / ("Direct196Overflow_" + m["short"] + "_receipt.json")
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"receipt": str(receipt_path), "files": files,
                  "requested_modules": receipt["requested_module_count"],
                  "requested_endpoints": receipt["requested_endpoint_count"],
                  "status": receipt["status"]}, indent=2))
