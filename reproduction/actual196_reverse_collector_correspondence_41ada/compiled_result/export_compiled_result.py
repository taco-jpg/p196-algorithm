#!/usr/bin/env python3
"""Preserve the genuine new object and original compile records; no proof calls."""
from pathlib import Path
import base64, gzip, hashlib, json

R = Path(__file__).resolve().parent
W = R.parent
S = "1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c"
O = "053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137"
C = "c19a1c8000ce0080de8d78cc771b62b563b673b96f572417715d31a8cc6a9a0e"
M = "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse"

def sha(b):
    return hashlib.sha256(b).hexdigest()

def desc(b):
    return {"bytes": len(b), "sha256": sha(b), "git_blob":
        hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}

def enc(x):
    return (json.dumps(x, indent=2, sort_keys=True) + "\n").encode()

def main():
    out = R / "compiled_export"
    if out.exists():
        raise RuntimeError("Preserve the first genuine compiled export")
    a = R / "compile_history/ProfileCollectorReverse/attempt_0002"
    receipt = (a / "receipt.json").read_bytes()
    r = json.loads(receipt)
    assert sha(receipt) == C and r["module"] == M
    assert r["status"] == "COMPILER_SUCCESS" and r["returncode"] == 0
    assert r["source_sha256"] == S and r["object_sha256"] == O and r["object_bytes"] == 136856
    assert r["protected_inputs_unchanged"] is True and r["protected_inputs_before"] == r["protected_inputs_after"]
    assert r["official_replay"] is False and r["old_import_build"] is False
    obj = (a / "module.olean").read_bytes()
    assert len(obj) == 136856 and obj[:5] == b"olean" and sha(obj) == O
    installed = W / "anchored_successor_normalization/native/lean" / (M.replace(".", "/") + ".olean")
    assert installed.is_file() and not installed.is_symlink() and installed.read_bytes() == obj
    source = (a / "source.lean.snapshot").read_bytes()
    assert sha(source) == S and installed.with_suffix(".lean").read_bytes() == source
    log = (a / "compiler.log").read_bytes()
    assert sha(log) == r["compiler_log_sha256"] == "7a97eca2c35b44cc63a23647ee4a13ab1f41fce2a330374617c936d4719116ff"
    first = R / "compile_history/ProfileCollectorReverse/attempt_0001/started.json"
    first_raw = first.read_bytes()
    assert sha(first_raw) == "9fbf536145c1aa8cf86ec8150850c7a6eac512d38d5d486fe6c4fac433822785"
    compressed = gzip.compress(obj, mtime=0)
    transport = base64.b64encode(compressed) + b"\n"
    assert gzip.decompress(base64.b64decode(transport)) == obj
    files = {"source.lean.txt": source, "source.lean.snapshot": source,
        "module.olean.gz.b64": transport, "receipt.json": receipt,
        "compiler.log": log, "started.json": (a / "started.json").read_bytes(),
        "mirrors.json": (a / "mirrors.json").read_bytes(),
        "history/attempt_0001_started.json": first_raw,
        "history/attempt_0002_authorization_and_session.json":
            (R / "recovery/attempt2_authorization_and_session.json").read_bytes(),
        "endpoint_plan.json": (R / "harness/endpoint_plan.json").read_bytes(),
        "import_inventory.json": (R / "harness/import_inventory.json").read_bytes(),
        "execution_inputs.json": (R / "harness/execution_inputs.json").read_bytes(),
        "compile_new_module.py": (R / "harness/compile_new_module.py").read_bytes(),
        "independent_compile_review.json": (R / "harness/root_compile_boundary_review.json").read_bytes(),
        "independent_source_review.json":
            (W / "post_v13_defect_delta/peer_reviews/profile_collector_reverse_source_review.json").read_bytes(),
        "export_compiled_result.py": Path(__file__).read_bytes()}
    manifest = {"schema": "p196-profile-collector-reverse-compiled-export-v1",
        "status": "STRICT_COMPILE_PASS_FIRST_OFFICIAL_REPLAY_PENDING",
        "module": M, "module_count": 1, "endpoint_count": 4,
        "source_sha256": S, "object_sha256": O, "object_bytes": len(obj),
        "compile_receipt_sha256": C, "compile_attempt": "attempt_0002",
        "prior_attempt_effective_status": "UNKNOWN_EXECUTOR_DISCONNECTED",
        "prior_attempt_started_bytes_preserved": True,
        "source_packet_commit": "c14a9bd56cf644725d5e1111128a1954805b9fd9",
        "reviewed_compile_packet_commit": "d184864cdb544ac7b4105037fadad7a5dcdcc0a3",
        "recovery_evidence_commit": "e1fb524f94b3f4d1fd9097202d1073c0ef569520",
        "object_transport": {"path": "module.olean.gz.b64", **desc(transport),
            "encoding": "gzip-mtime0-base64", "gzip_bytes": len(compressed),
            "gzip_sha256": sha(compressed), "decoded_bytes": len(obj), "decoded_sha256": O},
        "files": {k: desc(b) for k, b in sorted(files.items())},
        "accepted_dependency_modules": 77, "prospective_complete_closure": 78,
        "protected_file_count": len(r["protected_inputs_before"]),
        "wall_seconds": r["wall_seconds"], "max_rss_kib": r["max_rss_kib"],
        "official_replays_started": 0, "accepted_dependency_compiles": 0,
        "accepted_dependency_replays": 0, "export_Lean_calls": 0,
        "export_checker_calls": 0, "native_queries": 0}
    files["manifest.json"] = enc(manifest)
    for name, b in files.items():
        p = out / name
        p.parent.mkdir(parents=True, exist_ok=True)
        with p.open("xb") as f:
            f.write(b)
        assert p.read_bytes() == b
    readback = {"schema": "p196-profile-collector-reverse-compiled-readback-v1",
        "status": "PASS_GENUINE_COMPILED_BYTES_OFFICIAL_REPLAY_PENDING",
        "files": {k: desc(b) for k, b in sorted(files.items())},
        "file_count": len(files), "total_bytes": sum(map(len, files.values())),
        "source_sha256": S, "object_sha256": O, "compile_receipt_sha256": C,
        "first_official_replay_pending": True, "export_proof_calls": 0}
    (R / "strict_compile_readback.json").write_bytes(enc(readback))
    print(json.dumps({"status": readback["status"], "files": len(files),
        "bytes": readback["total_bytes"], "manifest_sha256": sha(files["manifest.json"]),
        "readback_sha256": sha(enc(readback)), "object_sha256": O}, sort_keys=True))

if __name__ == "__main__":
    main()
