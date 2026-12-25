#!/usr/bin/env python3
"""Copy-only one-time validation of new, individually accepted object bytes."""
import base64, hashlib, json, os, pathlib, sys, zlib
from datetime import datetime, timezone
p = pathlib.Path(sys.argv[1]).resolve()
root = p.parent
spec = json.loads(p.read_text())
limit = spec["object_limit_bytes"]
assert 0 < limit <= 32 * 1024 * 1024
def sha(b): return hashlib.sha256(b).hexdigest()
def write_new(path, raw):
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
def jbytes(v): return (json.dumps(v, indent=2, sort_keys=True) + "\n").encode()
intent = {
    "schema": "p196.negative-cohort-object-decode-intent.v1",
    "cohort": spec["cohort"],
    "source_commit": spec["source_commit"],
    "receipt_commit": spec["receipt_commit"],
    "run_id": spec["run_id"],
    "original_master_sha256": spec["original_master_sha256"],
    "publication_manifest": spec["publication_manifest"],
    "input_sha256": sha(p.read_bytes()),
    "status": "CONSUMED_BEFORE_FIRST_OBJECT",
    "decoder_invocations": 1,
    "objects": {n: {k: s[k] for k in ("source_sha256", "object_sha256", "object_bytes", "encoded_blob", "base64_sha256", "base64_bytes")} for n,s in spec["objects"].items()},
    "started_utc": datetime.now(timezone.utc).isoformat(),
    "compiler_calls": 0,
    "checker_calls": 0,
    "old_objects_decoded": 0
}
write_new(root / "DECODE_INTENT.json", jbytes(intent))
out = root / "decoded"
out.mkdir()
rows = {}
try:
    for name, s in spec["objects"].items():
        assert s["module"] == name
        assert s["kind"] == "new_target_already_verified"
        assert s["encoding"] == "gzip-mtime0-base64-lines"
        assert s["selector"] == ["targets", name]
        assert s["roundtrip_sha256"] == s["object_sha256"]
        assert s["roundtrip_bytes"] == s["object_bytes"]
        assert 0 < s["object_bytes"] <= limit
        encoded = s["encoded_content"].encode("ascii")
        assert len(encoded) == s["base64_bytes"] and sha(encoded) == s["base64_sha256"]
        lines = encoded.splitlines(keepends=True)
        assert lines and all(x.endswith(b"\n") and len(x) <= 65537 for x in lines)
        compressed = b"".join(base64.b64decode(x[:-1], validate=True) for x in lines)
        assert len(compressed) == s["gzip_bytes"] and sha(compressed) == s["gzip_sha256"]
        assert compressed[:3] == b"\x1f\x8b\x08" and compressed[4:8] == b"\x00" * 4
        dec = zlib.decompressobj(16 + zlib.MAX_WBITS)
        obj = dec.decompress(compressed, limit + 1)
        assert dec.eof and not dec.unconsumed_tail and not dec.unused_data
        assert len(obj) == s["object_bytes"] and sha(obj) == s["object_sha256"]
        source = s["source_content"].encode("utf-8")
        assert len(source) == s["source_bytes"] and sha(source) == s["source_sha256"]
        target = out / (name + ".olean")
        source_path = out / (name + ".lean")
        write_new(target, obj)
        write_new(source_path, source)
        assert sha(target.read_bytes()) == s["object_sha256"]
        assert sha(source_path.read_bytes()) == s["source_sha256"]
        rows[name] = {
            "status": "EXACT_ACCEPTED_OBJECT_BYTES_DECODED_ONCE",
            "object_path": str(target),
            "source_path": str(source_path),
            "source_sha256": s["source_sha256"],
            "source_bytes": len(source),
            "object_sha256": sha(obj),
            "object_bytes": len(obj),
            "encoded_blob": s["encoded_blob"],
            "encoded_sha256": sha(encoded),
            "encoded_bytes": len(encoded),
            "gzip_sha256": sha(compressed),
            "gzip_bytes": len(compressed),
            "decoder_invocations": 1,
            "compiler_calls": 0,
            "checker_calls": 0
        }
        write_new(root / (name + ".bytes.json"), jbytes(rows[name]))
    result = {**intent, "status": "ALL_SELECTED_NEW_OBJECT_BYTES_PASS",
              "objects": rows, "completed_utc": datetime.now(timezone.utc).isoformat()}
    write_new(root / "OBJECT_BYTES.json", jbytes(result))
    print(json.dumps(result), flush=True)
except BaseException as e:
    result = {**intent, "status": "DECODE_FAILED_DO_NOT_RETRY_AUTOMATICALLY",
              "completed_objects": rows, "error_type": type(e).__name__,
              "error": str(e), "completed_utc": datetime.now(timezone.utc).isoformat()}
    write_new(root / "DECODE_FAILURE.json", jbytes(result))
    raise
