import base64, gzip, hashlib, json, pathlib, struct, zlib
root = pathlib.Path("/workspace/scratch/d13daec297ef/eleven_ninth_literal_gate/intake_51687810566")
bundle = json.loads((root / "RAW_BUNDLE.json").read_text())
records = bundle["records"]
def digest(data):
    return hashlib.sha256(data).hexdigest()
def write_exact(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)
for name, rec in records.items():
    relative = pathlib.PurePosixPath(name)
    assert not relative.is_absolute() and ".." not in relative.parts
    data = rec["body"].encode("utf-8")
    assert digest(data) == rec["sha256"] and len(data) == rec["bytes"], name
    write_exact(root / "raw" / name, data)
module = "P196.UniformSixRelaxationProbe.ElevenNinthProductCycle"
side = records["accepted-objects/objects/" + module + ".json"]["data"]
source_rec = records["accepted-objects/objects/" + module + ".lean"]
encoded_rec = records["accepted-objects/objects/" + module + ".olean.gz.b64"]
encoded = encoded_rec["body"].encode("ascii")
assert len(encoded) == side["base64_bytes"] and digest(encoded) == side["base64_sha256"]
compact = b"".join(encoded.split())
compressed = base64.b64decode(compact, validate=True)
assert base64.b64encode(compressed) == compact
assert len(compressed) == side["gzip_bytes"] and digest(compressed) == side["gzip_sha256"]
assert compressed[:3] == b"\x1f\x8b\x08" and struct.unpack("<I", compressed[4:8])[0] == 0
dec = zlib.decompressobj(16 + zlib.MAX_WBITS)
object_bytes = dec.decompress(compressed, 32 * 1024 * 1024 + 1)
assert dec.eof and not dec.unused_data and not dec.unconsumed_tail
assert len(object_bytes) <= 32 * 1024 * 1024
assert len(object_bytes) == side["object_bytes"] == side["roundtrip_bytes"] == 714008
assert digest(object_bytes) == side["object_sha256"] == side["roundtrip_sha256"]
source_bytes = source_rec["body"].encode("utf-8")
assert len(source_bytes) == side["source_bytes"] == 10602
assert digest(source_bytes) == side["source_sha256"]
relative = pathlib.Path(*module.split("."))
source_path = root / "sources" / relative.with_suffix(".lean")
object_path = root / "lib" / relative.with_suffix(".olean")
write_exact(source_path, source_bytes)
write_exact(object_path, object_bytes)
assert digest(source_path.read_bytes()) == side["source_sha256"]
assert digest(object_path.read_bytes()) == side["object_sha256"]
receipt = {
    "schema": "p196.original-published-object-byte-intake.v1",
    "status": "EXACT_ORIGINAL_PUBLISHED_SOURCE_AND_OBJECT_REHASHED",
    "module": module,
    "source_commit": bundle["source_commit"],
    "receipt_commit": bundle["receipt_commit"],
    "run_id": bundle["run_id"],
    "original_master_sha256": records["strict-object-verification.json"]["sha256"],
    "original_target_sha256": records["target-0.json"]["sha256"],
    "publication_manifest_blob": records["accepted-objects/manifest.json"]["blob"],
    "publication_manifest_sha256": records["accepted-objects/manifest.json"]["sha256"],
    "sidecar_blob": records["accepted-objects/objects/" + module + ".json"]["blob"],
    "sidecar_sha256": records["accepted-objects/objects/" + module + ".json"]["sha256"],
    "encoded_object_blob": encoded_rec["blob"],
    "encoded_object_sha256": digest(encoded),
    "encoded_object_bytes": len(encoded),
    "gzip_sha256": digest(compressed),
    "gzip_bytes": len(compressed),
    "gzip_mtime": 0,
    "strict_base64_roundtrip": True,
    "bounded_gzip_decode_limit_bytes": 32 * 1024 * 1024,
    "object_sha256": digest(object_bytes),
    "object_bytes": len(object_bytes),
    "source_sha256": digest(source_bytes),
    "source_bytes": len(source_bytes),
    "source_path": str(source_path),
    "object_path": str(object_path),
    "raw_members_locally_rehashed": len(records),
    "old_objects_downloaded": 0,
    "new_compiler_invocations": 0,
    "new_checker_invocations": 0,
    "graph_or_support_queries": 0,
    "artifact_zip_downloaded": False,
    "scope": "Original published bytes decoded and rehashed only; no proof execution."
}
receipt_bytes = (json.dumps(receipt, indent=2) + "\n").encode()
write_exact(root / "BYTE_INTAKE.json", receipt_bytes)
print(json.dumps({"status":receipt["status"],"receipt_path":str(root / "BYTE_INTAKE.json"),"receipt_sha256":digest(receipt_bytes),"receipt_bytes":len(receipt_bytes),"object_sha256":receipt["object_sha256"],"object_bytes":receipt["object_bytes"],"raw_members":len(records)}))
