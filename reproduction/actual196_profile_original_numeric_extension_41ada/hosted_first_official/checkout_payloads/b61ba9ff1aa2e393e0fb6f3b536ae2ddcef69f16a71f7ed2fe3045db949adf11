import base64, hashlib, json
from pathlib import Path
ROOT = Path(__file__).resolve().parent
M = ROOT / "custody_manifest.json"
OUT = ROOT / "preserved"
m = json.loads(M.read_bytes())
assert not OUT.exists(), "fresh custody destination required"
seen, pending = set(), []
for row in m["files"]:
    rel = Path(row["path"])
    assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in seen
    seen.add(row["path"])
    encoded = "".join((ROOT / part).read_text("ascii").strip() for part in row["chunks"])
    raw = base64.b64decode(encoded, validate=True)
    assert base64.b64encode(raw).decode("ascii") == encoded
    assert len(raw) == row["bytes"]
    assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    assert hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest() == row["git_blob"]
    pending.append((rel, raw))
OUT.mkdir()
for rel, raw in pending:
    dest = OUT / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw)
    assert dest.read_bytes() == raw
receipt = {
    "schema": "p196-exact-original-custody-materialization-v1",
    "status": "PASS_EXACT_BYTES_ONLY", "file_count": len(pending),
    "total_bytes": sum(len(raw) for _, raw in pending),
    "manifest_sha256": hashlib.sha256(M.read_bytes()).hexdigest(),
    "raw_json_reserialized": False,
    "network_calls": 0, "archive_reads": 0, "decoder_calls": 0,
    "compiler_calls": 0, "proof_calls": 0
}
(ROOT / "materialization_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))

