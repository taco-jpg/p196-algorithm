import base64, hashlib, json, os, pathlib, time, zlib

ROOT = pathlib.Path(__file__).resolve().parent
START = time.monotonic()
INPUT = json.loads((ROOT / "RESTORATION_INPUT.json").read_text())
assert INPUT["root"] == str(ROOT)

def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def same(data, expected):
    got = ident(data)
    for key in ("bytes", "sha256", "git_blob"):
        assert got[key] == expected[key], (key, got, expected)
    return got

def write_exact(path, data, expected):
    got = same(data, expected)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, str(path)
        action = "REUSED_EXACT_EXISTING"
    else:
        with path.open("xb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        fd = os.open(path.parent, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
        action = "RESTORED_EXACT_EXISTING_BYTES"
    assert path.read_bytes() == data
    return {"path": str(path), "identity": got, "action": action}

def at(obj, steps):
    for step in steps:
        obj = obj[step]
    return obj

def decode(body, encoding):
    if encoding == "utf-8":
        return body.encode()
    data = base64.b64decode(body, validate=True)
    if "zlib" in encoding:
        dec = zlib.decompressobj()
        raw = dec.decompress(data) + dec.flush()
        assert dec.eof and not dec.unused_data and not dec.unconsumed_tail
        return raw
    assert encoding == "base64"
    return data

records = []
carrier_cache = {}
for row in INPUT["source_rows"]:
    prefix = "sources" if row["role"] == "target" else "providers"
    rel = pathlib.Path(*row["module"].split(".")).with_suffix(".lean")
    rec = write_exact(ROOT / prefix / rel, row["body"].encode(), row["identity"])
    rec.update({"role": row["role"], "module": row["module"], "source_carrier": INPUT["source_original_complete"]})
    records.append(rec)
for route in INPUT["routes"]:
    name = route["file"]
    if name not in carrier_cache:
        data = (ROOT / "records" / name).read_bytes()
        same(data, route["carrier"])
        carrier_cache[name] = json.loads(data)
    obj = carrier_cache[name]
    for steps in route.get("json_steps", []):
        obj = json.loads(at(obj, steps))
    product = at(obj, route["steps"])
    body = product[route["body_field"]]
    if route.get("encoded_identity"):
        same(body.encode(), route["encoded_identity"])
    data = decode(body, route["encoding"])
    rel = pathlib.Path(*route["module"].split(".")).with_suffix("." + route["extension"])
    rec = write_exact(ROOT / "providers" / rel, data, route["identity"])
    rec.update({"role": "accepted_provider", "module": route["module"], "original_carrier": route["carrier"],
                "source_object_admission": route["admission"], "encoding": route["encoding"],
                "record_path": route["steps"], "json_container_steps": route.get("json_steps", [])})
    records.append(rec)
records.append(write_exact(ROOT / "audit" / "ImportedAudit.lean", INPUT["audit"]["body"].encode(), INPUT["audit"]["identity"]))
result = {"schema": "root832-order245-actual-nonfoundation-restoration-v1",
          "status": "PASS_EXACT_EXISTING_BYTES_FOUNDATION_OBJECT_PENDING",
          "input": ident((ROOT / "RESTORATION_INPUT.json").read_bytes()),
          "records": records, "record_count": len(records),
          "data_seconds": time.monotonic() - START,
          "native_calls": 0, "provider_compiles": 0, "provider_replays": 0,
          "source_edits": 0, "audit_edits": 0,
          "foundation_object_status": "PENDING_SHARED_REUSE_REPLY",
          "original_historical_paths_are_not_current_presence_claims": True}
out = json.dumps(result, indent=2) + "\n"
path = ROOT / "RESTORATION_NONFOUNDATION_RESULT.json"
with path.open("x") as f:
    f.write(out)
    f.flush()
    os.fsync(f.fileno())
assert path.read_text() == out
print(json.dumps({"status": result["status"], "record_count": len(records),
                  "record_bytes": sum(r["identity"]["bytes"] for r in records),
                  "result_identity": ident(out.encode()), "data_seconds": result["data_seconds"],
                  "native_calls": 0, "provider_compiles": 0, "provider_replays": 0}))
