#!/usr/bin/env python3
"""Reassemble exact batch12 transport parts; this does not validate DRUP."""
import gzip, hashlib, json, pathlib, sys
here = pathlib.Path(__file__).resolve().parent
manifest = json.loads((here / "native-proof-parts.json").read_text())
target = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else here / "native-batch12.drup.gz"
if target.exists():
    raise SystemExit("Refusing to overwrite existing output: " + str(target))
whole = hashlib.sha256()
total = 0
try:
    with target.open("xb") as out:
        for part in manifest["parts"]:
            h = hashlib.sha256()
            size = 0
            with (here / part["path"]).open("rb") as src:
                while data := src.read(1048576):
                    h.update(data); whole.update(data); out.write(data); size += len(data)
            assert size == part["bytes"], (part["path"], size)
            assert h.hexdigest() == part["sha256"], part["path"]
            assert total == part["offset"]
            total += size
    assert total == manifest["full_gzip_bytes"]
    assert whole.hexdigest() == manifest["full_gzip_sha256"]
    raw = hashlib.sha256()
    count = lines = 0
    with gzip.open(target, "rb") as src:
        while data := src.read(1048576):
            raw.update(data); count += len(data); lines += data.count(b"\n")
    assert count == manifest["raw_bytes"]
    assert raw.hexdigest() == manifest["raw_sha256"]
    assert lines == 424739
except BaseException:
    target.unlink(missing_ok=True)
    raise
print(json.dumps({"status":"TRANSPORT_HASHES_VERIFIED_NOT_DRUP_VALIDATED","gzip":str(target),
 "gzip_sha256":whole.hexdigest(),"raw_sha256":raw.hexdigest(),"raw_bytes":count,"lines":lines}))
