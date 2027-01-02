"""Recover exact original Repunit81 ZIP bytes from local immutable base64 carriers."""
from pathlib import Path
import argparse
import base64
import hashlib
import json
import re

EXPECTED = json.loads(r'''[
  {
    "batch": 0,
    "artifact_id": 18473610892,
    "filename": "p196-repunit81-b00-18473610892.zip",
    "original": {
      "bytes": 592569,
      "git_blob": "db1ee7124d465244bb226114b3d2e9add62c7e3f",
      "sha256": "e8940176f8b7494b50fbaa48fdf9d4de246dc93db76e2a54b64ff0770b1b224f"
    }
  },
  {
    "batch": 1,
    "artifact_id": 18471879096,
    "filename": "p196-repunit81-b01-18471879096.zip",
    "original": {
      "bytes": 591792,
      "git_blob": "3df76d50ef6905e995d153e833534ca1aab3e73f",
      "sha256": "e85fa05a37d5c0a3442523dc9bc6df44824ca995ea907ad9d63dffd4b41a42c9"
    }
  },
  {
    "batch": 2,
    "artifact_id": 18472347946,
    "filename": "p196-repunit81-b02-18472347946.zip",
    "original": {
      "bytes": 593524,
      "git_blob": "94c56bf14b0c979ce9bb0acae9c4836db8f9ae99",
      "sha256": "cd8249b30255982a72b5397e025727dc1a7d2f10d3a08c92d503ebead2e61857"
    }
  },
  {
    "batch": 3,
    "artifact_id": 18473038869,
    "filename": "p196-repunit81-b03-18473038869.zip",
    "original": {
      "bytes": 591626,
      "git_blob": "ca2cf781f89eb18a727206797746fa7e9da9b223",
      "sha256": "4630dbe6be7e43a8862cfdce767f2b6009650b2abe011496da14811b9c3fcf30"
    }
  },
  {
    "batch": 4,
    "artifact_id": 18473472397,
    "filename": "p196-repunit81-b04-18473472397.zip",
    "original": {
      "bytes": 591827,
      "git_blob": "42ecf14612cc94c6764835955a45894a3b97431b",
      "sha256": "00c2bdb0e11d96037befc998b3d4e0643a27763a834265a4d67dbcb57d5a81ca"
    }
  },
  {
    "batch": 5,
    "artifact_id": 18474020030,
    "filename": "p196-repunit81-b05-18474020030.zip",
    "original": {
      "bytes": 591257,
      "git_blob": "5c484a78f1c9551faa812e4d3d5304b7b5f5eea1",
      "sha256": "05a5ec15a1b032d7a1f96cae5ae17d1ce98890c4e93f52a9a9cc5864251ab66a"
    }
  },
  {
    "batch": 6,
    "artifact_id": 18473298544,
    "filename": "p196-repunit81-b06-18473298544.zip",
    "original": {
      "bytes": 590967,
      "git_blob": "b76690e09b84036419135b711cca823f945396f6",
      "sha256": "3ebb6c0e53637c33a83280eb607146f97ea131aa43622f49293cc7e97459720a"
    }
  },
  {
    "batch": 7,
    "artifact_id": 18473247027,
    "filename": "p196-repunit81-b07-18473247027.zip",
    "original": {
      "bytes": 590915,
      "git_blob": "af74c2ea45928dc32a6c9dd130a673a5224c2429",
      "sha256": "de156f130bed2c9e76bce1e1c630c76623445f01a96753f0be866cae52d933af"
    }
  },
  {
    "batch": 8,
    "artifact_id": 18473336926,
    "filename": "p196-repunit81-b08-18473336926.zip",
    "original": {
      "bytes": 590561,
      "git_blob": "5dedfb44824f7fcee6cc086c6902b8324fb58016",
      "sha256": "5ea0283aface7e6085eb29f8902a8f7f29a1d939cd77b30bdd0b476793374746"
    }
  }
]''')
MANIFEST_LIMIT = 262_144
CARRIER_LIMIT = 400_001
RAW_PART_BYTES = 300_000

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def object_pairs(items):
    value = {}
    for key, item in items:
        if key in value:
            raise ValueError("Duplicate JSON key")
        value[key] = item
    return value

def require(condition, message):
    if not condition:
        raise ValueError(message)

def bounded_read(path, expected_bytes, limit):
    require(path.is_file() and not path.is_symlink(), "Regular immutable input")
    require(type(expected_bytes) is int and 0 <= expected_bytes <= limit, "Bounded declared size")
    require(path.stat().st_size == expected_bytes, "Exact file length before reading")
    with path.open("rb") as handle:
        raw = handle.read(limit + 1)
        require(handle.read(1) == b"", "Complete file EOF")
    require(len(raw) == expected_bytes, "Complete bounded input bytes")
    return raw

def restore(manifest_path, output=None):
    require(manifest_path.is_file() and not manifest_path.is_symlink(), "Regular manifest")
    manifest_raw = bounded_read(manifest_path, manifest_path.stat().st_size, MANIFEST_LIMIT)
    m = json.loads(manifest_raw.decode("utf-8"), object_pairs_hook=object_pairs,
                   parse_constant=lambda _: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))
    require(m["schema"] == "p196.repunit81.original-zip-carriers.v1", "Exact carrier schema")
    require(m["status"] == "COMPLETE_IMMUTABLE_CARRIERS_WHOLE_READ_BACK", "Complete published carriers")
    require(m["raw_part_limit"] == RAW_PART_BYTES and m["carrier_byte_limit"] == CARRIER_LIMIT,
            "Literal representation limits")
    require(m["totals"] == {"archives": 9, "parts": 18, "original_bytes": 5325038,
                             "carrier_bytes": 7100078}, "Complete original byte domain")
    require(len(m["archives"]) == len(EXPECTED), "Every selected archive")
    root = manifest_path.resolve().parent
    recovered = []
    seen = set()
    carrier_total = 0
    for archive, expected in zip(m["archives"], EXPECTED):
        for field in ("batch", "artifact_id", "filename", "original"):
            require(archive[field] == expected[field], "Literal selected original identity")
        require(len(archive["parts"]) == 2, "Both selected original slices")
        rebuilt = bytearray()
        for index, part in enumerate(archive["parts"]):
            relative = f"archives/b{expected['batch']:02d}/part-{index:03d}.base64"
            require(part["path"] == relative and relative not in seen, "Unique exact carrier path")
            seen.add(relative)
            require(part["mode"] == "100644" and part["type"] == "blob", "Regular carrier Git mode")
            require(part["index"] == index and part["offset"] == len(rebuilt), "Gap-free slice order")
            required_raw = min(RAW_PART_BYTES, expected["original"]["bytes"] - len(rebuilt))
            require(part["raw"]["bytes"] == required_raw and required_raw > 0, "Exact raw slice size")
            require(part["carrier"]["bytes"] == ((required_raw + 2) // 3) * 4 + 1,
                    "Exact bounded encoded slice size")
            path = root
            for component in relative.split("/"):
                path = path / component
                require(not path.is_symlink(), "No carrier symlink")
            raw = bounded_read(path, part["carrier"]["bytes"], CARRIER_LIMIT)
            require(identity(raw) == part["carrier"], "Whole carrier Git and SHA identity")
            require(raw.endswith(b"\n") and b"\n" not in raw[:-1], "One final LF")
            payload = raw[:-1]
            require(re.fullmatch(rb"[A-Za-z0-9+/]*={0,2}", payload) is not None,
                    "Strict canonical base64 alphabet")
            decoded = base64.b64decode(payload, validate=True)
            require(base64.b64encode(decoded) == payload, "Canonical base64 inverse")
            require(identity(decoded) == part["raw"], "Whole decoded slice identity")
            require(len(rebuilt) + len(decoded) <= expected["original"]["bytes"],
                    "Original total bound before accumulation")
            rebuilt.extend(decoded)
            carrier_total += len(raw)
        raw_zip = bytes(rebuilt)
        require(identity(raw_zip) == expected["original"], "Exact original ZIP inverse")
        recovered.append((expected["filename"], raw_zip, expected["original"]))
    require(len(seen) == 18 and carrier_total == 7100078, "Every selected carrier exactly once")
    output_rows = []
    if output is not None:
        require(not output.exists() and not output.is_symlink(), "Refuse existing output directory")
        output.mkdir(parents=True, exist_ok=False)
        for name, raw, expected in recovered:
            path = output / name
            with path.open("xb") as handle:
                handle.write(raw)
            require(identity(path.read_bytes()) == expected, "Complete restored ZIP readback")
            output_rows.append({"filename": name, "path": str(path), "identity": expected})
    return {"schema": "p196.repunit81.original-zip-restoration-result.v1",
            "status": "PASS_EXACT_NINE_ORIGINAL_ZIP_BYTE_RECOVERY",
            "manifest": identity(manifest_raw), "archives": 9, "parts": 18,
            "original_bytes": 5325038, "carrier_bytes": 7100078,
            "recovered": [{"filename": name, "identity": pin} for name, _, pin in recovered],
            "output": output_rows, "original_requests": 0, "member_extraction": False,
            "program_execution": False, "remote_ref_writes": 0,
            "qualification": "Byte recovery only; semantic runtime custody is the separately pinned completion package."}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--output", type=Path, default=None)
    args = parser.parse_args()
    result = restore(args.manifest, args.output)
    print(json.dumps(result, sort_keys=True, indent=2, ensure_ascii=True))

if __name__ == "__main__":
    main()
