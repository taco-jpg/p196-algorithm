#!/usr/bin/env python3
"""Read-only retained-input extraction and three-unit reproduction.

Does not import or execute the encoder, propagator, or native solver.
Requires the pinned existing archive as a local argument; creates a new
output directory. The original archive and current producer stay unchanged.
"""
from pathlib import Path
import argparse, hashlib, json, zipfile

ARCHIVE_SHA = "f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777"
MODEL_SHA = "f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58"
MAPPING_SHA = "68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b"
PREFIX = "research/checkpoints/4363-w20-t240/"
SELECTED = [
    "sat-mapping.json", "cdcl-model.json", "cdcl_encoding.py",
    "encoding-receipt.json", "reused/pinned_bits.py",
    "reused/compact_encoding.py", "reused/finite_encoding.py", "csp.js"
]
EXPECTED = [
    (49, 17739, "c_49_3", 64595),
    (129, 19659, "c_129_3", 66155),
    (209, 21579, "c_209_3", 67713)
]
PAYLOAD = b"p cnf 306606 3\n-64595 0\n-66155 0\n-67713 0\n"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    raw = args.archive.read_bytes()
    assert len(raw) == 4961675 and sha(raw) == ARCHIVE_SHA
    selected = {}
    with zipfile.ZipFile(args.archive) as z:
        mb = z.read(PREFIX + "CDCL_INPUT_MANIFEST.json")
        assert sha(mb) == "8d16bcb6d36636440ed62e27e67ecfbae58c60b4fa6776718d856459c8f77931"
        manifest = json.loads(mb)
        names = {PREFIX + n for n in manifest["files"]}
        names.add(manifest["fixture"]["path"])
        names.add(PREFIX + "CDCL_INPUT_MANIFEST.json")
        assert len(z.namelist()) == 21 and set(z.namelist()) == names
        for name in SELECTED:
            data = z.read(PREFIX + name)
            assert sha(data) == manifest["files"][name], name
            selected[name] = data
    assert sha(selected["cdcl-model.json"]) == MODEL_SHA
    assert sha(selected["sat-mapping.json"]) == MAPPING_SHA
    model = json.loads(selected["cdcl-model.json"])
    mapping = json.loads(selected["sat-mapping.json"])
    encoding = json.loads(selected["encoding-receipt.json"])
    assert model["metadata"]["width"] == 23
    assert model["metadata"]["period"] == 240
    assert encoding["variables"] == 306606
    assert encoding["model_sha256"] == MODEL_SHA
    assert encoding["mapping_sha256"] == MAPPING_SHA
    rows = []
    for t, field, name, bit in EXPECTED:
        assert field == 16560 + 24*t + 3
        assert model["names"][field] == name
        assert model["dom"][field] == 3
        assert mapping["bits"][field] == [bit]
        assert 1 < bit <= encoding["variables"]
        rows.append(dict(time=t, csp_id=field, name=name, domain_mask=3,
                         bits=[bit], bit_width=1, negative_unit_literal=-bit))
    reproduced = ("p cnf 306606 3\n" +
                  "".join(f"{r['negative_unit_literal']} 0\n" for r in rows)).encode()
    assert reproduced == PAYLOAD
    assert sha(PAYLOAD) == "ef6a2621526548d0c5e8fecdae11a5c9356a2500a4a579feb34ba2fc25d9a23e"
    args.output.mkdir(parents=True, exist_ok=False)
    for name, data in selected.items():
        target = args.output / "inputs" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    (args.output / "inputs" / "CDCL_INPUT_MANIFEST.json").write_bytes(mb)
    (args.output / "lowcarry49-units.cnf").write_bytes(PAYLOAD)
    receipt = dict(status="EXACT_INPUT_EXTRACTION_NO_SOLVER",
                   archive_sha256=ARCHIVE_SHA, model_sha256=MODEL_SHA,
                   mapping_sha256=MAPPING_SHA, rows=rows,
                   payload_sha256=sha(PAYLOAD),
                   selected_sha256={n: sha(d) for n, d in selected.items()})
    (args.output / "extraction-receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))

if __name__ == "__main__":
    main()
