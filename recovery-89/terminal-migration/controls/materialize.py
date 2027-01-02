"""Recover the two closed local deliveries for an offline terminal-source replay."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import zlib


def pin(raw):
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())


def strict(raw):
    def unique(rows):
        out = {}
        for key, value in rows:
            if key in out:
                raise ValueError("Duplicate JSON key")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))


def recover(path, expected):
    index = strict(path.read_bytes())
    if (index["schema"] != "p196.lossless-gzip-base64-delivery.v1"
            or index["whole"] != expected or index["whole_availability"] != "PARTS_ONLY"
            or index["encoding"] != "gzip then base64, ordered ASCII chunks"
            or not index["complete_roundtrip"] or expected["bytes"] > 100663296):
        raise ValueError("Exact bounded whole-delivery contract")
    parts = []
    if not index["parts"]:
        raise ValueError("Nonempty complete delivery")
    for ordinal, row in enumerate(index["parts"]):
        if row["ordinal"] != ordinal or row["availability"] != "WHOLE_HOSTED_AND_READ_BACK":
            raise ValueError("Ordered acknowledged whole parts")
        file = path.parent / ("part-" + str(ordinal).zfill(3) + ".txt")
        if file.is_symlink() or not file.is_file():
            raise ValueError("Ordinary local part")
        raw = file.read_bytes()
        if len(raw) > 240000 or pin(raw) != row["identity"]:
            raise ValueError("Complete part identity")
        parts.append(raw)
    compressed = base64.b64decode(b"".join(parts), validate=True)
    if pin(compressed) != index["compressed"]:
        raise ValueError("Whole compressed identity")
    dec = zlib.decompressobj(31)
    raw = dec.decompress(compressed, expected["bytes"] + 1)
    if (not dec.eof or dec.unused_data or dec.unconsumed_tail
            or len(raw) != expected["bytes"] or pin(raw) != expected):
        raise ValueError("Exact complete single gzip stream")
    return raw


def relative(value):
    if (not isinstance(value, str) or not value or value.startswith("/") or "\\" in value
            or any(x in ("", ".", "..", ".git") for x in value.split("/"))
            or any(ord(c) < 32 or ord(c) == 127 for c in value)):
        raise ValueError("Exact relative materialized path")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--source-delivery", type=Path, required=True)
    parser.add_argument("--inventory-delivery", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    inputs = strict(args.inputs.read_bytes())
    if inputs["schema"] != "p196.tail624.terminal-reproduction-inputs.v1":
        raise ValueError("Selected input manifest")
    if args.destination.is_symlink() or (args.destination.exists() and any(args.destination.iterdir())):
        raise ValueError("Fresh isolated destination required")
    source = strict(recover(args.source_delivery, inputs["source_bundle"]))
    if source["schema"] != "p196.tail624.terminal-exact-source-input-bundle.v1" or source["base"] != inputs["base"]:
        raise ValueError("Exact source bundle")
    expected = {relative(r["relative_path"]): r["identity"] for r in inputs["files"]}
    if len(expected) != len(inputs["files"]):
        raise ValueError("Unique finite input paths")
    pending = {}
    for row in source["files"]:
        path = relative(row["relative_path"])
        if path in pending or not isinstance(row["raw_utf8"], str):
            raise ValueError("Unique whole UTF8 input")
        raw = row["raw_utf8"].encode("utf8")
        if pin(raw) != row["identity"] or expected.get(path) != row["identity"]:
            raise ValueError("Exact source input identity")
        pending[path] = raw
    inventory = inputs["complete_current_inventory"]
    name = relative(inventory["relative_path"])
    if name in pending or expected.get(name) != inventory["identity"]:
        raise ValueError("Distinct complete inventory input")
    pending[name] = recover(args.inventory_delivery, inventory["identity"])
    if set(pending) != set(expected):
        raise ValueError("Complete declared input domain")
    for name, raw in pending.items():
        path = args.destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        if pin(path.read_bytes()) != expected[name]:
            raise ValueError("Actual local materialization readback")
    print(json.dumps(dict(schema="p196.tail624.terminal-materialization-result.v1",
                          status="PASS_COMPLETE_LOSSLESS_LOCAL_MATERIALIZATION",
                          files=len(pending), bytes=sum(map(len,pending.values())),
                          original_endpoint_requests=0, ref_mutations=0),sort_keys=True))


if __name__ == "__main__":
    main()
