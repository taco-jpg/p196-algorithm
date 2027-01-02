#!/usr/bin/env python3
"""Restore exactly two closed product ZIPs using the literal bounded gzip reader.

This adapter never opens a network route or extracts a ZIP member. Restoration
of archive bytes does not admit generated objects or prove a Lean declaration.
"""
from pathlib import Path
import argparse
import importlib.util
import json
import os
import sys
import time

HERE = Path(__file__).resolve().parent
READER_PIN = {"bytes": 15509, "git_blob": "95847eda91791d8c3568ad4b03863b3d24c8eecf", "sha256": "82369520c2f029b6e1ab31ff8701aed84aa2d87ee9164b368f368a257120e214"}
MANIFEST_PIN = {"bytes": 87086, "git_blob": "64b10aa2af85213b781ca6c6b9f45824353e228a", "sha256": "e894eef692e0c5531e4ff987d1a92d28db97dd1b53de8d9b63af83ff53c499d9"}
EXPECTED = {
    "common04": {"id": 18473162564, "parts": 55, "zip_bytes": 37598204,
                 "zip_sha256": "4df39c7d459d3a21997e2961fb6df43dcc09e93335520bee7350e0c0815086a3"},
    "common05": {"id": 18474654432, "parts": 105, "zip_bytes": 73724626,
                 "zip_sha256": "48e2b17aef58d00e38f079be3008874b219486fca31f5776a7a8ede29f52970c"},
}


def load_literal():
    import hashlib
    path = HERE / "literal_recovery.py"
    if path.is_symlink() or not path.is_file() or path.stat().st_size != READER_PIN["bytes"]:
        raise ValueError("Complete ordinary literal recovery helper")
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
    if actual != READER_PIN:
        raise ValueError("Exact whole literal recovery helper")
    spec = importlib.util.spec_from_file_location("closed_prefix_literal_recovery", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if path.read_bytes() != raw:
        raise ValueError("Literal helper changed during loading")
    return module


R = load_literal()


def validate_manifest(value):
    R.need(type(value) is dict and set(value) == {"schema", "status", "repository", "run_id", "attempt", "source_commit",
        "roles", "literal_reader", "literal_tests", "publication_claim", "native_acceptance", "original_endpoint_requests", "ref_writes", "scope"}, "Exact two-product manifest fields")
    R.need(value["schema"] == "p196.common06.closed-prefix-carriers.v1" and value["status"] == "LOSSLESS_CARRIER_RECIPE", "Exact closed-product recipe schema")
    R.need(value["repository"] == "taco-jpg/p196-algorithm" and type(value["run_id"]) is int
           and value["run_id"] == 53313093516 and type(value["attempt"]) is int and value["attempt"] == 1
           and value["source_commit"] == "7b50e30d2e19c40f50f14d58946005016a89f851", "Exact original successful-product run/source")
    R.need(value["literal_reader"] == READER_PIN and value["native_acceptance"] is False
           and type(value["original_endpoint_requests"]) is int and value["original_endpoint_requests"] == 0
           and type(value["ref_writes"]) is int and value["ref_writes"] == 0, "Closed-byte restoration grants no network or native acceptance")
    R.need(type(value["roles"]) is dict and set(value["roles"]) == set(EXPECTED), "Exactly the two selected closed products")
    for role, expected in EXPECTED.items():
        row = value["roles"][role]
        R.need(type(row) is dict and set(row) == {"artifact_id", "original_source_path", "original_zip", "compressed", "parts", "totals",
            "original_endpoint_state", "new_original_requests", "whole_raw_or_compressed_Git_blob_hosted"}, "Exact closed-product fields")
        R.need(type(row["artifact_id"]) is int and row["artifact_id"] == expected["id"], "Exact distinct original artifact")
        R.need(row["original_endpoint_state"] == "CLOSED_BY_ROOT" and type(row["new_original_requests"]) is int
               and row["new_original_requests"] == 0 and row["whole_raw_or_compressed_Git_blob_hosted"] is False, "No original reopening or computed-whole hosting claim")
        original = R.typed_pin(row["original_zip"])
        compressed = R.typed_pin(row["compressed"])
        R.need(original["bytes"] == expected["zip_bytes"] and original["sha256"] == expected["zip_sha256"], "Exact complete original ZIP identity")
        totals = row["totals"]
        R.need(type(totals) is dict and set(totals) == {"parts", "carrier_bytes", "compressed_bytes", "original_bytes"}
               and all(type(v) is int and v > 0 for v in totals.values()), "Exact finite integer totals")
        R.need(totals["parts"] == expected["parts"] and totals["compressed_bytes"] == compressed["bytes"]
               and totals["original_bytes"] == original["bytes"], "Whole role totals")
        R.validate_parts(row["parts"], compressed["bytes"], expected["parts"], totals["carrier_bytes"])
        R.need(all(p["carrier"]["bytes"] <= 900001 and p["compressed_bytes"] <= 675000 for p in row["parts"]), "Smaller selected carrier/decoded bounds")
    return value


def load_manifest(path):
    raw = R.stable_read(path, 1048576)
    R.need(R.identity(raw) == MANIFEST_PIN, "Exact externally fixed manifest bytes")
    return validate_manifest(R.strict_json(raw))


def restore(manifest_path, carrier_root, output_directory):
    started = time.monotonic()
    manifest = load_manifest(manifest_path)
    carrier_root = Path(carrier_root).absolute()
    output_directory = Path(output_directory).absolute()
    R.need(carrier_root.is_dir() and not carrier_root.is_symlink() and carrier_root.resolve() == carrier_root, "Ordinary complete carrier root")
    R.need(output_directory.parent.is_dir() and output_directory.parent.resolve() == output_directory.parent, "Ordinary existing output parent")
    R.need(not os.path.lexists(output_directory), "Output must be absent; no overwrite")
    selected = {}
    # Complete central file-domain preflight precedes all output creation.
    for role, row in manifest["roles"].items():
        directory = carrier_root / role / "archive-parts"
        R.need(directory.is_dir() and not directory.is_symlink() and directory.resolve() == directory, "Ordinary exact part directory")
        R.need({p.name for p in directory.iterdir()} == {Path(p["path"]).name for p in row["parts"]}, "Complete exact part census")
        for part in row["parts"]:
            path = carrier_root / role / part["path"]
            raw = R.stable_read(path, 900001)
            R.decode_carrier(raw, part)
        selected[role] = row
    required = sum(row["original_zip"]["bytes"] + row["compressed"]["bytes"] for row in selected.values()) + 8 * R.IO_CHUNK
    space = os.statvfs(output_directory.parent)
    R.need(space.f_bavail * space.f_frsize >= required, "Sufficient bounded local restoration space")
    source_before = R.identity(R.stable_read(Path(__file__), 1048576))
    output_directory.mkdir(mode=0o700)
    stage = "begin"
    records = {}
    try:
        for role, row in selected.items():
            stage = role + ":carriers"
            directory = output_directory / role
            directory.mkdir(mode=0o700)
            gzip_tmp, zip_tmp = directory / "product.gzip.part", directory / "product.zip.part"
            digest = R.Digest(row["compressed"])
            with R.exclusive_file(gzip_tmp) as stream:
                for part in row["parts"]:
                    raw = R.stable_read(carrier_root / role / part["path"], 900001)
                    chunk = R.decode_carrier(raw, part)
                    digest.update(chunk)
                    stream.write(chunk)
                R.sync(stream)
            digest.finish()
            R.verify_file(gzip_tmp, row["compressed"])
            stage = role + ":single-gzip"
            with gzip_tmp.open("rb") as source, R.exclusive_file(zip_tmp) as target:
                R.stream_single_gzip(source, target, row["compressed"], row["original_zip"])
                R.sync(target)
            R.verify_file(zip_tmp, row["original_zip"])
            R.publish_verified(gzip_tmp, directory / "product.zip.gz")
            R.publish_verified(zip_tmp, directory / "product.zip")
            records[role] = {"artifact_id": row["artifact_id"], "original_zip": row["original_zip"],
                "compressed": row["compressed"], "parts": len(row["parts"]), "all_part_bytes_rechecked_before_decode": True,
                "zip_extraction": False, "original_endpoint_requests": 0}
        R.need(R.identity(R.stable_read(Path(__file__), 1048576)) == source_before, "Adapter source remains exact")
        R.need(R.identity(R.stable_read(HERE / "literal_recovery.py", 1048576)) == READER_PIN, "Literal helper remains exact")
        result = {"schema": "p196.common06.closed-prefix-restoration.v1", "status": "PASS_TWO_COMPLETE_ORIGINAL_ZIPS",
            "manifest": MANIFEST_PIN, "source": source_before, "literal_reader": READER_PIN, "products": records,
            "elapsed_seconds": time.monotonic() - started, "native_acceptance": False, "object_restoration": False,
            "original_endpoint_requests": 0, "ref_writes": 0}
        R.write_json_new(output_directory / "RESTORATION.json", result)
        return result
    except BaseException as error:
        R.write_json_new(output_directory / "FAILURE.json", {"schema": "p196.common06.closed-prefix-restoration-failure.v1",
            "stage": stage, "type": type(error).__name__, "message": str(error), "completed_roles": list(records),
            "manifest": MANIFEST_PIN, "source": source_before, "original_endpoint_requests": 0,
            "partial_outputs_retained": True, "automatic_retry": False})
        raise


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--carriers", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    result = restore(args.manifest, args.carriers, args.output)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
