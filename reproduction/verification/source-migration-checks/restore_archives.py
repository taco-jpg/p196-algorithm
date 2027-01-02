#!/usr/bin/env python3
"""Restore exactly four closed source-migration ZIPs using the literal bounded gzip reader.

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
MANIFEST_PIN = {'bytes': 33531, 'git_blob': '1108dc26e8c121b41c5b58778ac0407e38230c64', 'sha256': 'dc1e502c886c139bee68c61dd74b692b8f425955a0f9ef7a325eba6dff5def89'}
EXPECTED = {'later-additions/evidence': {'id': 18481256899, 'parts': 7, 'original_source_path': 'fresh21_run2_products/p196-fresh21-run2-18481256899.zip', 'zip': {'bytes': 4258993, 'git_blob': '88d765492f8429383547f6bb529d986fb9f75d8e', 'sha256': '9f0a59ab9d1088ed69f8c531833db0d0977571cb1708d331869958506b44f938'}, 'compressed': {'bytes': 4171198, 'git_blob': '268b154823c6712112657f9e5855d42058ebb8bc', 'sha256': '4b7bb65c281f9c22055768246b652087c6f49ab482d2ae260ac5394f528a501a'}}, 'later-additions/objects': {'id': 18481765945, 'parts': 18, 'original_source_path': 'fresh21_run2_products/p196-fresh21-run2-18481765945.zip', 'zip': {'bytes': 11621635, 'git_blob': '178ab66c1b7fd6a62e962aa4b747d8d2eaf0f39d', 'sha256': '6c04e08b5a266cb08dd4753dd9ed5eb698a9af8b1f399063b108f5d91cc67842'}, 'compressed': {'bytes': 11481799, 'git_blob': '769d10d72b4e8bffe4126b141f519e55264f37a4', 'sha256': 'ce3e6aadfd46cfa69e3a2ea1ba8e6ae42ec22f03d20f307d47a5cd1d5fb88b6f'}}, 'proof-repairs/evidence': {'id': 18482796450, 'parts': 1, 'original_source_path': 'fresh54_products/p196-fresh54-18482796450.zip', 'zip': {'bytes': 660910, 'git_blob': '4dc1227dfb7d0ee214a2bedd43071e7b810ee9e8', 'sha256': 'f43465377aaa8f32e36f9145a32af74e0fc7b0e7e402b3fa808be5be7ac319dd'}, 'compressed': {'bytes': 526399, 'git_blob': 'd91ce79e86624a7c31bed51836d9243d13b74036', 'sha256': 'ffe2eba91929a35cc8018b1dcfe79329e20e5d4b5a5c441b6752b302cc1280af'}}, 'proof-repairs/objects': {'id': 18483190240, 'parts': 26, 'original_source_path': 'fresh54_products/p196-fresh54-18483190240.zip', 'zip': {'bytes': 17628780, 'git_blob': '0dd9c0e9b3deb8817ab9873ce21d52b5904f8974', 'sha256': '9f4ea039dc8ffdb865b5de8cdc50f5f5a851ab837044872737f7f0eb5f9a2fd4'}, 'compressed': {'bytes': 17393717, 'git_blob': 'd4a78508745419580b1bbcf2d9a3ae3f0494da01', 'sha256': '34a65c6b576805149195ed608f5c1765e139b676e95727bef993f63fa131e505'}}}
RUNS = {'later-additions': {'Root_passive_decision': {'bytes': 18599, 'git_blob': 'f332d0d0f5450fc5b739cc7e7e9ad39ccb005d83', 'sha256': '67769aaaee71834ba0ed998891abb9bcef6ea8f006146f478cc6afd75cf42d10'}, 'independent_passive_result': {'bytes': 14589, 'git_blob': '16e25ae553d0fe3bd44fdec412bfb5fae653ad97', 'sha256': '9e6a3fa9bcfbd734c7cbf467bceaa88e4c9d63884aa30448ee3182d68aad70ec'}, 'integrity': {'bytes': 241532, 'git_blob': '9bf5c667f0dfa4afebfa42727c6df27b2f82443b', 'sha256': 'c9be9bb9574c6ac9dc262885efcb633c487b1b03f70a53526de1115b1b333edd'}, 'run': {'attempt': 1, 'commit': 'e234f517ea3b8b9393c84a6d54158b63e184a6b9', 'id': 53335954157, 'number': 2}, 'source_commit': 'f26e0eaea05fd05248d1d419d7f5080089a63d7f'}, 'proof-repairs': {'Root_passive_decision': {'bytes': 36579, 'git_blob': '3159f5c0b72bf73af03867838b5b5f28237c037d', 'sha256': '64bdaaf90fcc20f519e928151adb24cea8e13e3a588620e03bca61aeb950a22b'}, 'independent_passive_result': {'bytes': 3721, 'git_blob': '39e26315c7e92235bafa3d233c6d86fcfc6748b6', 'sha256': '80801fbc43ab01619508eccb5307714473ac41392d524137e2881a24d910a81a'}, 'integrity': {'bytes': 397821, 'git_blob': 'f68d95c8ecd1d41f2e76ea5039f511d2d8ec5451', 'sha256': 'ee0bb110297a88a50df32117f57381511eb5abbc91b2f9d32696b71aceeb50a0'}, 'run': {'attempt': 1, 'commit': 'df93ea90179d89b8543608a52afb8fb9afff1790', 'id': 53339131101, 'number': 1}, 'source_commit': 'c590eceef73e45c1d9cade0d4d3c5c90bc6d8be8'}}
LITERAL_TESTS = {'bytes': 9064, 'git_blob': '079812ecbf9f9e45374b315c434d33f1b9a948bd', 'sha256': '444478e99a0df691206571173137718825f95927b183c99226e9cfdb94598093'}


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
    spec = importlib.util.spec_from_file_location("source_migration_literal_recovery", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if path.read_bytes() != raw:
        raise ValueError("Literal helper changed during loading")
    return module


R = load_literal()


def validate_manifest(value):
    R.need(type(value) is dict and set(value) == {"schema", "status", "repository", "runs", "roles", "literal_reader",
        "literal_tests", "publication_claim", "native_acceptance", "original_endpoint_requests", "ref_writes", "scope"}, "Exact four-archive manifest fields")
    R.need(value["schema"] == "p196.source-migration-checks.closed-archives.v1" and value["status"] == "LOSSLESS_CARRIER_RECIPE", "Exact closed-archive recipe schema")
    R.need(value["repository"] == "taco-jpg/p196-algorithm" and value["runs"] == RUNS, "Exact two distinct selected run/source domains")
    for run in value["runs"].values():
        R.need(all(type(run["run"][k]) is int for k in ("id", "number", "attempt")), "Actual integer run counters")
    R.need(value["literal_reader"] == READER_PIN and value["literal_tests"] == LITERAL_TESTS and value["native_acceptance"] is False
           and type(value["original_endpoint_requests"]) is int and value["original_endpoint_requests"] == 0
           and type(value["ref_writes"]) is int and value["ref_writes"] == 0, "Closed-byte restoration grants no network or native acceptance")
    R.need(type(value["roles"]) is dict and set(value["roles"]) == set(EXPECTED), "Exactly the four selected closed archives")
    for role, expected in EXPECTED.items():
        row = value["roles"][role]
        R.need(type(row) is dict and set(row) == {"artifact_id", "original_source_path", "original_zip", "compressed", "parts", "totals",
            "original_endpoint_state", "new_original_requests", "whole_raw_or_compressed_Git_blob_hosted"}, "Exact closed-archive fields")
        R.need(type(row["artifact_id"]) is int and row["artifact_id"] == expected["id"]
               and row["original_source_path"] == expected["original_source_path"], "Exact distinct original artifact and filename")
        R.need(row["original_endpoint_state"] == "CLOSED_BY_ROOT" and type(row["new_original_requests"]) is int
               and row["new_original_requests"] == 0 and row["whole_raw_or_compressed_Git_blob_hosted"] is False, "No original reopening or computed-whole hosting claim")
        original = R.typed_pin(row["original_zip"])
        compressed = R.typed_pin(row["compressed"])
        R.need(original == expected["zip"] and compressed == expected["compressed"], "Exact complete ZIP and gzip identities")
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
            directory.mkdir(mode=0o700, parents=True)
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
        result = {"schema": "p196.source-migration-checks.closed-restoration.v1", "status": "PASS_FOUR_COMPLETE_ORIGINAL_ZIPS",
            "manifest": MANIFEST_PIN, "source": source_before, "literal_reader": READER_PIN, "products": records,
            "elapsed_seconds": time.monotonic() - started, "native_acceptance": False, "object_restoration": False,
            "original_endpoint_requests": 0, "ref_writes": 0}
        R.write_json_new(output_directory / "RESTORATION.json", result)
        return result
    except BaseException as error:
        R.write_json_new(output_directory / "FAILURE.json", {"schema": "p196.source-migration-checks.closed-restoration-failure.v1",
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
