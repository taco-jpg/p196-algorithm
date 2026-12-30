"""Offline reconstruction of an authenticated gzip carrier; no network or member execution."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re
import stat

TARGET = {"run_id": 52754408734, "artifact_id": 18242287527,
          "head": "2bbde6c7fb6a7f0d8eae877556a63c8003d5a1a1",
          "archive_bytes": 238639136,
          "archive_sha256": "37d4a749f295cd3c60d3675e52056629c49e665ae9b630c95e58c7a09f26e3aa"}
LEDGER = {"bytes": 79922751, "git_blob": "f83ee9927afff7a2067113a1909ba2980faf7ac2",
          "sha256": "442794b6ac8c07434748f37dd140be1c7d5387b601e1f3c0424f3ca2992b0d84"}

def need(value, message):
    if not value:
        raise ValueError(message)

def parse(raw):
    def unique(pairs):
        result = {}
        for k, v in pairs:
            need(k not in result, "Duplicate JSON key")
            result[k] = v
        return result
    def invalid(_):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def read(path, cap):
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= cap, "Input file")
    with path.open("rb") as stream:
        raw = stream.read(cap + 1)
    after = path.lstat()
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns) and len(raw) == before.st_size,
         "Input changed")
    return raw

def file_identity(path, expected_size):
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(expected_size).encode() + b"\0")
    count = 0
    with path.open("rb") as source:
        while True:
            raw = source.read(65536)
            if not raw:
                break
            count += len(raw); need(count <= expected_size, "File size")
            sha.update(raw); git.update(raw)
    need(count == expected_size, "Complete file size")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--chunks", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--kind", choices=("original-zip", "ledger-after"), required=True)
    args = parser.parse_args()
    manifest = parse(read(Path(args.manifest), 1048576))
    source = manifest["source"]
    need(manifest["schema"] == "p196-ledger-recovery-manifest-v1" and manifest["complete"] is True,
         "Complete recovery manifest required")
    need(source["run_id"] == TARGET["run_id"] and source["run_attempt"] == 1
         and source["head"] == TARGET["head"] and source["artifact_id"] == TARGET["artifact_id"]
         and source["archive"] == {"bytes": TARGET["archive_bytes"], "sha256": TARGET["archive_sha256"]},
         "Exact original source")
    rep = manifest["archive_gzip"] if args.kind == "original-zip" else manifest["ledger_gzip"]
    expected = rep["original_identity"]
    if args.kind == "original-zip":
        need(expected["bytes"] == TARGET["archive_bytes"] and expected["sha256"] == TARGET["archive_sha256"],
             "Original ZIP digest")
    else:
        need(expected == LEDGER, "Exact computed original ledger bytes")
    compressed = rep["compressed_identity"]
    need(0 < compressed["bytes"] <= 240123904 and rep["compression"] == "gzip",
         "Compressed carrier bound")
    rows = sorted((r for r in manifest["chunks"] if r["kind"] == args.kind), key=lambda r: r["index"])
    need(0 < len(rows) <= 490, "Selected carrier missing or excessive")
    chunks = Path(args.chunks).resolve(strict=True)
    output = Path(args.output)
    need(output.is_absolute() and not output.exists(), "Fresh absolute output directory")
    output.mkdir(mode=0o700)
    compressed_path = output / "carrier.gz"
    offset = 0
    with compressed_path.open("xb") as dest:
        for index, row in enumerate(rows):
            pin = row["text_identity"]
            need(re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None, "Chunk filename")
            raw = read(chunks / (pin["git_blob"] + ".json"), 708608)
            need(identity(raw) == pin, "Whole chunk carrier")
            value = parse(raw)
            need(value["schema"] == "p196-ledger-recovery-gzip-chunk-v1"
                 and value["kind"] == args.kind and value["source_run"] == source["run_id"]
                 and value["source_attempt"] == 1 and value["source_head"] == source["head"]
                 and value["artifact_id"] == source["artifact_id"] and value["archive"] == source["archive"]
                 and value["compression"] == "gzip" and value["compressed_identity"] == compressed
                 and value["original_identity"] == expected and value["index"] == index == row["index"]
                 and value["count"] == len(rows) == row["count"]
                 and value["offset"] == offset == row["offset"], "Exact chunk/source coordinates")
            piece = base64.b64decode(value["content"], validate=True)
            need(base64.b64encode(piece).decode("ascii") == value["content"]
                 and len(piece) == min(524288, compressed["bytes"] - offset)
                 and identity(piece) == value["raw_identity"] == row["raw_identity"], "Whole chunk bytes")
            dest.write(piece); offset += len(piece)
    need(offset == compressed["bytes"] and file_identity(compressed_path, offset) == compressed,
         "Complete compressed carrier")
    restored_path = output / ("original.zip" if args.kind == "original-zip" else "ledger.after.json")
    count = 0
    with gzip.open(compressed_path, "rb") as src, restored_path.open("xb") as dest:
        while True:
            raw = src.read(min(65536, expected["bytes"] + 1 - count))
            if not raw:
                break
            count += len(raw); need(count <= expected["bytes"], "Original expansion bound")
            dest.write(raw)
    need(file_identity(restored_path, expected["bytes"]) == expected, "Complete original identity")
    print(json.dumps({"schema": "p196-ledger-recovery-offline-restoration-v1", "kind": args.kind,
                      "original_identity": expected, "compressed_identity": compressed,
                      "complete_original_restored": True, "candidate": None,
                      "native_acceptance": None, "network_requests": 0}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
