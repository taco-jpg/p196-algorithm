#!/usr/bin/env python3
"""Measure exact current catalog bytes without installing any generated output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import stat
import sys
import traceback
import zlib

CATALOG_PIN = {"bytes":114588,"sha256":"1d0d653692899fbee4f288c494eec0b4751ac6d3661252db0045254cb36497c1","git_blob":"497a3c67661447e0249086468b7595fde5771f9d"}
MAP_PIN = {"bytes":97504440,"sha256":"0a6d572eb65a0fa00f348aa56bbe8c7502f13286d037c619243c40f749461ad4","git_blob":"c424c7f830ad31479726ae582171530e1a51e6f6"}
TARGET = {"commit":"0d4fd0cc34071efcd228e320e540b9988a424251","tree":"2dd0c843e09bac501fdcbacff8d8b4275f1855fd"}
BLOB_CAP = 100663296
MEASUREMENT_TOTAL_CAP = 2147483648
REPORT_CAP = 1048576
BLOCK = 65536
ORDER = (
    "docs/catalog/files.csv", "docs/catalog/sources.json",
    "docs/catalog/projects.json", "docs/catalog/endpoints.csv",
    "docs/catalog/audits.json", "docs/catalog/archives.csv.gz",
    "docs/catalog/duplicates.json", "docs/catalog/summary.json",
    "docs/RESEARCH_INDEX.md", "docs/DRAFT_INDEX.md",
    "docs/FORMALIZATION_BACKLOG.md", "docs/FILE_INDEX.md",
    "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
)


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    need(type(raw) is bytes, "Exact bytes")
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def file_pin(root, relative, expected=None):
    path = root
    for part in Path(relative).parts[:-1]:
        path = path / part
        need(stat.S_ISDIR(path.lstat().st_mode), "No symlink parent")
    path = root / relative
    before = path.lstat()
    size = before.st_size if expected is None else expected["bytes"]
    need(stat.S_ISREG(before.st_mode) and before.st_size == size
         and type(size) is int and 0 <= size <= BLOB_CAP,
         "Exact bounded regular input")
    sha256 = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    count = 0
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        opened = os.fstat(stream.fileno())
        while True:
            block = stream.read(BLOCK)
            if not block:
                break
            count += len(block)
            need(count <= size, "Complete input size bound")
            sha256.update(block)
            git.update(block)
        after = os.fstat(stream.fileno())
    closed = path.lstat()
    stable = lambda value: (value.st_dev, value.st_ino, value.st_mode, value.st_size,
                             value.st_mtime_ns, value.st_ctime_ns)
    need(stable(before) == stable(opened) == stable(after) == stable(closed),
         "Whole input unchanged during read")
    actual = {"bytes":count, "sha256":sha256.hexdigest(), "git_blob":git.hexdigest()}
    need(count == size and (expected is None or actual == expected), "Whole exact input identity")
    return actual


def gzip_inverse(raw, compressed):
    need(type(raw) is bytes and type(compressed) is bytes
         and len(raw) <= MEASUREMENT_TOTAL_CAP
         and len(compressed) <= MEASUREMENT_TOTAL_CAP, "Bounded measured gzip")
    decoder = zlib.decompressobj(31)
    position = 0
    def accept(decoded):
        nonlocal position
        need(position + len(decoded) <= len(raw), "Decoded size bound")
        need(memoryview(raw)[position:position + len(decoded)] == decoded, "Every decoded byte equals original")
        position += len(decoded)
    for offset in range(0, len(compressed), BLOCK):
        pending = compressed[offset:offset + BLOCK]
        while pending:
            before = len(pending)
            decoded = decoder.decompress(pending, BLOCK)
            pending = decoder.unconsumed_tail
            need(decoded or len(pending) < before, "Decoder makes bounded progress")
            accept(decoded)
            need(not decoder.unused_data, "No trailing gzip member or bytes")
    while True:
        decoded = decoder.decompress(b"", BLOCK)
        if not decoded:
            break
        accept(decoded)
    need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
         and position == len(raw), "Complete single-member byte inverse")
    return {"complete_byte_inverse":True, "decoded_bytes":position}


def emit(path, record):
    raw = (json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
    need(len(raw) <= REPORT_CAP, "Complete report bound")
    with path.open("xb") as stream:
        need(stream.write(raw) == len(raw), "Complete report write")
        stream.flush()
        os.fsync(stream.fileno())
    expected = pin(raw)
    file_pin(path.parent, path.name, expected)
    return expected


def model_checks(compress):
    rows = []
    examples = [b"", b"x", b"abc" * 227, bytes(range(256)) * 1024]
    for index, raw in enumerate(examples):
        compressed = compress(raw)
        need(gzip_inverse(raw, compressed)["decoded_bytes"] == len(raw), "Positive exact inverse")
        rows.append({"id":"positive-" + str(index), "status":"PASS", "input":pin(raw)})
    raw = examples[-1]
    compressed = compress(raw)
    corrupt = compressed[:-1] + bytes([compressed[-1] ^ 1])
    for index, bad in enumerate((compressed[:-1], compressed + b"x", compressed + compressed, corrupt)):
        try:
            gzip_inverse(raw, bad)
        except (ValueError, zlib.error):
            rows.append({"id":"refusal-" + str(index), "status":"PASS", "input":pin(bad)})
        else:
            raise ValueError("Corrupt or trailing gzip accepted")
    need(len(rows) == 8, "Exact eight bounded inverse models")
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repo = Path.cwd().resolve(strict=True)
    output = args.output.parent.resolve(strict=True) / args.output.name
    need(output.name not in ("", ".", "..") and not output.exists()
         and not output.is_symlink() and not output.is_relative_to(repo),
         "New report outside repository")
    record = {"schema":"p196.public-catalog.exact-output-size-measurement.v1",
              "status":"INCOMPLETE", "target":TARGET, "catalog":CATALOG_PIN,
              "input_manifest":MAP_PIN, "blob_cap":BLOB_CAP,
              "measurement_total_cap":MEASUREMENT_TOTAL_CAP, "render_completed":False,
              "outputs":[], "generated_outputs_installed":False,
              "native_acceptance":False, "current_origin_authority":None,
              "publication_authority":None, "ref_writes":0,
              "original_endpoint_requests":0, "error":None}
    try:
        need(resource.getrlimit(resource.RLIMIT_FSIZE) == (BLOB_CAP, BLOB_CAP),
             "Unchanged96MiB per-file process limit")
        need(resource.getrlimit(resource.RLIMIT_AS) == (8589934592,8589934592)
             and resource.getrlimit(resource.RLIMIT_CPU) == (1200,1200)
             and resource.getrlimit(resource.RLIMIT_STACK) == (67108864,67108864),
             "Unchanged memory CPU and stack guards")
        file_pin(repo, "tools/research_catalog.py", CATALOG_PIN)
        file_pin(repo, "docs/history/physical_migration.json", MAP_PIN)
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(repo / "tools"))
        import research_catalog as C
        need(C.ROOT.resolve(strict=True) == repo and set(C.OUTPUTS) == set(ORDER)
             and len(C.OUTPUTS) == 14, "Exact maintained catalog output domain")
        record["owned_models"] = model_checks(C.deterministic_gzip)
        before_generated = {name:file_pin(repo, name) for name in ORDER}
        record["before_generated"] = before_generated
        outputs, summary = C.render()
        record["render_completed"] = True
        need(tuple(outputs) == ORDER, "Exact actual generator write order")
        total = 0
        for name, content in outputs.items():
            need(type(content) in (str, bytes), "Exact generated payload type")
            payload = content.encode("utf-8") if type(content) is str else content
            total += len(payload)
            need(total <= MEASUREMENT_TOTAL_CAP, "Finite aggregate measurement bytes")
            row = {"path":name, "identity":pin(payload), "within_unchanged_blob_cap":len(payload) <= BLOB_CAP}
            record["outputs"].append(row)
            print("P196_CATALOG_OUTPUT_SIZE " + json.dumps(row, sort_keys=True, separators=(",", ":")), flush=True)
        oversized = [row["path"] for row in record["outputs"] if not row["within_unchanged_blob_cap"]]
        record.update(output_count=len(outputs), raw_total_bytes=total,
                      first_oversized_in_write_order=oversized[0] if oversized else None,
                      oversized_outputs=oversized)
        print("P196_CATALOG_ALL_OUTPUT_SIZES " + json.dumps(
            {"outputs":record["outputs"], "raw_total_bytes":total,
             "first_oversized_in_write_order":record["first_oversized_in_write_order"]},
            sort_keys=True, separators=(",", ":")), flush=True)
        for row in record["outputs"]:
            if not row["within_unchanged_blob_cap"]:
                content = outputs[row["path"]]
                payload = content.encode("utf-8") if type(content) is str else content
                compressed = C.deterministic_gzip(payload)
                row["lossless_gzip_measurement"] = {
                    "identity":pin(compressed),
                    "within_unchanged_blob_cap":len(compressed) <= BLOB_CAP,
                    **gzip_inverse(payload, compressed),
                    "consumer_or_path_selected":False,
                    "qualification":"Measurement only; existing generated-domain and reader contracts are unchanged."}
                print("P196_CATALOG_LOSSLESS_SIZE " + json.dumps(
                    {"path":row["path"], **row["lossless_gzip_measurement"]},
                    sort_keys=True, separators=(",", ":")), flush=True)
                del compressed
        file_pin(repo, "tools/research_catalog.py", CATALOG_PIN)
        file_pin(repo, "docs/history/physical_migration.json", MAP_PIN)
        after_generated = {name:file_pin(repo, name) for name in ORDER}
        need(after_generated == before_generated, "Every generated file remains byte-identical")
        record["after_generated"] = after_generated
        oversized = [row["path"] for row in record["outputs"] if not row["within_unchanged_blob_cap"]]
        record.update(status="PASS_MEASUREMENT_ONLY", output_count=len(outputs),
                      raw_total_bytes=total, first_oversized_in_write_order=oversized[0] if oversized else None,
                      oversized_outputs=oversized, summary_identity=pin(C.json_text(summary, compact=True).encode("utf-8")),
                      unchanged_catalog_and_manifest=True, unchanged_generated_outputs=True)
    except BaseException as error:
        record.update(status="FAILED_MEASUREMENT", error={"type":type(error).__name__, "message":str(error),
                                                        "traceback":traceback.format_exc()})
        raise
    finally:
        receipt = emit(output, record)
        print("P196_CATALOG_OUTPUT_MEASUREMENT " + json.dumps(
            {"report":receipt, **record}, sort_keys=True, separators=(",", ":"), allow_nan=False), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
