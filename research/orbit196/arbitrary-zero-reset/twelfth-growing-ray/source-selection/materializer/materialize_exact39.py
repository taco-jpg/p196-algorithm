#!/usr/bin/env python3
"""Materialize the existing A0 exact39 input bodies. DATA only; no Lean or network."""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import zipfile

SPEC = {"bytes": 75041, "computed_git_blob": "507822e9205f849e1109403f23163b3f1fe8907f",
        "sha256": "ee750bbe251c78bfd3cb075a01b3bc7416096d44c46d38c785fcc8f39e457eff"}

def require(value, message):
    if not value:
        raise RuntimeError(message)

def normalize(record):
    return {"bytes": record["bytes"],
            "computed_git_blob": record.get("computed_git_blob", record.get("git_blob")),
            "sha256": record["sha256"]}

def identity(raw):
    return {"bytes": len(raw),
            "computed_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest()}

def exact(raw, record, label):
    actual = identity(raw)
    expected = normalize(record)
    require(actual == expected, "Complete byte identity differs: " + label)
    return actual

def no_duplicates(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value

def parse(raw):
    return json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=no_duplicates)

def absolute_regular(path):
    p = Path(path)
    require(p.is_absolute() and p.resolve(strict=True) == p, "Input path is not absolute and literal")
    s = p.lstat()
    require(stat.S_ISREG(s.st_mode) and s.st_nlink == 1, "Input is not a single-link regular file")
    return p

def stable_bytes(path, maximum):
    p = absolute_regular(path)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(p, flags)
    try:
        before = os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= maximum,
                "Input exceeds its bound or is not regular")
        pieces, count = [], 0
        while True:
            piece = os.read(fd, min(1048576, maximum + 1 - count))
            if not piece:
                break
            pieces.append(piece)
            count += len(piece)
            require(count <= maximum, "Input grew beyond its bound")
        after = os.fstat(fd)
        keys = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
        require(all(getattr(before, k) == getattr(after, k) for k in keys), "Input changed during read")
        require(count == before.st_size, "Incomplete whole input")
        return b"".join(pieces)
    finally:
        os.close(fd)

def safe_member(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid member name")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and all(x not in ("", ".", "..") for x in p.parts),
            "Unsafe or noncanonical member name")
    return p

def new_absolute(path):
    p = Path(path)
    require(p.is_absolute() and not p.exists() and not p.is_symlink(), "Output already exists or is not absolute")
    require(p.parent.resolve(strict=True) == p.parent and p.parent.is_dir(), "Output parent is not literal")
    return p

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, flags, 0o444)
    try:
        offset = 0
        while offset < len(raw):
            n = os.write(fd, raw[offset:])
            require(n > 0, "Incomplete output write")
            offset += n
        os.fsync(fd)
    finally:
        os.close(fd)
    require(stable_bytes(path, len(raw)) == raw, "Whole installed output readback differs")

def materialize(args):
    import io
    spec_raw = stable_bytes(args.spec, SPEC["bytes"])
    exact(spec_raw, SPEC, "fixed materializer spec")
    s = parse(spec_raw)
    require(s["schema"] == "p196-root179-a0-exact39-materializer-source-spec-v1",
            "Wrong materializer spec")
    require(s["current_execution"] is None and s["current_destination"] is None,
            "Source spec contains invented current bindings")
    rows = s["archive_rows"]
    require(len(rows) == 114 and len({r["archive_member"] for r in rows}) == 114
            and len({r["output_member"] for r in rows}) == 114, "Expected unique114 selected bodies")
    require(len(s["exact_output_files"]) == 116, "Expected complete116 prevalidation files")
    for row in rows:
        safe_member(row["archive_member"])
        safe_member(row["output_member"])
        require(normalize(row["record"]) == s["exact_output_files"][row["output_member"]],
                "Selected source/object/sidecar mapping differs")
    output, receipt_path = new_absolute(args.output), new_absolute(args.receipt)
    require(output != receipt_path and output not in receipt_path.parents,
            "Materialization receipt must remain outside direct input directory")
    archive = stable_bytes(args.selected38_zip, s["limits"]["archive_bytes"])
    archive_record = identity(archive)
    expected_archive = s["accepted38_archive"]
    require(len(archive) == expected_archive["bytes"]
            and archive_record["sha256"] == expected_archive["sha256"],
            "Whole selected38 archive identity differs")
    selected = {r["archive_member"]: r for r in rows}
    installed_raw, inventory, total = {}, {}, 0
    with zipfile.ZipFile(io.BytesIO(archive), "r") as z:
        infos = z.infolist()
        require(len(infos) == s["limits"]["member_count"] == 121, "Expected exact121 archive members")
        require(len({i.filename for i in infos}) == 121, "Duplicate archive member")
        for info in infos:
            safe_member(info.filename)
            kind = stat.S_IFMT(info.external_attr >> 16)
            require(not info.is_dir() and kind in (0, stat.S_IFREG), "Nonregular ZIP member")
            require(not (info.flag_bits & 1) and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "Encrypted or unsupported ZIP member")
            require(0 <= info.file_size <= s["limits"]["max_member_bytes"], "Oversized ZIP member")
            total += info.file_size
            require(total <= s["limits"]["total_uncompressed_bytes"], "ZIP aggregate bound exceeded")
            with z.open(info, "r") as stream:
                raw = stream.read(info.file_size + 1)
            require(len(raw) == info.file_size, "Incomplete ZIP member")
            record = identity(raw)
            inventory[info.filename] = record
            if info.filename in selected:
                row = selected[info.filename]
                exact(raw, row["record"], info.filename)
                installed_raw[row["output_member"]] = raw
    require(len(installed_raw) == 114
            and sum(len(v) for v in installed_raw.values()) == expected_archive["selected_payload_bytes"],
            "Incomplete exact114 selected payload")
    ray_transport = stable_bytes(args.ray_transport, s["limits"]["ray_transport_bytes"])
    exact(ray_transport, s["ray"]["transport_record"], "original accepted399 ray transport")
    ray = parse(ray_transport)
    require(ray["schema"] == s["ray"]["transport_schema"] and ray["lossless_transport_complete"] is True,
            "Ray transport is not complete")
    require(normalize(ray["record"]) == s["ray"]["object_record"], "Ray raw object identity differs")
    require(isinstance(ray["base64"], str), "Missing ray base64 body")
    encoded = ray["base64"].encode("ascii", errors="strict")
    ray_raw = base64.b64decode(encoded, validate=True)
    require(base64.b64encode(ray_raw) == encoded, "Noncanonical ray base64")
    exact(ray_raw, s["ray"]["object_record"], "accepted ray object")
    ray_source = stable_bytes(args.ray_source, s["ray"]["source_record"]["bytes"])
    exact(ray_source, s["ray"]["source_record"], "accepted ray source")
    installed_raw[s["ray"]["source_output"]] = ray_source
    installed_raw[s["ray"]["object_output"]] = ray_raw
    require(set(installed_raw) == set(s["exact_output_files"]), "Unexpected or missing direct input")
    for name, raw in installed_raw.items():
        safe_member(name)
        exact(raw, s["exact_output_files"][name], "complete prepared " + name)
    output.mkdir(mode=0o755)
    for name, raw in sorted(installed_raw.items()):
        write_new(output / safe_member(name), raw)
    actual = {}
    for p in sorted(output.rglob("*")):
        require(not p.is_symlink(), "Installed symlink")
        if p.is_file():
            relative = p.relative_to(output).as_posix()
            raw = stable_bytes(p, s["exact_output_files"][relative]["bytes"])
            actual[relative] = exact(raw, s["exact_output_files"][relative], "installed " + relative)
    require(actual == s["exact_output_files"], "Final exact116 direct input identity map differs")
    receipt = {
        "schema": "p196-root179-a0-exact39-materialization-receipt-v1",
        "status": "DATA_ONLY_EXACT116_FILES_MATERIALIZED_PENDING_HOST_VALIDATION_AND_RUNTIME",
        "materializer_spec": SPEC, "selected38_archive": archive_record,
        "selected38_archive_members": inventory, "selected38_uncompressed_bytes": total,
        "ray_transport": identity(ray_transport), "ray_source": identity(ray_source),
        "ray_object": identity(ray_raw), "output_root": str(output),
        "installed_files": actual, "installed_file_count": 116,
        "accepted_source_object_pairs": 39, "sidecars_outside_native_context": 38,
        "whole_file_readback": True, "runtime_authentication": False,
        "host_input_validation_created": False, "native_component_ready": False,
        "native_calls": 0, "provider_requests": 0, "new_lean_acceptance": False,
        "qualification": "The host must authenticate exact R95 runtime and genuine execution, then add the117th host-validation file. This helper performs no provider requests, native calls or theorem admission."}
    receipt_raw = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode("utf-8")
    write_new(receipt_path, receipt_raw)
    print(json.dumps({"status": receipt["status"], "files": 116,
                      "receipt": identity(receipt_raw)}, sort_keys=True), flush=True)
    return 0

def main():
    parser = argparse.ArgumentParser()
    for field in ("spec", "selected38-zip", "ray-transport", "ray-source", "output", "receipt"):
        parser.add_argument("--" + field, required=True)
    return materialize(parser.parse_args())

if __name__ == "__main__":
    raise SystemExit(main())
