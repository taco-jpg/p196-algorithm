#!/usr/bin/env python3
"""Retain the already acquired Fresh4 maintenance-failure evidence; no inner archive or native action."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import stat
import sys
import time
import urllib.error
import urllib.request
import zipfile

ROOT = Path("/workspace/scratch/494839441414/runtime_fresh4_51858529037_custody")
EXPECTED_BYTES = 640049
EXPECTED_SHA256 = "003fe554da0f8e4a7e461ddc875de3ddde4a1f01323c97df9acc7a31ac4fd435"
FILE_ID = "file_00000000bfa891f5910ff85c44c6c261"
ZIP_NAME = "p196_fresh4_evidence_51858529037_1.zip"
SOURCE = "6564b56167aa90d8aa8274a6b2b7f19a45eebf37"
LIMIT = 64 * 1024 * 1024

def need(value, message):
    if not value:
        raise RuntimeError(message)

def pin(raw):
    return dict(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest(),
                git_blob=hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())

def save(name, value):
    path = ROOT / name
    need(not path.is_symlink(), "redirected receipt")
    tmp = ROOT / ("." + name + ".tmp")
    with tmp.open("xb") as handle:
        handle.write((json.dumps(value, sort_keys=True, indent=2) + "\n").encode())
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(tmp, path)

def main():
    resource.setrlimit(resource.RLIMIT_AS, (536870912, 536870912))
    resource.setrlimit(resource.RLIMIT_CPU, (90, 90))
    need(len(sys.argv) == 2, "one retained connector file URL required")
    need(not ROOT.exists() and not ROOT.is_symlink(), "owned intake directory already exists")
    ROOT.mkdir()
    (ROOT / "raw").mkdir()
    record = dict(schema="p196-fresh4-original-maintenance-failure-evidence-authentication-v1",
        status="started", original_run_id=51858529037, original_job_id=160327792424,
        source_commit=SOURCE, artifact_id=17877017251, connector_file_id=FILE_ID,
        artifact_bytes=EXPECTED_BYTES, artifact_sha256=EXPECTED_SHA256,
        original_actions_download_requests=1, retained_connector_file_reads=0,
        outer_archive_passes=0, inner_archive_passes=0, native_invocations=0,
        output_payloads_adopted=0, object_keys_recomputed=0, acceptance_inferred=False,
        files={}, started_monotonic=time.monotonic())
    save("AUTHENTICATION.json", record)
    try:
        archive = ROOT / ZIP_NAME
        digest = hashlib.sha256()
        size = 0
        record["retained_connector_file_reads"] = 1
        save("AUTHENTICATION.json", record)
        try:
            with urllib.request.urlopen(sys.argv[1], timeout=60) as incoming, archive.open("xb") as out:
                while True:
                    chunk = incoming.read(1024 * 1024)
                    if not chunk:
                        break
                    size += len(chunk)
                    need(size <= EXPECTED_BYTES, "retained connector file exceeds exact size")
                    digest.update(chunk)
                    out.write(chunk)
                out.flush()
                os.fsync(out.fileno())
        except urllib.error.HTTPError as exc:
            record["connector_http_error"] = {"status": exc.code,
                "body": exc.read(65536).decode("utf-8", "replace"),
                "headers": {key: exc.headers.get(key) for key in
                            ("Retry-After", "Content-Type", "x-ms-error-code") if exc.headers.get(key)}}
            raise RuntimeError("retained connector file HTTP error")
        need(size == EXPECTED_BYTES and digest.hexdigest() == EXPECTED_SHA256,
             "retained connector file identity differs")
        record["artifact_identity_pass"] = True
        inventory = []
        with zipfile.ZipFile(archive) as bundle:
            infos = bundle.infolist()
            need(0 < len(infos) <= 256, "unexpected outer member count")
            seen = set()
            total = 0
            for info in infos:
                name = info.filename
                path = PurePosixPath(name)
                need(name and "\\" not in name and not path.is_absolute()
                     and ".." not in path.parts and "." not in path.parts
                     and all(part for part in name.rstrip("/").split("/")),
                     "unsafe outer member path")
                need(name not in seen, "duplicate outer member")
                seen.add(name)
                need(not info.flag_bits & 1, "encrypted outer member")
                kind = stat.S_IFMT(info.external_attr >> 16)
                need(kind in (0, stat.S_IFREG, stat.S_IFDIR), "nonregular outer member")
                need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                     "unsupported outer compression")
                if info.is_dir():
                    need(kind in (0, stat.S_IFDIR), "directory type differs")
                    continue
                need(kind in (0, stat.S_IFREG), "regular member type differs")
                need(0 <= info.file_size <= 16 * 1024 * 1024, "outer member exceeds bound")
                total += info.file_size
                need(total <= LIMIT, "outer expansion exceeds bound")
                inventory.append({"path": name, "bytes": info.file_size,
                                  "compressed_bytes": info.compress_size,
                                  "mode": info.external_attr >> 16,
                                  "crc32": info.CRC})
            save("OUTER_INVENTORY.json", {"schema": "p196-confined-outer-inventory-v1",
                 "source_artifact": EXPECTED_SHA256, "members": inventory,
                 "regular_members": len(inventory), "expanded_bytes": total})
            record["outer_archive_passes"] = 1
            save("AUTHENTICATION.json", record)
            for item in inventory:
                name = item["path"]
                destination = ROOT / "raw" / name
                need((ROOT / "raw") in destination.parents, "outer member escaped output root")
                destination.parent.mkdir(parents=True, exist_ok=True)
                need(not destination.exists() and not destination.is_symlink(), "outer member overwrite")
                data = bundle.read(name)
                need(len(data) == item["bytes"], "outer member length changed")
                with destination.open("xb") as handle:
                    handle.write(data)
                record["files"]["raw/" + name] = pin(data)
                save("AUTHENTICATION.json", record)
        record.update(status="PASS_OUTER_EVIDENCE_ONLY_NO_NATIVE_ACCEPTANCE",
                      outer_regular_members=len(inventory),
                      expanded_bytes=sum(item["bytes"] for item in inventory),
                      elapsed_seconds=time.monotonic() - record["started_monotonic"])
        save("AUTHENTICATION.json", record)
        print(json.dumps({"status": record["status"],
                          "outer_regular_members": record["outer_regular_members"],
                          "expanded_bytes": record["expanded_bytes"],
                          "authentication": pin((ROOT / "AUTHENTICATION.json").read_bytes()),
                          "root": str(ROOT)}, sort_keys=True))
    except BaseException as exc:
        record.update(status="FAILED_EVIDENCE_INTAKE_PRESERVED",
                      error_type=type(exc).__name__, error=str(exc),
                      elapsed_seconds=time.monotonic() - record["started_monotonic"])
        save("AUTHENTICATION.json", record)
        print(json.dumps({"status": record["status"], "error_type": record["error_type"],
                          "error": record["error"], "root": str(ROOT)}, sort_keys=True))
        return 1
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
