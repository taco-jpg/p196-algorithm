#!/usr/bin/env python3
"""Read only the literal generic-six/full15 and five-copy evidence allowlist and emit bounded exact bytes."""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import stat

PREFIX = 'P196_R91_MIRRORED_BOUNDARY_SIX_R1_BYTES_V1'
CHUNK_BYTES = 32768
MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024
MAX_CONSOLE_BYTES = 36 * 1024 * 1024
FOOTER_RESERVE_BYTES = 262144
ALLOWLIST = (('r91-mirrored-boundary-six-r1-prepare/preparation.json', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/control.json', 2097152), ('r91-mirrored-boundary-six-r1-prepare/packet/provenance/input.json', 2097152), ('r91-mirrored-boundary-six-r1-prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json', 262144), ('r91-mirrored-boundary-six-r1-prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json', 262144), ('r91-mirrored-boundary-six-r1-prepare/packet/provenance/SOURCE_VALIDATION.json', 262144), ('r91-mirrored-boundary-six-r1-prepare/packet/provenance/ACCEPTED_IMPORTS.json', 262144), ('r91-mirrored-boundary-six-r1-preflight/control.json', 2097152), ('r91-mirrored-boundary-six-r1-preflight/result.json', 131072), ('r91-mirrored-boundary-six-r1-runtime-receipt.json', 262144), ('r91-mirrored-boundary-six-r1-run/control.json', 2097152), ('r91-mirrored-boundary-six-r1-run/result.json', 4194304), ('r91-mirrored-boundary-six-r1-run/progress.json', 4194304), ('r91-mirrored-boundary-six-r1-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenFollowing.lean', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/audits/ElevenFiveFourMirroredThirteenFollowing.lean.txt', 131072), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenFollowing.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/ImportedAudit.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/result.json', 524288), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/control.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/dependency-reuse.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/compile.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/compile.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/replay.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/replay.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/audit.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/00-ElevenFiveFourMirroredThirteenFollowing/evidence/audit.log', 1048576), ('r91-mirrored-boundary-six-r1-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroNineBoundary.lean', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/audits/ElevenFiveFourMirroredZeroNineBoundary.lean.txt', 131072), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroNineBoundary.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/ImportedAudit.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/result.json', 524288), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/control.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/dependency-reuse.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/compile.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/compile.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/replay.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/replay.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/audit.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/01-ElevenFiveFourMirroredZeroNineBoundary/evidence/audit.log', 1048576), ('r91-mirrored-boundary-six-r1-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTwelve.lean', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/audits/ElevenFiveFourMirroredZeroOneOneNoTwelve.lean.txt', 131072), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTwelve.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/ImportedAudit.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/result.json', 524288), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/control.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/dependency-reuse.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/compile.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/compile.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/replay.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/replay.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/audit.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/02-ElevenFiveFourMirroredZeroOneOneNoTwelve/evidence/audit.log', 1048576), ('r91-mirrored-boundary-six-r1-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredOneOneOneFourteen.lean', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/audits/ElevenFiveFourMirroredOneOneOneFourteen.lean.txt', 131072), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredOneOneOneFourteen.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/ImportedAudit.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/result.json', 524288), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/control.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/dependency-reuse.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/compile.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/compile.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/replay.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/replay.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/audit.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/03-ElevenFiveFourMirroredOneOneOneFourteen/evidence/audit.log', 1048576), ('r91-mirrored-boundary-six-r1-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTen.lean', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/audits/ElevenFiveFourMirroredZeroOneOneNoTen.lean.txt', 131072), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTen.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/ImportedAudit.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/result.json', 524288), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/control.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/dependency-reuse.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/compile.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/compile.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/replay.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/replay.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/audit.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/04-ElevenFiveFourMirroredZeroOneOneNoTen/evidence/audit.log', 1048576), ('r91-mirrored-boundary-six-r1-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneComplete.lean', 131072), ('r91-mirrored-boundary-six-r1-prepare/packet/audits/ElevenFiveFourMirroredZeroOneOneComplete.lean.txt', 131072), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneComplete.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/ImportedAudit.lean', 131072), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/result.json', 524288), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/control.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/dependency-reuse.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/compile.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/compile.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/replay.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/replay.log', 1048576), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/audit.json', 262144), ('r91-mirrored-boundary-six-r1-run/modules/05-ElevenFiveFourMirroredZeroOneOneComplete/evidence/audit.log', 1048576), ('r91-mirrored-boundary-six-r1-prepare.log', 1048576), ('r91-mirrored-boundary-six-r1-preflight.log', 1048576), ('r91-mirrored-boundary-six-r1-runtime.log', 1048576), ('r91-mirrored-boundary-six-r1-gate.log', 1048576), ('r91-mirrored-boundary-six-r1-job-outcomes.json', 65536), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenFollowing.olean', 16777216), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenFollowing.trace', 1048576), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroNineBoundary.olean', 16777216), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroNineBoundary.trace', 1048576), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTwelve.olean', 16777216), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTwelve.trace', 1048576), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredOneOneOneFourteen.olean', 16777216), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredOneOneOneFourteen.trace', 1048576), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTen.olean', 16777216), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneNoTen.trace', 1048576), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneComplete.olean', 16777216), ('r91-mirrored-boundary-six-r1-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredZeroOneOneComplete.trace', 1048576))


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def line(event, value):
    return PREFIX + " " + event + " " + json.dumps(
        value, ensure_ascii=True, sort_keys=True, separators=(",", ":")) + "\n"


def regular_bytes(root, relative, limit):
    path = root / relative
    if any(parent.is_symlink() for parent in (path, *path.parents)):
        return None, {"status": "REJECTED", "reason": "SYMLINK"}
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except FileNotFoundError:
        return None, {"status": "ABSENT"}
    except OSError as error:
        return None, {"status": "UNREADABLE", "errno": error.errno}
    with os.fdopen(descriptor, "rb") as handle:
        before = os.fstat(handle.fileno())
        if not stat.S_ISREG(before.st_mode):
            return None, {"status": "REJECTED", "reason": "NOT_REGULAR"}
        if before.st_size > limit:
            return None, {"status": "OMITTED", "reason": "FILE_LIMIT",
                          "observed_bytes": before.st_size, "limit_bytes": limit}
        raw = handle.read(limit + 1)
        after = os.fstat(handle.fileno())
    if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
        before.st_ctime_ns) != (after.st_dev, after.st_ino, after.st_size,
                               after.st_mtime_ns, after.st_ctime_ns):
        return None, {"status": "REJECTED", "reason": "CHANGED_DURING_READ"}
    if len(raw) != before.st_size or len(raw) > limit:
        return None, {"status": "REJECTED", "reason": "READ_SIZE_DIFFERS"}
    return raw, {"status": "EXACT", "bytes": len(raw), "sha256": sha256(raw)}


def frames(relative, raw, pin):
    count = (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES
    result = [line("FILE_BEGIN", {"path": relative, **pin, "chunks": count,
                                 "encoding": "base64", "chunk_bytes": CHUNK_BYTES})]
    for index in range(count):
        part = raw[index * CHUNK_BYTES:(index + 1) * CHUNK_BYTES]
        result.append(line("CHUNK", {"path": relative, "index": index, "chunks": count,
                                    "bytes": len(part), "sha256": sha256(part),
                                    "data_base64": base64.b64encode(part).decode("ascii")}))
    result.append(line("FILE_END", {"path": relative, **pin, "chunks": count}))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner-temp", type=Path, required=True)
    args = parser.parse_args()
    root = args.runner_temp.absolute()
    if any(parent.is_symlink() for parent in (root, *root.parents)):
        raise ValueError("Runner temporary root is a symlink")
    if not root.is_dir():
        raise ValueError("Runner temporary root is absent")
    header = {
        "schema": "p196-mirrored-inlet-console-byte-custody-v1",
        "allowlist_count": len(ALLOWLIST), "chunk_bytes": CHUNK_BYTES,
        "max_total_raw_bytes": MAX_TOTAL_RAW_BYTES,
        "max_console_bytes": MAX_CONSOLE_BYTES,
        "native_processes": 0, "network_calls": 0, "file_writes": 0,
        "acceptance_claimed": False, "old_foundation_bodies_exported": False,
        "old_accepted_source_object_bodies_exported": False,
        "source_run_identity": "Read exact exported job-outcomes/control/result records",
    }
    emitted = 0
    total_raw = 0
    summary = []

    def emit(text):
        nonlocal emitted
        size = len(text.encode("ascii"))
        if emitted + size > MAX_CONSOLE_BYTES:
            raise ValueError("Console byte budget exhausted")
        print(text, end="", flush=True)
        emitted += size

    emit(line("BEGIN", header))
    for relative, limit in ALLOWLIST:
        raw, pin = regular_bytes(root, relative, limit)
        if raw is None:
            record = {"path": relative, **pin}
            summary.append(record)
            emit(line("FILE_STATUS", record))
            continue
        record = {"path": relative, **pin}
        if total_raw + len(raw) > MAX_TOTAL_RAW_BYTES:
            record["status"] = "OMITTED"
            record["reason"] = "TOTAL_RAW_LIMIT"
            summary.append(record)
            emit(line("FILE_STATUS", record))
            continue
        parts = frames(relative, raw, pin)
        size = sum(len(item.encode("ascii")) for item in parts)
        if emitted + size + FOOTER_RESERVE_BYTES > MAX_CONSOLE_BYTES:
            record["status"] = "OMITTED"
            record["reason"] = "CONSOLE_LIMIT"
            summary.append(record)
            emit(line("FILE_STATUS", record))
            continue
        for item in parts:
            emit(item)
        total_raw += len(raw)
        summary.append(record)
    canonical_summary = json.dumps(summary, ensure_ascii=True, sort_keys=True,
                                   separators=(",", ":")).encode("ascii")
    emit(line("END", {
        "status": "ALLOWLIST_EXPORT_FINISHED_NO_ACCEPTANCE_CLAIM",
        "members": summary, "members_sha256": sha256(canonical_summary),
        "exported_raw_bytes": total_raw, "console_bytes_before_footer": emitted,
        "native_processes": 0, "network_calls": 0, "file_writes": 0,
        "complete_original_archive_remains_authoritative": True,
        "omitted_or_absent_files_are_not_claimed_as_exported": True,
    }))


if __name__ == "__main__":
    main()
