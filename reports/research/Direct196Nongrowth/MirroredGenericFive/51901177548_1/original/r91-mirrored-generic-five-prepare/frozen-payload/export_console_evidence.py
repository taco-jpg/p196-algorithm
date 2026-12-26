#!/usr/bin/env python3
"""Read only the literal five-new-module evidence allowlist and emit bounded exact bytes."""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import stat

PREFIX = "P196_R91_GENERIC_FIVE_BYTES_V1"
CHUNK_BYTES = 32768
MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024
MAX_CONSOLE_BYTES = 36 * 1024 * 1024
FOOTER_RESERVE_BYTES = 32768
ALLOWLIST = (
    ("r91-mirrored-generic-five-prepare/preparation.json", 131072),
    ("r91-mirrored-generic-five-prepare/packet/control.json", 262144),
    ("r91-mirrored-generic-five-prepare/packet/provenance/input.json", 262144),
    ("r91-mirrored-generic-five-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json", 65536),
    ("r91-mirrored-generic-five-prepare/packet/provenance/FOUNDATION_ORIGIN.json", 65536),
    ("r91-mirrored-generic-five-preflight/control.json", 262144),
    ("r91-mirrored-generic-five-preflight/result.json", 131072),
    ("r91-mirrored-generic-five-runtime-receipt.json", 262144),
    ("r91-mirrored-generic-five-run/control.json", 262144),
    ("r91-mirrored-generic-five-run/result.json", 1048576),
    ("r91-mirrored-generic-five-run/progress.json", 1048576),
    ("r91-mirrored-generic-five-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredUpperSixteen.lean", 131072),
    ("r91-mirrored-generic-five-prepare/packet/audits/ElevenFiveFourMirroredUpperSixteen.lean.txt", 65536),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredUpperSixteen.lean", 131072),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredUpperSixteen.olean", 16777216),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredUpperSixteen.trace", 1048576),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/ImportedAudit.lean", 65536),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/result.json", 524288),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/control.json", 131072),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/dependency-reuse.json", 131072),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/compile.json", 131072),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/compile.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/replay.json", 131072),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/replay.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/audit.json", 131072),
    ("r91-mirrored-generic-five-run/modules/00-ElevenFiveFourMirroredUpperSixteen/evidence/audit.log", 1048576),
    ("r91-mirrored-generic-five-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTwelveExclusion.lean", 131072),
    ("r91-mirrored-generic-five-prepare/packet/audits/ElevenFiveFourMirroredTwelveExclusion.lean.txt", 65536),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTwelveExclusion.lean", 131072),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTwelveExclusion.olean", 16777216),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTwelveExclusion.trace", 1048576),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/ImportedAudit.lean", 65536),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/result.json", 524288),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/control.json", 131072),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/dependency-reuse.json", 131072),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/compile.json", 131072),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/compile.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/replay.json", 131072),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/replay.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/audit.json", 131072),
    ("r91-mirrored-generic-five-run/modules/01-ElevenFiveFourMirroredTwelveExclusion/evidence/audit.log", 1048576),
    ("r91-mirrored-generic-five-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourteenAdvance.lean", 131072),
    ("r91-mirrored-generic-five-prepare/packet/audits/ElevenFiveFourMirroredFourteenAdvance.lean.txt", 65536),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourteenAdvance.lean", 131072),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourteenAdvance.olean", 16777216),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredFourteenAdvance.trace", 1048576),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/ImportedAudit.lean", 65536),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/result.json", 524288),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/control.json", 131072),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/dependency-reuse.json", 131072),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/compile.json", 131072),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/compile.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/replay.json", 131072),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/replay.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/audit.json", 131072),
    ("r91-mirrored-generic-five-run/modules/02-ElevenFiveFourMirroredFourteenAdvance/evidence/audit.log", 1048576),
    ("r91-mirrored-generic-five-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZero.lean", 131072),
    ("r91-mirrored-generic-five-prepare/packet/audits/ElevenFiveFourFiveRepeatZero.lean.txt", 65536),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZero.lean", 131072),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZero.olean", 16777216),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourFiveRepeatZero.trace", 1048576),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/ImportedAudit.lean", 65536),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/result.json", 524288),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/control.json", 131072),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/dependency-reuse.json", 131072),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/compile.json", 131072),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/compile.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/replay.json", 131072),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/replay.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/audit.json", 131072),
    ("r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/evidence/audit.log", 1048576),
    ("r91-mirrored-generic-five-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenAdvance.lean", 131072),
    ("r91-mirrored-generic-five-prepare/packet/audits/ElevenFiveFourMirroredThirteenAdvance.lean.txt", 65536),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenAdvance.lean", 131072),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenAdvance.olean", 16777216),
    ("r91-mirrored-generic-five-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredThirteenAdvance.trace", 1048576),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/ImportedAudit.lean", 65536),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/result.json", 524288),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/control.json", 131072),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/dependency-reuse.json", 131072),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/compile.json", 131072),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/compile.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/replay.json", 131072),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/replay.log", 1048576),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/audit.json", 131072),
    ("r91-mirrored-generic-five-run/modules/04-ElevenFiveFourMirroredThirteenAdvance/evidence/audit.log", 1048576),
    ("r91-mirrored-generic-five-prepare.log", 1048576),
    ("r91-mirrored-generic-five-preflight.log", 1048576),
    ("r91-mirrored-generic-five-runtime.log", 1048576),
    ("r91-mirrored-generic-five-gate.log", 1048576),
    ("r91-mirrored-generic-five-job-outcomes.json", 65536),
)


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
