#!/usr/bin/env python3
"""Retain complete external continuation evidence without duplicating extracted original members."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import traceback

EXTERNAL = Path("/workspace/library-files/.p196-continuation104")
MAX_FILES = 10000
MAX_FILE = 160 * 1024**2
MAX_TOTAL = 512 * 1024**2
OMITTED = (
    "intake/source-workspace/members",
    "intake/source-workspace/original-artifact.zip",
    "intake/source-workspace/original-artifact.zip.partial",
    "retained_source_wrapper_intake/retained-source-workspace-wrapper/original-artifact.zip",
    "retained_source_wrapper_intake/retained-source-workspace-wrapper/original-artifact.zip.partial",
    "retained_source_wrapper_intake/retained-source-workspace-wrapper/members",
    "retained_source_recovery/extraction/members",
    "retained_source_recovery/legacy/intake/source-workspace/members",
    "retained_export_diagnostic_intake/source-export-diagnostic/original-artifact.zip",
    "retained_export_diagnostic_intake/source-export-diagnostic/original-artifact.zip.partial",
    "retained_export_diagnostic_intake/source-export-diagnostic/members",
)

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def stamp(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns, stat.S_IMODE(info.st_mode))

def read(path, mode=None):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected input: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular input: ' + str(path))
        if mode is not None:
            need(stat.S_IMODE(before.st_mode) == mode, 'Input mode differs: ' + str(path))
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            raw = stream.read()
        need(len(raw) == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Input changed during read: ' + str(path))
        return raw, stat.S_IMODE(before.st_mode)
    finally:
        os.close(fd)

def descriptor(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected artifact: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular artifact: ' + str(path))
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
        count = 0
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                count += len(chunk)
                sha256.update(chunk)
                git_blob.update(chunk)
        need(count == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Artifact changed during read: ' + str(path))
        return {'path': str(path), 'bytes': count, 'sha256': sha256.hexdigest(),
                'git_blob': git_blob.hexdigest(), 'filesystem_mode': stat.S_IMODE(before.st_mode)}
    finally:
        os.close(fd)

def strict(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Nonfinite JSON constant: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + '\n').encode()


def omitted(relative):
    return any(relative == value or relative.startswith(value + "/") for value in OMITTED)

def new_file(path, raw, mode=0o600):
    need(path.parent.resolve(strict=True) == path.parent, "Redirected evidence output ancestry")
    with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)
    need(read(path, mode)[0] == raw, "Evidence output readback differs")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output
    owned = False
    rows = []
    copied = []
    try:
        need(sys.flags.isolated == 1 and sys.flags.optimize == 0 and sys.dont_write_bytecode,
             "Nonoptimized isolated Python -B is required")
        need(output.is_absolute() and output.resolve(strict=False) == output
             and not output.exists() and not output.is_symlink()
             and output.parent.resolve(strict=True) == output.parent
             and not output.is_relative_to(EXTERNAL) and not EXTERNAL.is_relative_to(output),
             "Fresh external evidence output required")
        output.mkdir(mode=0o700)
        owned = True
        exists = EXTERNAL.exists()
        if exists:
            need(EXTERNAL.is_dir() and not EXTERNAL.is_symlink()
                 and EXTERNAL.resolve(strict=True) == EXTERNAL, "External evidence root is redirected")
            total = 0
            for current, directories, files in os.walk(EXTERNAL, followlinks=False):
                parent = Path(current)
                need(parent.resolve(strict=True) == parent, "External evidence directory is redirected")
                kept = []
                for name in sorted(directories):
                    path = parent / name
                    relative = path.relative_to(EXTERNAL).as_posix()
                    if omitted(relative):
                        continue
                    need(path.is_dir() and not path.is_symlink()
                         and path.resolve(strict=True) == path, "Unsupported external evidence directory")
                    kept.append(name)
                directories[:] = kept
                for name in sorted(files):
                    path = parent / name
                    relative = path.relative_to(EXTERNAL).as_posix()
                    if omitted(relative):
                        continue
                    need(not path.is_symlink() and stat.S_ISREG(path.lstat().st_mode)
                         and path.stat().st_size <= MAX_FILE,
                         "External evidence file is redirected or exceeds its bound")
                    row = descriptor(path)
                    total += row["bytes"]
                    need(len(rows) < MAX_FILES and total <= MAX_TOTAL,
                         "External evidence aggregate exceeds its declared retention bound")
                    rows.append({"relative_path": relative, **row})
            rows.sort(key=lambda item: item["relative_path"])
            for row in rows:
                source = Path(row["path"])
                raw, mode = read(source, row["filesystem_mode"])
                need(identity(raw) == {key: row[key] for key in ("bytes", "sha256", "git_blob")},
                     "External evidence changed before its retained copy")
                target = output / "files" / row["relative_path"]
                target.parent.mkdir(parents=True, mode=0o700, exist_ok=True)
                new_file(target, raw, mode)
                observed = descriptor(target)
                need(all(observed[key] == row[key] for key in ("bytes", "sha256", "git_blob", "filesystem_mode")),
                     "Retained external evidence differs")
                copied.append({"source": row, "retained": observed})
            for row in rows:
                need(descriptor(Path(row["path"])) ==
                     {key: value for key, value in row.items() if key != "relative_path"},
                     "External evidence changed while retaining complete copies")
        record = {
            "schema": "p196.source-restoration.external-evidence-retention.v1",
            "status": "COMPLETE_OBSERVED_EXTERNAL_EVIDENCE_COPIED_NOT_ACCEPTED",
            "executed": True, "external_root_present": exists,
            "controller_commit": os.environ.get("GITHUB_SHA"),
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "source_root": str(EXTERNAL), "files": copied,
            "file_count": len(copied), "total_bytes": sum(row["source"]["bytes"] for row in copied),
            "omitted_duplicate_paths": list(OMITTED),
            "omission_scope": (
                "The workflow separately uploads the observed retained-wrapper ZIP or partial download. "
                "This receipt does not establish that upload success. Exact extracted-member namespaces "
                "and the recovered original ZIP are omitted as large duplicate custody: the wrapper contains "
                "the original source ZIP. Wrapper-intake and retained-recovery manifests preserve actual "
                "statuses, selected original ZIP identity, extraction observations and promotion accounting. "
                "The two declared recovery staging member namespaces may remain partial on failure; "
                "their bounded metadata remains retained here. "
                "This snapshot does not claim that a failed or partial intake passed, "
                "and it does not replace the separate full migrated workspace checkpoint."),
            "snapshot_scope": (
                "Complete stable bytes observed after the preceding workflow steps. "
                "Original success/failure statuses are preserved; this copy grants no component, "
                "native, final-workflow or publication acceptance."),
            "source_files_changed": False, "canonical_writes": 0, "native_runs": 0,
            "artifact_acquisitions": 0, "remote_ref_writes": 0, "main_publication": None}
        new_file(output / "manifest.json", encoded(record))
        print(json.dumps({"status": record["status"], "file_count": record["file_count"],
                          "total_bytes": record["total_bytes"],
                          "manifest": descriptor(output / "manifest.json")}, sort_keys=True))
        return 0
    except BaseException as error:
        failure = {
            "schema": "p196.source-restoration.external-evidence-retention.failure.v1",
            "status": "PARTIAL_EXTERNAL_EVIDENCE_RETAINED_NOT_ACCEPTED",
            "error": {"type": type(error).__name__, "message": str(error)[:2048]},
            "traceback": traceback.format_exc(), "owned_output": owned,
            "enumerated_files": rows, "copied_files": copied,
            "canonical_writes": 0, "native_runs": 0, "original_sources_modified": False}
        if owned:
            try:
                new_file(output / "failure.json", encoded(failure))
            except BaseException as evidence_error:
                failure["failure_receipt_error"] = type(evidence_error).__name__
        print(json.dumps({"status": failure["status"], "error": failure["error"],
                          "copied_files": len(copied)}, sort_keys=True), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
