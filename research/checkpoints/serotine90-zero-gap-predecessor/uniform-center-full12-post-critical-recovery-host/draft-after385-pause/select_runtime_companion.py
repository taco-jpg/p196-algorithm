#!/usr/bin/env python3
"""Optional runtime custody only, after a complete primary upload; no native action."""
import hashlib
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import stat
import time

SCHEMA = "p196-uniform-center-full12-runtime-companion-selection-v1"
MARKER = "UNIFORM12_RUNTIME_COMPACT"
PRIMARY_DIRECTORY = "p196-uniform-center-full12-post-critical-recovery-evidence"
FINAL_DIRECTORY = "p196-uniform-center-full12-runtime-companion"
PARTIAL_DIRECTORY = "p196-uniform-center-full12-runtime-companion.partial"
COMPACT_MEMBER = "retained/compact320.zip"
BINDING_MEMBER = "primary-artifact-bindings.original.json"
COMPACT_RECORD = {
    "bytes": 622486777,
    "computed_git_blob": "23b23a543042e4c1725fe5554f66bb1b58b9f63f",
    "sha256": "5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3",
}
MAX_BINDING = 8388608
MAX_MANIFEST = 1048576
MAX_TOTAL = 1073741824
WALL_SECONDS = 180
JOB_WALL_SECONDS = 5400
UPLOAD_SECONDS = 300
JOB_MARGIN_SECONDS = 60
_started = time.monotonic()

def require(value, message):
    if not value:
        raise RuntimeError(message)

def tick():
    require(time.monotonic() - _started < WALL_SECONDS, "Companion deadline")

def root_path(text):
    p = Path(text)
    require(p.is_absolute() and not any(x in (".", "..") for x in p.parts),
            "Unsafe absolute root")
    require(p.is_dir() and not p.is_symlink() and p.resolve(strict=True) == p,
            "Redirected root")
    return p

def stable(s):
    return (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns,
            s.st_ctime_ns, s.st_nlink)

def read_file(path, maximum, keep=False, copy_to=None):
    tick()
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
            and 0 <= before.st_size <= maximum, "Unbounded or redirected regular file")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    output = None
    collected = [] if keep else None
    digest = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    count = 0
    try:
        require(stable(os.fstat(fd)) == stable(before), "Source changed before opening")
        if copy_to is not None:
            output = os.open(copy_to, os.O_WRONLY | os.O_CREAT | os.O_EXCL
                             | os.O_NOFOLLOW | os.O_CLOEXEC, 0o400)
        while True:
            tick()
            data = os.read(fd, 1048576)
            if not data:
                break
            count += len(data)
            require(count <= maximum and count <= before.st_size, "Source grew")
            digest.update(data)
            git.update(data)
            if keep:
                collected.append(data)
            if output is not None:
                view = memoryview(data)
                while view:
                    tick()
                    written = os.write(output, view)
                    require(written > 0, "Incomplete write")
                    view = view[written:]
        require(count == before.st_size and stable(os.fstat(fd)) == stable(before)
                and stable(path.lstat()) == stable(before), "Source changed during read")
        if output is not None:
            os.fsync(output)
    finally:
        os.close(fd)
        if output is not None:
            os.close(output)
    record = {"bytes": count, "computed_git_blob": git.hexdigest(),
              "sha256": digest.hexdigest()}
    if copy_to is not None:
        copied, _ = read_file(copy_to, maximum, keep=False)
        require(copied == record, "Copied original differs")
    return record, b"".join(collected) if keep else None

def original_json(raw):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique)

def identity(raw):
    return {"bytes": len(raw),
            "computed_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii")
                                             + b"\0" + raw).hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest()}

def new_bytes(path, raw):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL
                 | os.O_NOFOLLOW | os.O_CLOEXEC, 0o400)
    try:
        view = memoryview(raw)
        while view:
            tick()
            written = os.write(fd, view)
            require(written > 0, "Incomplete manifest write")
            view = view[written:]
        os.fsync(fd)
    finally:
        os.close(fd)
    observed, _ = read_file(path, len(raw))
    require(observed == identity(raw), "Manifest writeback differs")
    return observed

def output(name, value):
    require(name in ("selected", "directory") and isinstance(value, str)
            and "\n" not in value and "\r" not in value, "Unsafe output")
    target = os.environ["GITHUB_OUTPUT"]
    fd = os.open(target, os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        data = (name + "=" + value + "\n").encode("utf-8")
        require(os.write(fd, data) == len(data), "Incomplete workflow output")
    finally:
        os.close(fd)

def select():
    require(os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success",
            "Complete primary upload required")
    source = os.environ.get("GITHUB_SHA", "")
    run = os.environ.get("GITHUB_RUN_ID", "")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
    primary = os.environ.get("PRIMARY_ARTIFACT_ID", "")
    primary_digest = os.environ.get("PRIMARY_ARTIFACT_DIGEST", "")
    if primary_digest.startswith("sha256:"):
        primary_digest = primary_digest[7:]
    require(re.fullmatch("[0-9a-f]{40}", source) and run.isdecimal()
            and int(run) > 0 and attempt == "1" and primary.isdecimal()
            and int(primary) > 0 and re.fullmatch("[0-9a-f]{64}", primary_digest),
            "Unbound actual primary identity")
    tmp = root_path(os.environ["RUNNER_TEMP"])
    primary_root = root_path(str(tmp / PRIMARY_DIRECTORY))
    final = tmp / FINAL_DIRECTORY
    stage = tmp / PARTIAL_DIRECTORY
    require(not final.exists() and not final.is_symlink()
            and not stage.exists() and not stage.is_symlink(),
            "Owned companion destination already exists")
    require((primary_root / "retained").is_dir()
            and not (primary_root / "retained").is_symlink(), "Redirected compact parent")
    binding_record, binding_raw = read_file(primary_root / "artifact-bindings.json",
                                           MAX_BINDING, keep=True)
    b = original_json(binding_raw)
    require(b["schema"] == "p196-uniform-center-full12-post-critical-recovery-complete-custody-v1"
            and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and b["source_commit"] == source and str(b["run_id"]) == run
            and str(b["attempt"]) == attempt, "Wrong complete current custody")
    require(b["request_counts_known"] is True
            and b["request_counts"] == {"current_job_metadata_requests": 1,
                "parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1}
            and b["unverified_diagnostic_files"] == {} and b["custody_errors"] == []
            and b["fallback_upload_paths"] == [], "Incomplete primary custody")
    require(b["whole_current_critical_verified"] is True
            and b["retained_compact320_verified"] is True
            and b["retained_compact320_member"] == COMPACT_MEMBER
            and b["retained_compact320_record"] == COMPACT_RECORD
            and b["files"][COMPACT_MEMBER] == COMPACT_RECORD,
            "Exact immutable compact320 required")
    require(type(b["files"]) is dict and len(b["files"]) == b["copied_files"]
            and 0 < len(b["files"]) <= 8192
            and b["collector_provider_requests"] == 0
            and b["collector_native_processes"] == 0
            and b["native_acceptance_claimed_by_collector"] is False,
            "Wrong original binding scope")
    metadata_root = root_path(str(primary_root / "metadata"))
    metadata_record, metadata_raw = read_file(metadata_root / "current-jobs.original.json",
                                               MAX_BINDING, keep=True)
    require(metadata_record == b["files"]["metadata/current-jobs.original.json"],
            "Original current-job metadata differs from complete primary custody")
    jobs = original_json(metadata_raw)
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
            "One original current job is required for the optional budget")
    job = jobs["jobs"][0]
    require(job["run_id"] == int(run) and job["head_sha"] == source
            and job["workflow_name"] == os.environ.get("GITHUB_WORKFLOW")
            and job["name"] == "Uniform centered one module one full12 endpoint",
            "Current optional step cannot use another job clock")
    stamp = job["started_at"]
    require(type(stamp) is str and stamp.endswith("Z"),"Exact original job start is required")
    start = datetime.fromisoformat(stamp[:-1]+"+00:00")
    elapsed = datetime.now(timezone.utc).timestamp()-start.timestamp()
    require(0 <= elapsed <= JOB_WALL_SECONDS-WALL_SECONDS-UPLOAD_SECONDS-JOB_MARGIN_SECONDS,
            "Omit optional companion: insufficient unchanged job time for selection and upload")
    needed = COMPACT_RECORD["bytes"] + binding_record["bytes"] + MAX_MANIFEST
    require(needed <= MAX_TOTAL and shutil.disk_usage(tmp).free >= needed + 67108864,
            "Insufficient bounded companion storage")
    stage.mkdir(mode=0o700)
    (stage / "retained").mkdir(mode=0o700)
    copied_compact, _ = read_file(primary_root / COMPACT_MEMBER, COMPACT_RECORD["bytes"],
                                  copy_to=stage / COMPACT_MEMBER)
    require(copied_compact == COMPACT_RECORD, "Compact bytes differ")
    copied_binding = new_bytes(stage / BINDING_MEMBER, binding_raw)
    require(copied_binding == binding_record, "Original primary binding differs")
    selector_record, _ = read_file(Path(__file__), 65536)
    selected_source = "source/research__checkpoints__serotine90-zero-gap-predecessor__uniform-center-full12-post-critical-recovery-host__select_runtime_companion.py"
    require(b["files"][selected_source] == selector_record,
            "Exact selected selector source must be preserved by the primary")
    manifest = {
        "schema": SCHEMA, "status": "COMPLETE_RUNTIME_CUSTODY_ONLY_NO_NATIVE_ADMISSION",
        "source_commit": source, "run_id": int(run), "attempt": 1,
        "workflow_name": os.environ.get("GITHUB_WORKFLOW"),
        "job_key": os.environ.get("GITHUB_JOB"),
        "primary_artifact_id": int(primary), "primary_artifact_sha256": primary_digest,
        "primary_binding_record": binding_record,
        "selector_record": selector_record,
        "files": {COMPACT_MEMBER: copied_compact, BINDING_MEMBER: copied_binding},
        "payload_files": 2, "complete_artifact_regular_files": 3,
        "payload_bytes": copied_compact["bytes"] + copied_binding["bytes"],
        "archive_manifest_member": "selection.json",
        "archive_prefix": "",
        "selection_wall_limit_seconds": WALL_SECONDS,
        "selection_byte_limit": MAX_TOTAL,
        "provider_requests": 0, "native_processes": 0,
        "native_admission": False, "new_mathematical_credit": 0,
        "whole_primary_unchanged": True, "partial_primary_claimed": False,
        "role": "Exact existing runtime carrier with retained project-object custody; no project-object installation or proof admission."
    }
    raw = (json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    require(len(raw) <= MAX_MANIFEST and manifest["payload_bytes"] + len(raw) <= MAX_TOTAL,
            "Complete selection bound")
    manifest_record = new_bytes(stage / "selection.json", raw)
    require(sorted(p.relative_to(stage).as_posix() for p in stage.rglob("*") if p.is_file())
            == sorted([COMPACT_MEMBER, BINDING_MEMBER, "selection.json"]),
            "Unexpected companion file")
    require(not any(p.is_symlink() for p in stage.rglob("*")), "Redirected selected file")
    require(read_file(primary_root / "artifact-bindings.json", MAX_BINDING)[0] == binding_record,
            "Original primary binding changed")
    tick()
    os.rename(stage, final)
    output("directory", str(final))
    tick()
    output("selected", "true")
    return {"status": "SELECTED_COMPLETE_RUNTIME_COMPANION",
            "primary_artifact_id": int(primary), "manifest_record": manifest_record,
            "compact_record": COMPACT_RECORD, "primary_binding_record": binding_record,
            "complete_artifact_regular_files": 3,
            "complete_uncompressed_bytes": manifest["payload_bytes"] + len(raw),
            "provider_requests": 0, "native_processes": 0,
            "native_acceptance": False, "primary_retained": True}

def main():
    try:
        result = select()
    except BaseException as error:
        result = {"status": "OMITTED_NO_RUNTIME_COMPANION",
                  "failure": {"type": type(error).__name__, "message": str(error)[:1000]},
                  "primary_retained": True, "native_acceptance_changed": False,
                  "provider_requests": 0, "native_processes": 0,
                  "partial_owned_directory_may_remain_unuploaded": True}
    print(MARKER + " " + json.dumps(result, sort_keys=True, separators=(",", ":")), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
