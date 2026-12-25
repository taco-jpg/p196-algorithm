#!/usr/bin/env python3
"""Preserve the one completed or interrupted control invocation; execute no payload."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import time
import traceback
import urllib.request
import zipfile

REPO = "taco-jpg/p196-algorithm"
HERE = Path(__file__).resolve().parent
MAX_FILES = 1024
MAX_FILE_BYTES = 16 * 1024**2
MAX_TOTAL_BYTES = 64 * 1024**2
MAX_PUBLICATION_SECONDS = 900

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical_path(value):
    path = PurePosixPath(value)
    need(type(value) is str and value and not path.is_absolute() and "\\" not in value and
         not any(ord(c) < 32 for c in value) and path.as_posix() == value and
         all(part not in ("", ".", "..") for part in value.split("/")),
         "Unsafe original output path")
    return path

def immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return {"bytes": len(raw), "sha256": digest(raw)}

def dump(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    return immutable(path, raw)

def publish_blob(raw):
    # This is the only network operation: one immutable blob POST, with no retry.
    token = os.environ["P196_CONTROL_TOKEN"]
    body = json.dumps({"content": base64.b64encode(raw).decode("ascii"),
                       "encoding": "base64"}).encode()
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPO + "/git/blobs", data=body, method="POST",
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-first-projection-control-preservation"})
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
        result_raw = response.read(1024**2 + 1)
    need(len(result_raw) <= 1024**2, "Git response bound")
    result = json.loads(result_raw)
    expected = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    need(result.get("sha") == expected, "Published immutable Git blob differs")
    return expected

def original_members(out):
    members, total = [], 0
    expected_link = str(HERE / "payload" / "data" / "quotient_table.json")
    for directory, dirs, files in os.walk(out, topdown=True, followlinks=False):
        base = Path(directory)
        if base == out:
            dirs[:] = sorted(name for name in dirs if name != "retained")
        else:
            dirs.sort()
        for name in dirs:
            need(not (base / name).is_symlink(), "Symlink directory in control evidence")
        for name in sorted(files):
            path = base / name
            rel = path.relative_to(out).as_posix()
            canonical_path(rel)
            info = path.lstat()
            if stat.S_ISLNK(info.st_mode):
                target = os.readlink(path)
                need(rel == "controls/fixtures/table_symlink.json" and target == expected_link,
                     "Only the deliberate recorded symlink fixture is allowed")
                raw = os.fsencode(target)
                kind = "symlink"
            else:
                need(stat.S_ISREG(info.st_mode) and info.st_size <= MAX_FILE_BYTES,
                     "Unbounded or nonregular original evidence file")
                raw = path.read_bytes()
                need(len(raw) == info.st_size, "Original output changed during preservation")
                kind = "regular"
            total += len(raw)
            need(len(members) < MAX_FILES and total <= MAX_TOTAL_BYTES,
                 "Original control evidence bound")
            members.append({"path": rel, "kind": kind, "mode": info.st_mode,
                            "bytes": len(raw), "sha256": digest(raw), "raw": raw})
    return members

def main():
    out = Path(os.environ["RUNNER_TEMP"]).resolve() / "p196_first_z_rc_projection_controls"
    need(out.is_dir() and not out.is_symlink(), "Original coordinator output is absent")
    retained = out / "retained"
    need(not retained.exists() and not retained.is_symlink(),
         "The original control evidence has already been preserved")
    retained.mkdir()
    started = time.monotonic()
    summary = {"schema": "p196-first-projection-control-preservation-v1",
               "status": "STARTED", "native_queries": 0, "Lean_calls": 0,
               "checker_calls": 0, "control_invocations": 0,
               "old_controls_repeated": 0, "refs_changed": 0,
               "publication_is_immutable_git_blobs_only": True,
               "original_control_acceptance_not_inferred_from_preservation": True}
    dump(retained / "preservation_started.json", summary)
    code = 1
    try:
        members = original_members(out)
        inventory = [{k: v for k, v in row.items() if k != "raw"} for row in members]
        dump(retained / "original_file_inventory.json", {
            "schema": "p196-first-projection-control-output-inventory-v1",
            "member_count": len(inventory), "files": inventory,
            "symlinks": "Literal link text is retained; no target is traversed."})
        archive_path = retained / "original_control_run.zip"
        with zipfile.ZipFile(archive_path, "x", compression=zipfile.ZIP_STORED) as archive:
            for row in members:
                info = zipfile.ZipInfo(row["path"])
                info.create_system = 3
                info.external_attr = (row["mode"] & 0xFFFF) << 16
                info.compress_type = zipfile.ZIP_STORED
                archive.writestr(info, row["raw"])
        with archive_path.open("rb") as stream:
            archive_sha = hashlib.file_digest(stream, "sha256").hexdigest()
        summary["original_archive"] = {
            "path": "original_control_run.zip", "bytes": archive_path.stat().st_size,
            "sha256": archive_sha, "members": len(members)}
        dump(retained / "original_archive_pin.json", summary["original_archive"])
        published, cache = [], {}
        progress_path = retained / "publication_progress.jsonl"
        with progress_path.open("x") as progress:
            for row in members:
                need(time.monotonic() - started <= MAX_PUBLICATION_SECONDS,
                     "Bounded publication time exhausted; no retry")
                raw = row["raw"]
                key = (row["bytes"], row["sha256"])
                record = {k: v for k, v in row.items() if k != "raw"}
                if key not in cache:
                    cache[key] = publish_blob(raw)
                record["git_blob"] = cache[key]
                published.append(record)
                progress.write(json.dumps(record, sort_keys=True) + "\n")
                progress.flush()
                os.fsync(progress.fileno())
        archive_raw = archive_path.read_bytes()
        need(len(archive_raw) <= MAX_TOTAL_BYTES + 1024**2 and
             digest(archive_raw) == archive_sha, "Original archive changed")
        summary["original_archive"]["git_blob"] = publish_blob(archive_raw)
        publication = {
            "schema": "p196-first-projection-control-original-publication-v1",
            "source": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
            "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "original_archive": summary["original_archive"],
            "member_count": len(published), "files": published,
            "all_original_member_bytes_retained": True,
            "literal_symlink_fixture_preserved": True,
            "old_intakes_or_proofs_executed": 0, "control_invocations_by_publisher": 0}
        publication_pin = dump(retained / "original_publication.json", publication)
        publication_pin["git_blob"] = publish_blob(
            (retained / "original_publication.json").read_bytes())
        summary["publication"] = publication_pin
        report = next((r for r in members if r["path"] == "hosted_execution_report.json"), None)
        summary["original_coordinator_status"] = (
            json.loads(report["raw"])["status"] if report is not None else "ABSENT")
        summary["status"] = "PASS_ORIGINAL_PROJECTION_CONTROL_EVIDENCE_PRESERVATION"
        code = 0
    except BaseException as error:
        summary["status"] = "FAIL_ORIGINAL_PROJECTION_CONTROL_EVIDENCE_PRESERVATION"
        summary["error"] = {"type": type(error).__name__, "message": str(error),
                            "traceback": traceback.format_exc()}
    finally:
        summary["wall_seconds"] = time.monotonic()-started
        summary["exit_code"] = code
        dump(retained / "preservation_receipt.json", summary)
    print(json.dumps(summary, sort_keys=True))
    return code

if __name__ == "__main__":
    raise SystemExit(main())
