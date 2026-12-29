#!/usr/bin/env python3
"""Exact policy and data validation for one isolated fourteen-module run."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat

MIB = 1024 * 1024
GIB = 1024 * MIB
REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = "1417407400"
ACTOR_ID = "128518157"
BRANCH = "maintenance/subject-migration-isolated-k-four-unit-four301"
PARENT = "682d49d01b369983335b0ed353319161e884b9f0"
PROJECT_COMMIT = "78147e95f45fe5cc15e26f446ab09c424e88172b"
PROJECT_TREE = "73eda3b9ef4df08b368119cf554453ee7198faaf"
PROJECT_SUBTREE = "ca40880b126895c377792447e71b25be08cc0855"
PROJECT_ROOT = "reproduction/orbit196/nongrowth-windows/k-four-unit-four"
FENCES = {"assembly": 32, "transport": 34, "organization": 38}
LIMITS = {"job_minutes": 360, "runtime_seconds": 1200,
          "verification_seconds": 18000, "test_seconds": 120,
          "parent_TERM_seconds": 20, "parent_KILL_seconds": 5,
          "captured_stream_bytes": 4*MIB, "process_limit": 4096,
          "asset_bytes": 343842845, "asset_HTTP_seconds": 600,
          "metadata_HTTP_seconds": 45, "metadata_bytes": MIB,
          "archive_members": 65536, "archive_expanded_bytes": 8*GIB,
          "archive_member_bytes": GIB, "runtime_inventory_bytes": 16*MIB,
          "project_bundle_bytes": 4*MIB, "evidence_files": 1024,
          "evidence_bytes": 3*GIB, "original_Actions_ZIP": 0,
          "original_Actions_LOG": 0, "active_7492_runs": 0}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def strict_json(raw):
    def pairs(items):
        out = {}
        for k, v in items:
            need(k not in out, "Duplicate JSON key")
            out[k] = v
        return out
    def reject(value):
        raise ValueError("Non-finite JSON number")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=reject)

def bytes_identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def no_symlink(path):
    path = Path(path).absolute()
    for p in [path, *path.parents]:
        need(not p.is_symlink(), "Symlink path")
    return path

def read_exact(path, limit):
    path = no_symlink(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and
             0 <= before.st_size <= limit, "Regular single-link bounded file")
        chunks, total = [], 0
        while True:
            block = os.read(fd, 1024*1024)
            if not block:
                break
            total += len(block)
            need(total <= limit, "File exceeded read bound")
            chunks.append(block)
        after = os.fstat(fd)
        named = path.stat(follow_symlinks=False)
        fields = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_nlink)
        need(fields(before) == fields(after) == fields(named) and total == before.st_size,
             "File changed while read")
        return b"".join(chunks)
    finally:
        os.close(fd)

def file_identity(path, limit):
    path = no_symlink(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and
             0 <= before.st_size <= limit, "Regular single-link bounded identity")
        sha, git = hashlib.sha256(), hashlib.sha1()
        git.update(b"blob " + str(before.st_size).encode() + b"\0")
        total = 0
        while True:
            block = os.read(fd, 1024*1024)
            if not block:
                break
            total += len(block)
            need(total <= limit, "File identity exceeded bound")
            sha.update(block)
            git.update(block)
        after, named = os.fstat(fd), path.stat(follow_symlinks=False)
        fields = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_nlink)
        need(fields(before) == fields(after) == fields(named) and total == before.st_size,
             "File changed during hashing")
        return {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
    finally:
        os.close(fd)

def write_new(path, raw):
    path = no_symlink(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(bytes_identity(read_exact(path, len(raw))) == bytes_identity(raw),
         "Whole new file readback")
    return bytes_identity(raw)

def write_json(path, value, maximum=16*MIB):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    need(len(raw) <= maximum, "JSON output bound")
    return write_new(path, raw)

def safe_path(value):
    need(isinstance(value, str) and value and "\\" not in value and
         "\0" not in value and "\n" not in value and "\r" not in value,
         "Invalid relative path")
    path = PurePosixPath(value)
    need(not path.is_absolute() and value == path.as_posix() and
         all(p not in ("", ".", "..") for p in value.split("/")), "Noncanonical path")
    return path

def utc(value):
    need(isinstance(value, str) and value.endswith("Z"), "UTC timestamp required")
    return dt.datetime.fromisoformat(value[:-1] + "+00:00")

def identity_shape(value):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"},
         "Complete identity required")
    need(type(value["bytes"]) is int and value["bytes"] >= 0, "Exact byte count")
    for key, count in (("sha256", 64), ("git_blob", 40)):
        need(isinstance(value[key], str) and len(value[key]) == count and
             all(c in "0123456789abcdef" for c in value[key]), "Exact lowercase digest")
    return value

def validate_context(env, event):
    need(env.get("GITHUB_ACTIONS") == "true", "GitHub job required")
    need(env.get("GITHUB_REPOSITORY") == REPOSITORY and
         env.get("GITHUB_REPOSITORY_ID") == REPOSITORY_ID, "Repository identity")
    need(env.get("GITHUB_ACTOR_ID") == ACTOR_ID and
         env.get("GITHUB_RUN_ATTEMPT") == "1", "Exact actor and first attempt")
    need(env.get("GITHUB_EVENT_NAME") == "push" and
         env.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Exact push branch")
    need(event.get("created") is False and event.get("deleted") is False and
         event.get("forced") is False and event.get("before") == PARENT and
         event.get("after") == env.get("GITHUB_SHA"), "Single nonforce expected-parent update")
    need(event.get("repository", {}).get("id") == int(REPOSITORY_ID), "Event repository")

def validate_controls(manifest, source, inputs, authority, source_pin, input_pin, now):
    need(source.get("schema") == "p196.isolated14.Root-SOURCE.v1" and
         source.get("status") == "PASS_SOURCE" and source.get("root_agent") == 301,
         "Genuine bound Root SOURCE required")
    need(source.get("manifest") == manifest["_identity"] and
         source.get("subject") == manifest["subject"] and
         source.get("runtime_provenance") == manifest["runtime_provenance"],
         "SOURCE exact current manifest and subject")
    identity_shape(source.get("independent_review"))
    identity_shape(source.get("SOURCE_packet"))
    need(inputs.get("schema") == "p196.isolated14.Root-INPUT.v1" and
         inputs.get("status") == "PASS_INPUT" and inputs.get("root_agent") == 301,
         "Genuine bound Root INPUT required")
    need(inputs.get("subject") == manifest["subject"] and
         inputs.get("bundle") == manifest["bundle"] and
         inputs.get("runtime_provenance") == manifest["runtime_provenance"] and
         inputs.get("Root_physical_adoption") == manifest["Root_physical_adoption"],
         "INPUT exact current complete subject provenance")
    need(inputs.get("official_asset_provenance_policy") ==
         "exact-official-asset-and-source-plus-three-runtime-pins-before-project",
         "Explicit official-runtime provenance admission")
    need(authority.get("schema") == "p196.isolated14.Root-authority.v1" and
         authority.get("enabled") is True and authority.get("root_agent") == 301,
         "Inert authority or wrong issuer")
    need(authority.get("source_review") == source_pin and
         authority.get("input_review") == input_pin and
         authority.get("subject") == manifest["subject"], "Authority exact SOURCE/INPUT subject")
    need(authority.get("branch") == BRANCH and authority.get("expected_parent") == PARENT and
         authority.get("activation") == "one-inert-seed-then-one-nonforce-CAS" and
         authority.get("one_activation") is True, "Finite separate activation")
    need(authority.get("ownership_fences") == FENCES and
         authority.get("owner_agent") == 301, "Current ownership fences")
    receipts = authority.get("ownership_receipts")
    need(isinstance(receipts, dict) and set(receipts) == set(FENCES), "Three genuine ownership receipts")
    for pin in receipts.values():
        identity_shape(pin)
    start, end = utc(authority.get("not_before")), utc(authority.get("expires_at"))
    need(start <= now < end and 0 < (end-start).total_seconds() <= 7*3600,
         "Fresh finite authority")
    need(authority.get("limits") == LIMITS and authority.get("run_attempt") == 1,
         "Exact reviewed limits and attempt")
    need(authority.get("allow_original_Actions_requests") is False and
         authority.get("allow_ref_writes") is False and
         authority.get("allow_active_7492_execution") is False,
         "Separate isolated scope only")

def validate_bundle(bundle, manifest):
    need(bundle.get("schema") == "p196.isolated14.subject-bundle.v1", "Subject schema")
    need(bundle.get("project_commit") == PROJECT_COMMIT and
         bundle.get("project_tree") == PROJECT_TREE and
         bundle.get("project_subtree") == PROJECT_SUBTREE and
         bundle.get("project_root") == PROJECT_ROOT, "Exact adopted project")
    need(bundle.get("Root_adoption") == manifest["Root_physical_adoption"], "Actual adoption join")
    rows = bundle.get("files")
    need(isinstance(rows, list) and len(rows) == 56, "Exact56-file subject")
    result = {}
    for row in rows:
        path = str(safe_path(row["path"]))
        need(path not in result and row.get("mode") == "100644", "Distinct regular subject file")
        raw = row["complete_utf8"].encode("utf-8")
        need(bytes_identity(raw) == identity_shape(row["identity"]), "Complete subject body identity")
        result[path] = raw
    need(bytes_identity(result["verify.py"]) == manifest["project_verifier"] and
         bytes_identity(result["SOURCE-MANIFEST.json"]) == manifest["project_manifest"],
         "Exact reviewed executable and manifest")
    project = strict_json(result["SOURCE-MANIFEST.json"])
    need(len(project["modules"]) == 14 and len(project["audits"]) == 12,
         "Exact14 compile/replay and12 imported audits")
    expected = {row["path"]: row["identity"] for row in project["files"]}
    need(set(result) == set(expected) | {"verify.py", "SOURCE-MANIFEST.json"},
         "Complete subject file universe")
    for path, pin in expected.items():
        need(bytes_identity(result[path]) == pin, "Project manifest file identity")
    return result

def validate_asset(metadata, expected):
    fields = {"id", "name", "size", "created_at", "updated_at", "state",
              "content_type", "url", "browser_download_url"}
    need(all(metadata.get(k) == expected[k] for k in fields), "Exact official release asset metadata")
    need(metadata.get("digest") == expected["published_digest"], "Published digest status changed")
    need(metadata.get("uploader", {}).get("id") == 41898282, "Official release uploader")
    return True

def clean_environment(home):
    return {"PATH": "/usr/bin:/bin", "HOME": str(home), "LANG": "C.UTF-8",
            "LC_ALL": "C.UTF-8", "TZ": "UTC", "PYTHONDONTWRITEBYTECODE": "1"}

def check_phase_time(authority, now, seconds):
    need((utc(authority["expires_at"])-now).total_seconds() > seconds + 30,
         "Insufficient genuine authority for the complete bounded phase")

def validate_verification(receipt, manifest, library, project_output):
    need(receipt.get("passed") is True and
         receipt.get("status") == "COMPLETE_ISOLATED_PROJECT_VERIFICATION" and
         receipt.get("error") is None, "Actual complete isolated verification required")
    need(all(receipt.get(k) is True for k in
             ("source_unchanged", "runtime_unchanged", "library_unchanged")),
         "Exact source and runtime unchanged")
    need(receipt.get("active_canonical_verification") is False and
         receipt.get("global_mathematical_acceptance") is False, "No active/global promotion")
    expected = ["00-version"] + ["compile-" + str(i).zfill(2) for i in range(14)] + \
               ["replay-" + str(i).zfill(2) for i in range(14)] + \
               ["audit-" + str(i).zfill(2) for i in range(12)]
    commands = receipt["commands"]
    need([r["label"] for r in commands] == expected, "Exact ordered 41-command domain")
    for row in commands:
        need(row["returncode"] == 0 and row["timed_out"] is False and
             row["overflow"] is False and row["complete_streams"] is True and
             row["cleanup_complete"] is True and row["exception"] is None,
             "Actual complete zero-exit native command")
    observations = receipt["axiom_observations"]
    need(len(observations) == 26 and
         [(r["phase"], r["module"]) for r in observations] ==
         [("compile", r["module"]) for r in manifest["modules"]] +
         [("imported-audit", r["module"]) for r in manifest["audits"]],
         "Separate 14-source and12-imported-audit observation domains")
    for name in ("library-before.json", "library-after.json"):
        raw = read_exact(project_output/name, 16*MIB)
        need(strict_json(raw) == library, "Fresh project library equals exact official archive library")
    objects = strict_json(read_exact(project_output/"objects.json", MIB))
    need(len(objects) == 52, "Complete fresh52-object custody")
    for path, pin in objects.items():
        safe_path(path)
        need(file_identity(project_output/"objects"/path, GIB) == pin,
             "Whole fresh native object identity")
    need(sum(p["bytes"] for p in objects.values()) <= 2*GIB, "Original object-total limit")
    return True
