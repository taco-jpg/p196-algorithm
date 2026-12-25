#!/usr/bin/env python3
"""Export the pinned 11 original Pair45 ZIP blobs and selected-path context without source or ref changes."""
import argparse
import contextlib
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import stat
import struct
import subprocess
import sys
import time

REQUEST_ID = {
    "git_blob": "07f6ba74bda43764822f5b6ebd13859a1068144f",
    "bytes": 19276,
    "sha256": "4af4685c64cba71661fc48219f3ef013b7a62024f2278bc0bad511d05759e269",
}
ROOTS = {
    "12dc1755e0a2c2ae3a585de7df88a44a18bb52bf": "27da79c65d06bcb5d377fe3bb16cf72ab4e144bb",
}
CONTEXT_TREES = {
    "": "27da79c65d06bcb5d377fe3bb16cf72ab4e144bb",
    "reports": "f2179f39e673a224b56528d3a3259184f21f9627",
    "reports/research": "742915c765390d3c0ce93cd8aac2ddbe5a864a44",
    "reports/research/AAECPair45FiniteAccepted149": "297888f2ff2cd8750aef8718a341e265afdb0680",
    "reports/research/AAECPair45FiniteAccepted149/evidence": "a2ddbd7d0f9d0d60739618f1d89b662fd42111f1",
    "reports/research/AAECPair45Finite149ReportIntake01": "f18574e9538f1759e84b0e26b3e1824fabb459f5",
}
CONTROL_PARENT_COMMIT = "51d779c98950e1e2fcc7fee4a09c4aac9fa4cfff"
CONTROL_PARENT_TREE = "f3bc9234efe2523848e00fbaba391dd07f80dbc6"
CONTROL_PATH = "docs/audit/migrations/source-transport/pair45-eleven-context-export"
COUNT, TOTAL, DEADLINE = 11, 4421292, 360
OID = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")


class ExportError(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise ExportError(message)


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def write_json(path, value):
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("w", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def regular(path):
    need(path.resolve(strict=True) == path.absolute(), "Symlink or noncanonical file path")
    info = path.stat()
    need(stat.S_ISREG(info.st_mode), "Expected a regular file")
    return info


def digest(path, blob=False):
    info = regular(path)
    sha = hashlib.sha256()
    git = hashlib.sha1()
    if blob:
        git.update(b"blob " + str(info.st_size).encode("ascii") + b"\0")
    count = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(1024 * 1024)
            if not block:
                break
            count += len(block)
            sha.update(block)
            if blob:
                git.update(block)
    need(count == info.st_size and path.stat().st_size == count, "File changed during hashing")
    result = {"bytes": count, "sha256": sha.hexdigest()}
    if blob:
        result["git_blob"] = git.hexdigest()
        result["mode"] = "100755" if info.st_mode & 0o111 else "100644"
    return result


def direct_directory(path):
    need(path.resolve(strict=True) == path.absolute() and path.is_dir(),
         "Expected a direct existing directory")
    return path.absolute()


def relative_path(value):
    need(isinstance(value, str) and value.endswith(".zip") and (
        value.startswith("reports/research/AAECPair45FiniteAccepted149/evidence/")
        or value == "reports/research/AAECPair45Finite149ReportIntake01/ASSEMBLY_RECORDS.zip"),
        "Source path is outside the selected original ZIP scope")
    need(not any(ord(ch) < 32 for ch in value) and "\\" not in value and ":" not in value,
         "Unsafe source path")
    need(all(part not in ("", ".", "..") for part in value.split("/")), "Noncanonical source path")
    need(not PurePosixPath(value).is_absolute(), "Absolute source path")
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate request JSON key")
        result[key] = value
    return result


def load_request(path):
    actual = digest(path, blob=True)
    need({key: actual[key] for key in REQUEST_ID} == REQUEST_ID, "Pinned request identity differs")
    raw = path.read_bytes()
    request = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    need(request["schema"] == "p196-exact-original-source-context-missing-objects-v1", "Request schema differs")
    need({row["commit"]: row["tree"] for row in request["original_source_roots"]} == ROOTS,
         "Original source roots differ")
    raw_commits = request["required_original_raw_commits"]
    need(type(raw_commits) is list and len(raw_commits) == 1, "Original raw commit count differs")
    need({row["sha"]: row["expected_tree"] for row in raw_commits} == ROOTS,
         "Original raw commit identities or trees differ")
    need(all(row["type"] == "commit" and row["bytes"] is None and row["sha256"] is None
             and row["ancestry_export_required"] is False for row in raw_commits),
         "Original raw commit observation or ancestry scope differs")
    raw_trees = request["required_original_raw_trees"]
    need(request["context_scope"] == "SELECTED_PATH_CONTEXT"
         and request["requested_raw_tree_count"] == len(CONTEXT_TREES), "Tree context scope differs")
    need(type(raw_trees) is list and len(raw_trees) == len(CONTEXT_TREES),
         "Original raw tree count differs")
    need({row["source_path"]: row["sha"] for row in raw_trees} == CONTEXT_TREES,
         "Selected-path raw tree identities differ")
    need(all(row["type"] == "tree" and row["source_commit"] in ROOTS
             and row["bytes"] is None and row["sha256"] is None
             and row["scope"] == "SELECTED_PATH_CONTEXT"
             and row["expected_mode"] == (None if row["source_path"] == "" else "040000")
             for row in raw_trees), "Raw tree observation or membership scope differs")
    objects = request["objects"]
    need(type(objects) is list and len(objects) == COUNT, "Request object count differs")
    need(request["requested_object_count"] == COUNT and request["requested_raw_bytes"] == TOTAL,
         "Request totals differ")
    seen, pairs = set(), set()
    selected = []
    for row in objects:
        need(row["type"] == "blob" and OID.fullmatch(row["sha"]), "Non-blob or malformed object")
        need(row["sha"] not in seen, "Duplicate requested object")
        seen.add(row["sha"])
        need(type(row["bytes"]) is int and row["bytes"] > 0, "Invalid original byte count")
        need(isinstance(row["sha256"], str) and HEX64.fullmatch(row["sha256"]),
             "Malformed declared original ZIP SHA256")
        bindings = row["original_bindings"]
        need(type(bindings) is list and len(bindings) == 1, "Expected exactly one original binding")
        for binding in bindings:
            need(ROOTS.get(binding["source_commit"]) == binding["source_tree"], "Binding root differs")
            relative_path(binding["source_path"])
            need(binding["mode"] == "100644", "Unexpected original mode")
        chosen = dict(bindings[0])
        pair = (chosen["source_commit"], chosen["source_path"])
        need(pair not in pairs, "Duplicate selected source path")
        pairs.add(pair)
        selected.append({**row, "selected_binding": chosen})
    need(sum(row["bytes"] for row in selected) == TOTAL, "Original raw byte total differs")
    need(request["requested_original_binding_count"] == COUNT
         and sum(len(row["original_bindings"]) for row in selected) == COUNT,
         "Original binding count differs")
    need(not seen.intersection(request["already_acquired_payloads"]["must_not_reexport"]),
         "Request overlaps an already acquired payload")
    return request, raw, selected


def stop_group(process):
    if process.poll() is not None:
        return
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=5)
        return
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait(timeout=5)


class Commands:
    def __init__(self, evidence, work):
        self.evidence, self.work = evidence, work
        self.logs = evidence / "commands"
        self.logs.mkdir()
        self.records = []
        self.deadline = time.monotonic() + DEADLINE
        executable = shutil.which("git")
        need(executable is not None, "Git is unavailable")
        self.git_executable = str(Path(executable).resolve(strict=True))
        self.environment = {
            "PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "TMPDIR": str(work), "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_TERMINAL_PROMPT": "0", "GIT_NO_LAZY_FETCH": "1",
            "GIT_NO_REPLACE_OBJECTS": "1", "GIT_OPTIONAL_LOCKS": "0",
            "GIT_ALLOW_PROTOCOL": "",
        }
        self.prefix = [
            self.git_executable, "--no-pager", "--no-replace-objects", "--literal-pathspecs",
            "-c", "protocol.allow=never", "-c", "core.hooksPath=" + os.devnull,
            "-c", "maintenance.auto=false", "-c", "gc.auto=0",
        ]

    def run(self, argv, *, timeout=60, stdin=None, stdout=None, stdout_limit=1048576):
        remaining = self.deadline - time.monotonic()
        need(remaining > 0, "Whole exporter deadline exceeded")
        limit = min(float(timeout), remaining)
        number = len(self.records) + 1
        out = stdout if stdout is not None else self.logs / ("%03d.stdout" % number)
        err = self.logs / ("%03d.stderr" % number)
        record_path = self.logs / ("%03d.json" % number)
        record = {
            "number": number, "argv": argv, "cwd": str(self.work),
            "started_at_utc": utc(), "timeout_seconds": limit,
            "stdin": str(stdin) if stdin is not None else None,
            "stdout_path": str(out), "stderr_path": str(err),
            "status": "running", "returncode": None, "timed_out": False,
        }
        self.records.append(record)
        write_json(record_path, record)
        process, error = None, None
        started = time.monotonic()
        try:
            with contextlib.ExitStack() as stack:
                incoming = stack.enter_context(stdin.open("rb")) if stdin is not None else subprocess.DEVNULL
                outgoing = stack.enter_context(out.open("xb"))
                errors = stack.enter_context(err.open("xb"))
                try:
                    process = subprocess.Popen(
                        argv, cwd=self.work, env=self.environment, stdin=incoming,
                        stdout=outgoing, stderr=errors, start_new_session=True)
                    try:
                        process.wait(timeout=limit)
                    except subprocess.TimeoutExpired:
                        record["timed_out"] = True
                        error = "Command deadline exceeded"
                        stop_group(process)
                finally:
                    if process is not None and process.poll() is None:
                        stop_group(process)
                    outgoing.flush()
                    errors.flush()
                    os.fsync(outgoing.fileno())
                    os.fsync(errors.fileno())
        except Exception as problem:
            error = type(problem).__name__ + ": " + str(problem)
        finally:
            record["finished_at_utc"] = utc()
            record["wall_seconds"] = time.monotonic() - started
            record["returncode"] = process.returncode if process is not None else None
            for key, path in (("stdout", out), ("stderr", err)):
                record[key] = digest(path) if path.is_file() else {"missing": True}
            if record.get("stdout", {}).get("bytes", 0) > stdout_limit:
                error = "Command stdout exceeded its exact scope bound"
            record["status"] = "passed" if error is None and record["returncode"] == 0 else "failed"
            record["error"] = error
            write_json(record_path, record)
        need(record["status"] == "passed", "Command %03d failed; original logs are retained" % number)
        return out

    def git(self, repository, arguments, **options):
        return self.run(self.prefix + ["-C", str(repository)] + arguments, **options)

    def new_store(self, name, template):
        store = self.work / name
        need(not store.exists(), "Isolated object store already exists")
        self.run(self.prefix + [
            "init", "--bare", "--object-format=sha1", "--template=" + str(template),
            "--initial-branch=unused", str(store)])
        need(not (store / "objects/info/alternates").exists()
             and not (store / "objects/info/http-alternates").exists(), "Unexpected object alternates")
        need(self.objects(store) == {}, "Fresh isolated object store is not empty")
        return store

    def objects(self, repository):
        output = self.git(repository, [
            "cat-file", "--batch-all-objects",
            "--batch-check=%(objectname) %(objecttype) %(objectsize)"])
        result = {}
        for line in output.read_text(encoding="ascii").splitlines():
            fields = line.split()
            need(len(fields) == 3 and OID.fullmatch(fields[0]), "Malformed object enumeration")
            need(fields[0] not in result, "Duplicate enumerated object")
            need(fields[2].isdigit(), "Malformed enumerated object size")
            result[fields[0]] = {"type": fields[1], "bytes": int(fields[2])}
        return result


def bind_source(commands, repository, commit, tree, rows):
    roots = commands.git(repository, ["rev-parse", "HEAD", "HEAD^{tree}"]).read_text(
        encoding="ascii").splitlines()
    need(roots == [commit, tree], "Source checkout HEAD or tree differs")
    expected = {
        row["selected_binding"]["source_path"]: ("100644", "blob", row["sha"]) for row in rows
    }
    output = commands.git(repository, [
        "ls-tree", "-r", "-z", "--full-tree", commit, "--", *sorted(expected)])
    actual = {}
    for entry in output.read_bytes().split(b"\0"):
        if not entry:
            continue
        header, path = entry.split(b"\t", 1)
        fields = header.decode("ascii").split()
        decoded = path.decode("utf-8")
        need(len(fields) == 3 and decoded not in actual, "Malformed or duplicate tree entry")
        actual[decoded] = tuple(fields)
    need(actual == expected, "Selected source commit/path/mode/blob bindings differ")
    input_path = commands.evidence / ("source-" + commit + "-objects.txt")
    input_path.write_bytes("".join(row["sha"] + "\n" for row in sorted(rows, key=lambda r: r["sha"])).encode("ascii"))
    output = commands.git(repository, [
        "cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)"], stdin=input_path)
    metadata = {}
    for line in output.read_text(encoding="ascii").splitlines():
        fields = line.split()
        need(len(fields) == 3 and OID.fullmatch(fields[0]) and fields[2].isdigit(),
             "A requested original blob is not already hydrated")
        need(fields[0] not in metadata, "Duplicate source object metadata")
        metadata[fields[0]] = {"type": fields[1], "bytes": int(fields[2])}
    need(metadata == {row["sha"]: {"type": "blob", "bytes": row["bytes"]} for row in rows},
         "Hydrated source blob types or sizes differ")
    return {"commit": commit, "tree": tree, "selected_binding_count": len(rows),
            "selected_paths": sorted(expected), "head_and_tree_observed": True,
            "selected_path_bindings_observed": True, "hydrated_metadata": metadata}


def export(args):
    evidence = direct_directory(args.evidence_dir)
    manifest_path = evidence / "export-manifest.json"
    manifest = {
        "schema": "p196.exact-original-pair45-eleven-context-export.v1",
        "status": "running", "started_at_utc": utc(),
        "request_expected": REQUEST_ID,
        "requested_object_count": COUNT, "requested_raw_bytes": TOTAL,
        "original_request_binding_count": COUNT, "selected_binding_count": COUNT,
        "unselected_request_binding_count": 0,
        "unselected_binding_runtime_verification": "not-applicable; every requested binding is selected",
        "original_sha256_expectation": "All 11 original manifest SHA256 declarations must match genuine raw ZIP bytes.",
        "raw_commit_scope": "One genuine original raw commit body outside the blob pack; no ancestry export.",
        "context_scope": "SELECTED_PATH_CONTEXT",
        "raw_tree_scope": "Six genuine selected-path raw trees outside the blob pack; no full tree closure.",
        "additional_original_trees": [],
        "failed_verification_stdout_custody": "Pending verification stdout remains under pending-verification/ on failure.",
        "source_contexts": [], "objects": [], "additional_original_commits": [], "errors": [],
        "whole_command_phase_deadline_seconds": DEADLINE,
        "source_or_remote_ref_mutation": False,
        "collector_or_auditor_execution": False, "native_execution": False,
        "native_acceptance": "not-assessed",
        "provider_job_acceptance": "requires-completed-provider-receipt",
    }
    commands, work, owned = None, None, False
    write_json(manifest_path, manifest)
    try:
        need(OID.fullmatch(args.controller_commit) is not None, "Malformed controller commit")
        need(HEX64.fullmatch(args.helper_sha256) is not None, "Malformed approved helper digest")
        control = direct_directory(args.control_root)
        sources = direct_directory(args.sources_root)
        work = args.work_dir.absolute().parent.resolve(strict=True) / args.work_dir.name
        need(work.name not in ("", ".", ".."), "Unsafe work directory")
        for protected in (control, sources, evidence):
            need(not work.is_relative_to(protected) and not protected.is_relative_to(work),
                 "Work directory overlaps protected input or evidence")
        for protected in (control, sources):
            need(not evidence.is_relative_to(protected) and not protected.is_relative_to(evidence),
                 "Evidence directory overlaps source checkouts")
        need(args.request.absolute() == control / CONTROL_PATH / "request.json",
             "Request path differs from the controller leaf")
        need(Path(__file__).resolve(strict=True) == control / CONTROL_PATH / "export_original_blobs.py",
             "Executed helper path differs from the controller leaf")
        request, request_raw, selected = load_request(args.request)
        (evidence / "request.json").write_bytes(request_raw)
        control_files = {
            path: digest(control / path, blob=True) for path in (
                ".github/workflows/subject-migration.yml",
                CONTROL_PATH + "/export_original_blobs.py",
                CONTROL_PATH + "/request.json")
        }
        need(control_files[CONTROL_PATH + "/export_original_blobs.py"]["sha256"] == args.helper_sha256,
             "Approved helper digest differs")
        need(all(value["mode"] == "100644" for value in control_files.values()),
             "Controller source file mode differs")
        manifest["request_observed"] = digest(evidence / "request.json", blob=True)
        manifest["controller_files"] = control_files
        manifest["controller_expected_commit"] = args.controller_commit
        manifest["execution"] = {
            key: os.environ.get(key) for key in (
                "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID",
                "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")
        }
        marker_text = "p196-pair45-eleven-work-v1\n" + args.controller_commit + "\n" + (
            os.environ.get("GITHUB_RUN_ID", "")) + "\n" + os.environ.get("GITHUB_RUN_ATTEMPT", "") + "\n"
        work.mkdir(mode=0o700)
        owned = True
        (work / "ownership.txt").write_text(marker_text, encoding="utf-8")
        commands = Commands(evidence, work)
        version = commands.run(commands.prefix + ["--version"]).read_text(encoding="utf-8").strip()
        manifest["git_version"] = version
        controller_roots = commands.git(control, ["rev-parse", "HEAD", "HEAD^{tree}"]).read_text(
            encoding="ascii").splitlines()
        need(len(controller_roots) == 2 and controller_roots[0] == args.controller_commit,
             "Actual controller HEAD differs")
        need(OID.fullmatch(controller_roots[1]), "Malformed controller tree")
        control_rows = [
            {"sha": value["git_blob"], "bytes": value["bytes"],
             "selected_binding": {"source_path": path}}
            for path, value in control_files.items()
        ]
        manifest["controller"] = bind_source(
            commands, control, args.controller_commit, controller_roots[1], control_rows)
        parents = commands.git(control, ["show", "-s", "--no-notes", "--format=%P", "HEAD"]).read_text(
            encoding="ascii").split()
        need(parents == [CONTROL_PARENT_COMMIT], "Controller does not have the sole approved parent")
        need(commands.git(control, ["rev-parse", CONTROL_PARENT_COMMIT + "^{tree}"]).read_text(
            encoding="ascii").strip() == CONTROL_PARENT_TREE, "Approved controller parent tree differs")
        manifest["controller_parent"] = {
            "commit": CONTROL_PARENT_COMMIT, "tree": CONTROL_PARENT_TREE,
            "sole_parent_observed": True, "raw_body_exported": False,
        }
        write_json(manifest_path, manifest)
        repositories = {}
        for commit, tree in ROOTS.items():
            repository = direct_directory(sources / commit[:4])
            repositories[commit] = repository
            rows = [row for row in selected if row["selected_binding"]["source_commit"] == commit]
            manifest["source_contexts"].append(bind_source(commands, repository, commit, tree, rows))
            write_json(manifest_path, manifest)
            original_commit_path = evidence / ("original-" + commit + ".commit")
            commands.git(repository, ["cat-file", "commit", commit],
                         stdout=original_commit_path, stdout_limit=1048576)
            original_commit_raw = original_commit_path.read_bytes()
            original_commit_oid = hashlib.sha1(
                b"commit " + str(len(original_commit_raw)).encode("ascii") + b"\0" + original_commit_raw).hexdigest()
            need(original_commit_oid == commit, "Original raw commit identity differs")
            need(original_commit_raw.split(b"\n", 1)[0] == b"tree " + tree.encode("ascii"),
                 "Original raw commit tree header differs")
            original_commit_observed = {
                "bytes": len(original_commit_raw), "sha256": hashlib.sha256(original_commit_raw).hexdigest()
            }
            need(digest(original_commit_path) == original_commit_observed, "Original commit bytes changed")
            need(commands.git(repository, ["rev-parse", commit + "^{tree}"]).read_text(
                encoding="ascii").strip() == tree, "Original raw commit tree differs")
            manifest["additional_original_commits"].append({
                "path": original_commit_path.name, "type": "commit", "git_object": original_commit_oid,
                "tree": tree, **original_commit_observed,
                "bytes_expected_by_original_request": False,
                "sha256_expected_by_original_request": False,
                "authorization": "The exact unchanged request requires this original raw commit body.",
                "included_in_blob_pack": False, "source_head_and_tree_observed": True,
                "parent_or_tree_closure_exported": False,
            })
            write_json(manifest_path, manifest)
        need(len(manifest["additional_original_commits"]) == 1, "Original raw commit export is incomplete")
        source_commit = next(iter(ROOTS))
        repository = repositories[source_commit]
        for source_path, tree_oid in CONTEXT_TREES.items():
            if source_path:
                membership = commands.git(repository, [
                    "ls-tree", "-z", "--full-tree", source_commit, "--", source_path]).read_bytes()
                expected_entry = ("040000 tree " + tree_oid + "\t" + source_path).encode("utf-8") + b"\0"
                need(membership == expected_entry, "Selected-path original tree membership differs")
            else:
                need(tree_oid == ROOTS[source_commit], "Original root tree differs")
            tree_path = evidence / ("original-tree-" + tree_oid + ".tree")
            commands.git(repository, ["cat-file", "tree", tree_oid],
                         stdout=tree_path, stdout_limit=1048576)
            tree_raw = tree_path.read_bytes()
            observed_oid = hashlib.sha1(
                b"tree " + str(len(tree_raw)).encode("ascii") + b"\0" + tree_raw).hexdigest()
            need(observed_oid == tree_oid, "Genuine original raw tree identity differs")
            tree_identity = {"bytes": len(tree_raw), "sha256": hashlib.sha256(tree_raw).hexdigest()}
            need(digest(tree_path) == tree_identity, "Original raw tree bytes changed")
            manifest["additional_original_trees"].append({
                "path": tree_path.name, "type": "tree", "git_object": observed_oid,
                "source_commit": source_commit, "source_path": source_path,
                "mode": None if source_path == "" else "040000", **tree_identity,
                "included_in_blob_pack": False, "scope": "SELECTED_PATH_CONTEXT",
                "original_path_binding_observed": True,
                "bytes_expected_by_original_request": False,
                "sha256_expected_by_original_request": False,
                "source_command_number": commands.records[-1]["number"],
            })
            write_json(manifest_path, manifest)
        need(len(manifest["additional_original_trees"]) == len(CONTEXT_TREES),
             "Original selected-path tree export is incomplete")
        template = work / "empty-template"
        template.mkdir()
        store = commands.new_store("pack-store.git", template)
        verifier = commands.new_store("verify-store.git", template)
        raw_directory = evidence / "raw-objects"
        raw_directory.mkdir()
        expected_objects = {row["sha"]: {"type": "blob", "bytes": row["bytes"]} for row in selected}
        observed_by_oid = {}
        for row in sorted(selected, key=lambda value: value["sha"]):
            oid = row["sha"]
            binding = row["selected_binding"]
            raw = raw_directory / (oid + ".blob")
            commands.git(repositories[binding["source_commit"]], ["cat-file", "blob", oid],
                         stdout=raw, stdout_limit=row["bytes"])
            source_command = commands.records[-1]["number"]
            identity = digest(raw, blob=True)
            need(identity["git_blob"] == oid and identity["bytes"] == row["bytes"]
                 and identity["sha256"] == row["sha256"],
                 "Original raw ZIP identity, size, or declared SHA256 differs")
            stored = commands.git(store, ["hash-object", "-t", "blob", "-w", "--stdin"], stdin=raw)
            need(stored.read_text(encoding="ascii").strip() == oid, "Isolated blob write identity differs")
            observation = {
                "git_blob": oid, "type": "blob", "expected_bytes": row["bytes"],
                "observed_bytes": identity["bytes"], "observed_sha256": identity["sha256"],
                "expected_sha256": row["sha256"], "sha256_expected_by_original_request": True,
                "selected_binding_observed": binding,
                "original_bindings_preserved": row["original_bindings"],
                "source_command_number": source_command,
                "original_raw_stdout_path": str(raw),
            }
            observed_by_oid[oid] = observation
            manifest["objects"].append(observation)
            write_json(manifest_path, manifest)
        need(commands.objects(store) == expected_objects, "Isolated source object set differs")
        need(sum(row["observed_bytes"] for row in manifest["objects"]) == TOTAL,
             "Observed original raw byte total differs")
        input_path = evidence / "requested-objects.txt"
        input_path.write_bytes("".join(oid + "\n" for oid in sorted(expected_objects)).encode("ascii"))
        manifest["pack_input"] = {"path": input_path.name, **digest(input_path),
                                  "explicit_object_count": COUNT, "revision_traversal": False}
        pack = evidence / "objects.pack"
        commands.git(store, [
            "pack-objects", "--stdout", "--window=0", "--depth=0", "--no-reuse-delta",
            "--no-reuse-object", "--threads=1", "--compression=6"],
            timeout=180, stdin=input_path, stdout=pack, stdout_limit=TOTAL + 1048576)
        pack_before = digest(pack)
        with pack.open("rb") as stream:
            header = stream.read(12)
        need(len(header) == 12 and header[:4] == b"PACK", "Pack header is malformed")
        version, object_count = struct.unpack(">II", header[4:])
        need(version == 2 and object_count == COUNT, "Pack version or object count differs")
        need(commands.objects(verifier) == {}, "Import destination is no longer empty")
        commands.git(verifier, ["index-pack", "--stdin", "--strict", "--threads=1"],
                     timeout=180, stdin=pack)
        need(commands.objects(verifier) == expected_objects, "Imported object set, types, or sizes differ")
        indices = list((verifier / "objects/pack").glob("*.idx"))
        need(len(indices) == 1, "Fresh import did not produce exactly one pack index")
        inspection = commands.git(verifier, ["verify-pack", "-v", str(indices[0])], timeout=180)
        non_delta = {}
        for line in inspection.read_text(encoding="ascii").splitlines():
            fields = line.split()
            if fields and OID.fullmatch(fields[0]):
                need(len(fields) == 5 and fields[1] == "blob" and fields[2].isdigit(),
                     "Pack contains a delta or non-blob entry")
                need(fields[0] not in non_delta, "Duplicate pack entry")
                non_delta[fields[0]] = {"type": fields[1], "bytes": int(fields[2])}
        need(non_delta == expected_objects, "Exact full-blob pack entry set differs")
        verification_raw = evidence / "pending-verification"
        verification_raw.mkdir()
        for oid in sorted(expected_objects):
            check = verification_raw / (oid + ".blob")
            commands.git(verifier, ["cat-file", "blob", oid],
                         stdout=check, stdout_limit=expected_objects[oid]["bytes"])
            identity = digest(check, blob=True)
            original = observed_by_oid[oid]
            need(identity["git_blob"] == oid and identity["bytes"] == original["observed_bytes"]
                 and identity["sha256"] == original["observed_sha256"],
                 "Imported original blob digest differs")
            need(check.read_bytes() == (raw_directory / (oid + ".blob")).read_bytes(),
                 "Imported raw bytes differ from the retained source bytes")
            original["fresh_store_verification"] = {
                "git_blob": identity["git_blob"], "bytes": identity["bytes"],
                "observed_sha256": identity["sha256"], "raw_bytes_equal": True,
                "command_number": commands.records[-1]["number"],
            }
            check.unlink()
            write_json(manifest_path, manifest)
        verification_raw.rmdir()
        need(digest(pack) == pack_before, "Pack changed during fresh-store validation")
        for commit, tree in ROOTS.items():
            roots = commands.git(repositories[commit], ["rev-parse", "HEAD", "HEAD^{tree}"]).read_text(
                encoding="ascii").splitlines()
            need(roots == [commit, tree], "Original source checkout identity changed")
        need(commands.git(control, ["rev-parse", "HEAD", "HEAD^{tree}"]).read_text(
            encoding="ascii").splitlines() == controller_roots, "Controller checkout identity changed")
        for path, original in control_files.items():
            need(digest(control / path, blob=True) == original, "Controller source body changed")
        for original_commit in manifest["additional_original_commits"]:
            need(digest(evidence / original_commit["path"]) == {
                "bytes": original_commit["bytes"], "sha256": original_commit["sha256"]
            }, "Original raw commit body changed before export completion")
        for original_tree in manifest["additional_original_trees"]:
            need(digest(evidence / original_tree["path"]) == {
                "bytes": original_tree["bytes"], "sha256": original_tree["sha256"]
            }, "Original raw tree body changed before export completion")
        manifest["pack"] = {
            "path": "objects.pack", **pack_before, "format_version": version,
            "object_count": COUNT, "object_type": "blob", "delta_entries": 0,
            "fresh_empty_store_import": "passed", "exact_object_set": True,
            "all_raw_payload_roundtrips_equal": True,
            "contains_commits_trees_tags_or_unrequested_blobs": False,
        }
        manifest["binary_stdout_custody"] = (
            "The exact 11 original opaque ZIP stdout bodies are retained in the verified objects.pack. "
            "Temporary source copies are removed only after complete fresh-store byte comparisons. "
            "Command records retain original stream sizes and digests; textual stdout and stderr remain raw."
        )
        for oid in sorted(expected_objects):
            (raw_directory / (oid + ".blob")).unlink()
        raw_directory.rmdir()
        manifest["status"] = "passed"
    except Exception as error:
        manifest["status"] = "failed"
        manifest["errors"].append(type(error).__name__ + ": " + str(error))
    finally:
        if commands is not None:
            manifest["commands"] = commands.records
        if owned:
            try:
                need(work is not None and not work.is_symlink(), "Owned work directory became a symlink")
                marker = work / "ownership.txt"
                regular(marker)
                need(marker.read_text(encoding="utf-8") == marker_text, "Work ownership marker differs")
                shutil.rmtree(work)
                manifest["isolated_work_removed"] = True
            except Exception as error:
                manifest["status"] = "failed"
                manifest["errors"].append("work cleanup: " + type(error).__name__ + ": " + str(error))
        else:
            manifest["isolated_work_created"] = False
        manifest["observed_original_object_count"] = len(manifest["objects"])
        manifest["fresh_store_verified_object_count"] = sum(
            "fresh_store_verification" in row for row in manifest["objects"])
        manifest["finished_at_utc"] = utc()
        write_json(manifest_path, manifest)
    print(json.dumps({
        "status": manifest["status"], "request_git_blob": REQUEST_ID["git_blob"],
        "observed_original_object_count": manifest["observed_original_object_count"],
        "fresh_store_verified_object_count": manifest["fresh_store_verified_object_count"],
        "pack": manifest.get("pack"), "additional_original_commits": manifest["additional_original_commits"],
        "additional_original_trees": manifest["additional_original_trees"],
        "context_scope": "SELECTED_PATH_CONTEXT",
        "errors": manifest["errors"],
        "native_acceptance": "not-assessed",
    }, sort_keys=True), flush=True)
    return 0 if manifest["status"] == "passed" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("control-root", "sources-root", "request", "evidence-dir", "work-dir"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--controller-commit", required=True)
    parser.add_argument("--helper-sha256", required=True)
    args = parser.parse_args()
    return export(args)


if __name__ == "__main__":
    raise SystemExit(main())
