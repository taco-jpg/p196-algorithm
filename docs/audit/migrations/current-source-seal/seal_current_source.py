#!/usr/bin/env python3
"""Seal complete current source without executing Lean; retain original DATA."""
from __future__ import annotations
import argparse
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

PACKAGE = Path(__file__).resolve().parent
NATIVE = PACKAGE / "native"
REPOSITORY = "taco-jpg/p196-algorithm"
CANDIDATE = {"commit": "b1e3256cd05f573762fefa5334cecea0c20a0251",
             "tree": "b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6"}
TYPED = {"bytes": 5144304, "sha256": "9eba6511a3a280f1558f12d1833e4b3288b939f98ff81efc733571b321913a7d",
         "git_blob": "7b8bd222ce5571ff68af872de878f1709eed2008"}
TYPED_NATIVE_MANIFEST = {"bytes": 7280, "sha256": "109879fbd283718bf261af9c351f837086e2ef12a9f6aa36f6be190c0c39b1aa",
                         "git_blob": "cb93acb28acfccc13dd3167f00d643c377325802"}
NATIVE_MANIFEST = {"bytes": 7280, "sha256": "88212c5d622a99afc4ea0ddbae0017254ffd9b387fdc5655cdfe84f46e384c2b",
                   "git_blob": "ae820a92f08179bfa35d42a58a275ee2cc0d117d"}
PHASE = "current-source-seal"
MAX_FILE, MAX_RESPONSE, MAX_TOTAL = 16 << 20, 24 << 20, 64 << 20
SHARD, MAX_SHARDS = 256 << 10, 64
HTTP_SECONDS, RETENTION_SECONDS = 30, 240
SUBPROCESS_CAPTURE_LIMIT = 8 << 20
ROOT_TASK = "p196-final-physical-migration-union-assembly-20261225"
FIXED = ("job-started.json", "source-tree-before.bin", "seal-receipt.json",
         "final-binding.json", "binding-shards.json",
         "current-source-seal.json", "current-source-seal.log",
         "failed-subprocess.json", "failed-subprocess.stdout.bin",
         "failed-subprocess.stderr.bin")


def need(value, message):
    if not value:
        raise ValueError(message)


def parse(raw):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, "Duplicate JSON key")
            value[key] = item
        return value
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _v: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def stamp(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def read(path, maximum=MAX_FILE):
    path = Path(path)
    need(all(p.is_dir() and not p.is_symlink() for p in path.parents),
         "Data path traverses a nonregular parent")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum, "Unbounded or nonregular data")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    try:
        need(stamp(os.fstat(fd)) == stamp(before), "Data changed on open")
        blocks, size = [], 0
        while True:
            block = os.read(fd, min(65536, maximum + 1 - size))
            if not block:
                break
            size += len(block)
            need(size <= maximum and size <= before.st_size, "Data grew during read")
            blocks.append(block)
        need(size == before.st_size and stamp(os.fstat(fd)) == stamp(before) == stamp(path.lstat()),
             "Data changed during complete read")
        return b"".join(blocks)
    finally:
        os.close(fd)


def bound(path, expected, maximum=MAX_FILE):
    raw = read(path, maximum)
    need(pin(raw) == expected, "Exact source or DATA differs: " + Path(path).name)
    return raw


def write(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    need(path.parent.is_dir() and not path.parent.is_symlink(), "Unsafe output directory")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(read(path) == raw, "Complete output readback differs")
    return pin(raw)


def external(root, directory):
    root, directory = Path(root).resolve(strict=True), Path(directory).resolve(strict=True)
    temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    need(directory.is_dir() and not directory.is_symlink()
         and directory.is_relative_to(temp) and not directory.is_relative_to(root),
         "Evidence must be outside the candidate in RUNNER_TEMP")
    return root, directory


def provider():
    names = ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_EVENT_NAME",
             "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB",
             "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE")
    value = {name: os.environ[name] for name in names}
    need(os.environ.get("GITHUB_ACTIONS") == "true"
         and value["GITHUB_REPOSITORY"] == REPOSITORY and value["GITHUB_EVENT_NAME"] == "push"
         and value["GITHUB_RUN_ATTEMPT"] == "1" and value["GITHUB_JOB"] == "seal"
         and re.fullmatch(r"[1-9][0-9]*", value["GITHUB_RUN_ID"])
         and re.fullmatch(r"[0-9a-f]{40}", value["GITHUB_SHA"])
         and value["P196_CANDIDATE_COMMIT"] == CANDIDATE["commit"]
         and value["P196_CANDIDATE_TREE"] == CANDIDATE["tree"],
         "Actual provider or candidate differs")
    event = parse(read(Path(os.environ["GITHUB_EVENT_PATH"]), 2 * 1024 * 1024))
    need(event.get("created") is True and event.get("deleted") is False
         and event.get("before") == "0" * 40 and event.get("after") == value["GITHUB_SHA"]
         and event.get("ref") == value["GITHUB_REF"],
         "Read-only seal requires the first-created exact controller push")
    return value


def authenticate():
    raw = read(PACKAGE / "seal-source-manifest.json", 65536)
    need(hashlib.sha256(raw).hexdigest() == os.environ.get("P196_SEAL_MANIFEST_SHA256"),
         "Seal manifest differs from workflow pin")
    manifest = parse(raw)
    need(manifest.get("schema") == "p196.current-source-seal.source-manifest.v1",
         "Unsupported seal source manifest")
    expected_paths = {"seal_current_source.py", "native-source-manifest.json", "native/final_full_gate.py",
                      "native/prepare_runtime.py", "native/compiler_policy_transition.py",
                      "native/test_compiler_policy_transition.py", "native/literal_audit_validation.py",
                      "native/workflow.yml.in", "native/report_validation.py", "native/run_phase.py",
                      "native/vendor/check_composed_evidence.py", "native/vendor/registry_fragments.py",
                      "workflow.yml.in"}
    need(set(manifest["files"]) == expected_paths, "Exact seal source universe differs")
    for name, expected_pin in manifest["files"].items():
        bound(PACKAGE / name, expected_pin, 2 * 1024 * 1024)
    need(not list(PACKAGE.rglob("*.pyc")) and not list(PACKAGE.rglob("__pycache__")),
         "Unexpected control bytecode")
    native_manifest = parse(bound(PACKAGE / "native-source-manifest.json", NATIVE_MANIFEST))
    native_files = native_manifest["files"]
    need(len(native_files) == 10 and {row["path"] for row in native_files} ==
         {name[7:] for name in expected_paths if name.startswith("native/")},
         "Native SOURCE universe differs")
    for row in native_files:
        need(manifest["files"]["native/" + row["path"]] ==
             {key: row[key] for key in ("bytes", "sha256", "git_blob")},
             "Native SOURCE pin propagation differs")
    return pin(raw), native_manifest


def authorize():
    manifest_pin, native_manifest = authenticate()
    raw = read(PACKAGE / "seal-authorization.json", 65536)
    need(hashlib.sha256(raw).hexdigest() == os.environ.get("P196_SEAL_AUTHORIZATION_SHA256"),
         "Genuine seal authorization differs from the workflow pin")
    auth, actual = parse(raw), provider()
    need(auth.get("schema") == "p196.current-source-seal.root-authorization.v1"
         and auth.get("status") == "ROOT_AUTHORIZED_READ_ONLY_SOURCE_SEAL"
         and auth.get("executor") == "301" and auth.get("assembly_task") == ROOT_TASK
         and auth.get("assembly_fence") == 16
         and auth.get("transport_task") == "p196-final-immutable-base-transport-closure-20261225"
         and auth.get("transport_fence") == 18
         and auth.get("source_manifest") == manifest_pin
         and auth.get("native_source_manifest") == NATIVE_MANIFEST
         and auth.get("candidate") == CANDIDATE and auth.get("typed_inventory") == TYPED
         and auth.get("branch") == actual["GITHUB_REF"]
         and re.fullmatch(r"refs/heads/maintenance/current-source-seal-[A-Za-z0-9_-]+", auth["branch"])
         and auth.get("single_run") is True and auth.get("attempt") == 1
         and auth.get("native_execution_allowed") is False and auth.get("cache_acceptance") is False
         and auth.get("candidate_ref_updates_allowed") is False
         and auth.get("custody_ref_template") == "refs/heads/maintenance/current-source-seal-data-{run_id}-1"
         and auth.get("task_lease_and_execution_authorization_are_distinct") is True,
         "Root authorization does not bind this exact DATA operation")
    for name in ("root_source_approval", "root_input_approval"):
        item = auth.get(name)
        need(type(item) is dict and set(item) == {"bytes", "sha256", "git_blob"}
             and type(item["bytes"]) is int and 0 < item["bytes"] <= 1024 * 1024
             and re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
             and re.fullmatch(r"[0-9a-f]{40}", item["git_blob"]),
             "Actual Root approval remains unbound")
    lower, upper = (dt.datetime.fromisoformat(auth[name])
                    for name in ("not_before_utc", "execution_expires_at_utc"))
    current = dt.datetime.now(dt.timezone.utc)
    need(lower.tzinfo is not None and upper.tzinfo is not None and lower <= current <= upper
         and 0 < (upper - lower).total_seconds() <= 3600,
         "Finite read-only seal authorization is invalid or expired")
    return auth, pin(raw), actual, native_manifest


def load_gate(native_manifest):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(NATIVE))
    import final_full_gate as gate
    need({row["path"]: {key: row[key] for key in ("bytes", "sha256")} for row in native_manifest["files"]}
         == gate.control_identity(), "Loaded native control identity differs")
    return gate


def git_typed(raw):
    rows = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        metadata, name = record.split(b"\t", 1)
        mode, kind, blob = metadata.decode("ascii").split()
        path = name.decode("utf-8", "strict")
        need(path not in rows and kind == "blob" and mode in ("100644", "100755", "120000"),
             "Unsupported or repeated tracked tuple")
        rows[path] = {"mode": mode, "blob": blob}
    return rows


def verify_typed_tree(gate, root, expected):
    need(gate.run_git(root, "rev-parse", "--show-toplevel").decode().strip() == str(root)
         and gate.run_git(root, "rev-parse", "HEAD^{commit}").decode().strip() == CANDIDATE["commit"]
         and gate.run_git(root, "rev-parse", "HEAD^{tree}").decode().strip() == CANDIDATE["tree"],
         "Actual source root, commit or tree differs")
    need(not gate.run_git(root, "status", "--porcelain=v1", "--untracked-files=all"),
         "Source checkout is not clean")
    raw = gate.run_git(root, "ls-tree", "-r", "-z", "--full-tree", "HEAD")
    need(len(raw) <= MAX_FILE and git_typed(raw) ==
         {name: {"mode": item["mode"], "blob": item["blob"]} for name, item in expected.items()},
         "Complete actual typed Git tree differs before source hashing")
    cache = root / "lean/.lake"
    need(not cache.exists() and not cache.is_symlink(),
         "Source sealing must not use or create a project cache")
    return raw


def make_shards(directory, raw):
    need(raw.isascii() and raw.endswith(b"\n"), "Canonical binding must be literal ASCII JSON with final LF")
    rows, offset = [], 0
    while offset < len(raw):
        need(len(rows) < MAX_SHARDS, "Binding shard count exceeds the finite bound")
        end = min(len(raw), offset + SHARD)
        if end < len(raw):
            end = raw.rfind(b"\n", offset, end) + 1
            need(end > offset, "A binding line exceeds the fixed shard size")
        name = "binding-shards/part-%03d.txt" % len(rows)
        body = raw[offset:end]
        rows.append({"path": name, "offset": offset, "end": end,
                     "identity": write(directory / name, body)})
        offset = end
    need(b"".join(read(directory / row["path"], SHARD) for row in rows) == raw,
         "Complete literal shard reconstruction differs")
    index = {"schema": "p196.current-source-seal.literal-shards.v1", "whole_path": "final-binding.json",
             "whole_identity": pin(raw), "parts": rows, "reconstruction": "Concatenate exact part bytes by offset",
             "source_identity_only": True, "native_acceptance": False}
    write(directory / "binding-shards.json", encoded(index))
    return index


def retain_subprocess_failure(directory, error):
    """Retain one failed captured command without changing its result."""
    streams = {"stdout": error.stdout, "stderr": error.stderr}
    need(all(type(body) is bytes for body in streams.values()),
         "Failed command did not expose both original binary streams")
    need(sum(len(body) for body in streams.values()) <= SUBPROCESS_CAPTURE_LIMIT,
         "Complete failed-command streams exceed their retained-byte bound")
    command = error.cmd
    need(type(command) in (list, tuple) and 0 < len(command) <= 64
         and all(type(value) is str and len(value.encode("utf-8")) <= 4096 for value in command)
         and sum(len(value.encode("utf-8")) for value in command) <= 16384,
         "Failed command argv exceeds its finite identity bound")
    need(type(error.returncode) is int and error.returncode != 0,
         "Captured command failure has no actual nonzero return code")
    record = {"schema": "p196.current-source-seal.failed-subprocess.v1",
              "status": "ORIGINAL_COMMAND_FAILED",
              "argv": list(command), "returncode": error.returncode,
              "aggregate_capture_limit": SUBPROCESS_CAPTURE_LIMIT,
              "streams": {}, "complete_original_streams": False,
              "native_executed": False, "binding_adoptable_for_input_review": False}
    for name, body in streams.items():
        path = "failed-subprocess." + name + ".bin"
        record["streams"][name] = {"path": path, "identity": write(directory / path, body)}
    record["complete_original_streams"] = True
    record_pin = write(directory / "failed-subprocess.json", encoded(record))
    # The separate binary files are authoritative; the phase log also retains
    # every original byte between explicit identity-bearing stream delimiters.
    sys.stdout.flush()
    sys.stderr.flush()
    for name, body in streams.items():
        header = {"failed_subprocess_stream": name, "identity": pin(body),
                  "original_returncode": error.returncode}
        for block in (b"\n" + encoded(header), body,
                      b"\nEND_FAILED_SUBPROCESS_" + name.upper().encode("ascii") + b"\n"):
            need(sys.stderr.buffer.write(block) == len(block),
                 "Original diagnostic log stream write was incomplete")
        sys.stderr.buffer.flush()
    return {"record": record_pin, "streams": record["streams"],
            "complete_original_streams": True, "original_log_stream_write_completed": True}


def seal(root, directory):
    root, directory = external(root, directory)
    receipt = {"schema": "p196.current-source-seal.actual-receipt.v1", "status": "RUNNING",
               "candidate": CANDIDATE, "typed_inventory": TYPED, "started_at": dt.datetime.now(dt.timezone.utc).isoformat(),
               "native_executed": False, "source_mutated": False, "native_acceptance": False,
               "binding": None, "binding_adoptable_for_input_review": False}
    try:
        _auth, auth_pin, actual, native_manifest = authorize()
        receipt.update(provider=actual, authorization=auth_pin, native_source_manifest=NATIVE_MANIFEST,
                       typed_inventory_native_source_manifest=TYPED_NATIVE_MANIFEST)
        typed_raw = bound(PACKAGE / "typed-inventory.json", TYPED)
        typed = parse(typed_raw)
        need(typed["schema"] == "p196.complete-current-typed-inventory.v1"
             and typed["candidate"] == CANDIDATE and typed["native_SOURCE_manifest"] == TYPED_NATIVE_MANIFEST
             and typed["counts"] == {"tracked_files": 21477, "known_sha256_paths": 20724,
                                    "missing_sha256_paths": 753, "missing_sha256_blobs": 660},
             "Complete reviewed typed inventory differs")
        expected = typed["entries"]
        need(len(expected) == 21477, "Complete typed population differs")
        gate = load_gate(native_manifest)
        before = verify_typed_tree(gate, root, expected)
        receipt["source_tree_before"] = write(directory / "source-tree-before.bin", before)
        # The original strict seal calls unchanged clean_inventory and source_state.
        binding = gate.seal(root, CANDIDATE["commit"], CANDIDATE["tree"],
                            directory / "final-binding.json", gate.policy_guard.CACHE_EPOCH)
        observed = binding["source"]["tracked_inventory"]
        need(set(observed) == set(expected), "Complete observed path domain differs")
        known, missing, missing_blobs = 0, 0, set()
        for name, item in expected.items():
            row = observed[name]
            need(all(row[key] == item[key] for key in ("mode", "blob", "bytes")),
                 "Actual complete source tuple differs: " + name)
            if item["sha256"] is None:
                missing += 1
                missing_blobs.add(item["blob"])
            else:
                known += 1
                need(row["sha256"] == item["sha256"], "Known complete source hash differs: " + name)
        need((known, missing, len(missing_blobs)) == (20724, 753, 660),
             "Known and newly measured hash populations differ")
        for key, value in typed["native_expected"].items():
            need(binding["source"]["counts"][key] == value, "Actual native census differs: " + key)
        need(verify_typed_tree(gate, root, expected) == before, "Actual typed source tree changed")
        gate.assert_source(root, binding)
        authorize()
        binding_raw = read(directory / "final-binding.json")
        need(parse(binding_raw) == binding, "Complete sealed binding changed")
        shards = make_shards(directory, binding_raw)
        receipt.update(status="COMPLETE_SOURCE_SEALED_NO_NATIVE_EXECUTION",
                       binding=pin(binding_raw), source_counts=binding["source"]["counts"],
                       known_sha256_verified=known, missing_sha256_paths_measured=missing,
                       missing_sha256_blobs_measured=len(missing_blobs),
                       source_state_sha256=gate.fingerprint(binding["source"]),
                       binding_shards=pin(read(directory / "binding-shards.json")),
                       literal_shard_count=len(shards["parts"]),
                       binding_adoptable_for_input_review=True)
        print(json.dumps({"status": receipt["status"], "binding": receipt["binding"],
                          "source_counts": receipt["source_counts"], "native_acceptance": False}, sort_keys=True))
        return 0
    except BaseException as error:
        receipt.update(status="FAILED_NO_BINDING_ADMITTED", error_type=type(error).__name__,
                       error=str(error)[:2000], binding_adoptable_for_input_review=False)
        if isinstance(error, subprocess.CalledProcessError):
            receipt["failed_subprocess"] = {"complete_original_streams": False,
                "observed_stdout_bytes": len(error.stdout) if type(error.stdout) is bytes else None,
                "observed_stderr_bytes": len(error.stderr) if type(error.stderr) is bytes else None,
                "original_returncode": error.returncode}
            try:
                receipt["failed_subprocess"].update(retain_subprocess_failure(directory, error))
            except BaseException as capture_error:
                receipt["failed_subprocess"].update(
                    capture_error_type=type(capture_error).__name__,
                    capture_error=str(capture_error)[:2000])
        raise
    finally:
        receipt["finished_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
        write(directory / "seal-receipt.json", encoded(receipt))


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def retain(directory):
    directory = Path(directory).resolve(strict=True)
    need(directory.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)),
         "Retention directory differs from RUNNER_TEMP")
    auth, auth_pin, actual, _native_manifest = authorize()
    token = os.environ.pop("P196_GIT_DATA_TOKEN", "")
    need(token and "\n" not in token and "\r" not in token, "Missing narrow Git DATA token")
    deadline, journal = time.monotonic() + RETENTION_SECONDS, []
    response_total = 0
    opener = urllib.request.build_opener(NoRedirect())
    result = {"schema": "p196.current-source-seal.retention.v1", "status": "RUNNING",
              "provider": actual, "candidate": CANDIDATE, "authorization": auth_pin,
              "binding_adoptable_for_input_review": False, "native_acceptance": False,
              "ref": None, "commit": None, "tree": None, "journal": journal}

    def api(method, path, value=None, allowed=(200,)):
        nonlocal response_total
        remaining = deadline - time.monotonic()
        need(remaining > 1, "Finite DATA retention deadline exhausted")
        need(method in ("GET", "POST") and path.startswith("/git/"),
             "Only bounded ordinary Git DATA endpoints are admitted")
        body = encoded(value) if value is not None else None
        need(body is None or len(body) <= MAX_RESPONSE, "Git request exceeds its finite bound")
        url = "https://api.github.com/repos/" + REPOSITORY + path
        request = urllib.request.Request(url, data=body, method=method,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json",
                     "User-Agent": "p196-current-source-seal"})
        row = {"method": method, "path": path, "request": pin(body) if body else None,
               "status": None, "response": None}
        journal.append(row)
        try:
            try:
                response = opener.open(request, timeout=min(HTTP_SECONDS, remaining))
            except urllib.error.HTTPError as error:
                response = error
            with response:
                status = response.status
                raw = response.read(MAX_RESPONSE + 1)
            need(len(raw) <= MAX_RESPONSE, "Git response exceeds its finite bound")
            response_total += len(raw)
            need(response_total <= MAX_TOTAL, "Aggregate Git responses exceed their bound")
            row.update(status=status, response=pin(raw))
            need(status in allowed, "Git DATA HTTP status differs: " + str(status))
            return status, parse(raw)
        except BaseException as error:
            row["error_type"] = type(error).__name__
            raise

    def upload(raw, role):
        expected = pin(raw)
        need(len(raw) <= MAX_FILE, "Retained original exceeds its file bound")
        _status, created = api("POST", "/git/blobs",
                              {"encoding": "base64", "content": base64.b64encode(raw).decode()}, (201,))
        need(created.get("sha") == expected["git_blob"], "Created Git blob identity differs")
        _status, readback = api("GET", "/git/blobs/" + expected["git_blob"])
        need(readback.get("sha") == expected["git_blob"]
             and readback.get("size") == len(raw) and readback.get("encoding") == "base64"
             and type(readback.get("content")) is str, "Server blob metadata differs")
        decoded = base64.b64decode("".join(readback["content"].splitlines()), validate=True)
        need(decoded == raw and pin(decoded) == expected, "Complete literal server blob readback differs")
        return {"path": role, "mode": "100644", **expected}

    try:
        phase_raw = read(directory / (PHASE + ".json"), 1024 * 1024)
        phase = parse(phase_raw)
        receipt = parse(read(directory / "seal-receipt.json", 1024 * 1024))
        root = Path(os.environ["GITHUB_WORKSPACE"]).resolve() / "repository"
        expected_argv = [os.environ["P196_PYTHON"], "-I", "-B", str(PACKAGE / "seal_current_source.py"),
                         "seal", "--root", str(root), "--evidence", str(directory)]
        need(phase.get("phase") == PHASE and phase.get("timeout_seconds") == 540
             and phase.get("argv_exact") is True and phase.get("argv") == expected_argv
             and phase.get("cwd") == str(root)
             and phase.get("source", {}).get("commit") == CANDIDATE["commit"]
             and phase.get("source", {}).get("tree") == CANDIDATE["tree"]
             and all(phase.get("run", {}).get(name) == actual[name] for name in (
                 "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                 "GITHUB_JOB", "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE")),
             "Actual seal phase belongs to a different command, source or invocation")
        complete = (phase.get("status") == "passed" and phase.get("returncode") == 0
                    and type(phase.get("returncode")) is int
                    and phase.get("runner_exit_code") == 0 and type(phase.get("runner_exit_code")) is int
                    and phase.get("interruption_signal") is None
                    and not phase.get("error") and not phase.get("evidence_error")
                    and receipt.get("status") == "COMPLETE_SOURCE_SEALED_NO_NATIVE_EXECUTION"
                    and receipt.get("binding_adoptable_for_input_review") is True
                    and receipt.get("candidate") == CANDIDATE and receipt.get("provider") == actual)
        original_log = read(directory / (PHASE + ".log"))
        log = phase.get("log", {})
        log_complete = (log.get("path") == PHASE + ".log"
                        and log.get("bytes") == len(original_log)
                        and log.get("sha256") == pin(original_log)["sha256"]
                        and log.get("stream_bytes") == len(original_log)
                        and log.get("stream_sha256") == pin(original_log)["sha256"]
                        and log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True)
        complete = complete and log_complete
        files, absent = {}, []
        for name in FIXED:
            path = directory / name
            if path.exists() or path.is_symlink():
                files[name] = read(path)
            else:
                absent.append(name)
        if complete:
            binding_raw = files["final-binding.json"]
            need(pin(binding_raw) == receipt["binding"], "Complete binding differs from actual seal receipt")
            index = parse(files["binding-shards.json"])
            need(index["whole_identity"] == pin(binding_raw)
                 and 1 <= len(index["parts"]) <= MAX_SHARDS, "Actual complete shard index differs")
            cursor = 0
            for number, row in enumerate(index["parts"]):
                name = "binding-shards/part-%03d.txt" % number
                need(row["path"] == name and row["offset"] == cursor, "Literal shard path or offset differs")
                raw = bound(directory / name, row["identity"], SHARD)
                need(row["end"] == cursor + len(raw) and binding_raw[cursor:row["end"]] == raw,
                     "Literal shard differs from the original whole binding")
                files[name] = raw
                cursor = row["end"]
            need(cursor == len(binding_raw), "Literal shard reconstruction is incomplete")
        else:
            for number in range(MAX_SHARDS):
                name = "binding-shards/part-%03d.txt" % number
                path = directory / name
                if path.exists() or path.is_symlink():
                    files[name] = read(path, SHARD)
        need(sum(len(body) for body in files.values()) <= MAX_TOTAL, "Complete retained DATA exceeds bound")

        ref = auth["custody_ref_template"].format(run_id=actual["GITHUB_RUN_ID"])
        result["requested_ref"] = ref
        result["ref_created"] = False
        ref_endpoint = "/git/ref/" + ref.removeprefix("refs/")
        api("GET", ref_endpoint, allowed=(404,))
        outputs = [upload(body, name) for name, body in sorted(files.items())]
        custody = {"schema": "p196.current-source-seal.complete-custody.v1",
                   "status": "COMPLETE_SOURCE_BINDING_DATA" if complete else "FAILED_SOURCE_SEAL_DATA",
                   "provider": actual, "candidate": CANDIDATE, "authorization": auth_pin,
                   "source_manifest_sha256": os.environ["P196_SEAL_MANIFEST_SHA256"],
                   "typed_inventory": TYPED, "files": outputs, "absent": absent,
                   "binding_adoptable_for_input_review": complete, "native_acceptance": False,
                   "original_phase_returncode": phase.get("returncode"),
                   "original_phase_status": phase.get("status"), "original_log_complete": log_complete,
                   "original_phase_receipt": pin(phase_raw), "server_blob_readback_complete": True,
                   "Git_api_readback_journal": list(journal)}
        custody_pin = upload(encoded(custody), "CUSTODY.json")
        outputs.append(custody_pin)
        rows = [{"path": row["path"], "mode": "100644", "type": "blob", "sha": row["git_blob"]}
                for row in outputs]
        expected_tree = tree_root(rows)
        _status, created_tree = api("POST", "/git/trees", {"tree": rows}, (201,))
        tree = created_tree.get("sha")
        need(tree == expected_tree, "Actual DATA tree differs from raw Git reconstruction")
        _status, actual_tree = api("GET", "/git/trees/" + tree + "?recursive=1")
        observed = [{"path": row["path"], "mode": row["mode"], "type": row["type"], "sha": row["sha"]}
                    for row in actual_tree["tree"] if row["type"] == "blob"]
        need(actual_tree.get("sha") == tree and actual_tree.get("truncated") is False
             and all(row["type"] in ("tree", "blob") for row in actual_tree["tree"])
             and sorted(observed, key=lambda row: row["path"]) == sorted(rows, key=lambda row: row["path"]),
             "Complete actual DATA tree leaves differ")
        _status, commit = api("POST", "/git/commits", {
            "message": "Retain exact read-only current source seal DATA",
            "tree": tree, "parents": [actual["GITHUB_SHA"]]}, (201,))
        sha = commit.get("sha")
        need(type(sha) is str and re.fullmatch(r"[0-9a-f]{40}", sha), "No actual DATA commit returned")
        _status, actual_commit = api("GET", "/git/commits/" + sha)
        need(actual_commit.get("sha") == sha and actual_commit["tree"]["sha"] == tree
             and [row["sha"] for row in actual_commit["parents"]] == [actual["GITHUB_SHA"]],
             "Actual DATA commit or sole parent differs")
        result.update(commit=sha, tree=tree, custody=custody_pin, all_server_leaves=outputs)
        authorize()
        api("GET", ref_endpoint, allowed=(404,))
        api("POST", "/git/refs", {"ref": ref, "sha": sha}, (201,))
        result["ref_created"] = True
        _status, actual_ref = api("GET", ref_endpoint)
        need(actual_ref.get("ref") == ref and actual_ref.get("object", {}).get("sha") == sha
             and actual_ref["object"].get("type") == "commit", "Fresh DATA ref readback differs")
        result.update(status="PUBLISHED_COMPLETE_SOURCE_DATA" if complete else "PUBLISHED_FAILED_SOURCE_DATA",
                      ref=ref, binding=receipt.get("binding") if complete else None,
                      binding_adoptable_for_input_review=complete)
        print(json.dumps({key: value for key, value in result.items()
                          if key not in ("journal", "all_server_leaves")}, sort_keys=True))
        return 0 if complete else 1
    except BaseException as error:
        result.update(status="FAILED_DATA_RETENTION", error_type=type(error).__name__,
                      error=str(error)[:2000], binding_adoptable_for_input_review=False)
        raise
    finally:
        result["finished_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
        write(directory / "retention-result.json", encoded(result))


def tree_root(rows):
    root = {}
    for row in rows:
        parts, node = row["path"].split("/"), root
        for part in parts[:-1]:
            node = node.setdefault(part, {})
            need(isinstance(node, dict), "DATA tree prefix collides with a leaf")
        need(parts[-1] not in node, "Duplicate DATA destination")
        node[parts[-1]] = (row["mode"], row["sha"])
    def visit(node):
        entries = []
        for name, value in node.items():
            if isinstance(value, dict):
                entries.append((name, "40000", visit(value), True))
            else:
                entries.append((name, value[0], value[1], False))
        entries.sort(key=lambda row: (row[0] + ("/" if row[3] else "")).encode())
        raw = b"".join((mode + " " + name).encode() + b"\0" + bytes.fromhex(sha)
                       for name, mode, sha, _directory in entries)
        return hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    return visit(root)


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (8192 << 20, 8192 << 20))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("authorize", "seal", "retain"))
    parser.add_argument("--root", type=Path)
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    if args.command == "authorize":
        auth, auth_pin, actual, _manifest = authorize()
        upper = dt.datetime.fromisoformat(auth["execution_expires_at_utc"])
        need((upper - dt.datetime.now(dt.timezone.utc)).total_seconds() >= 30 * 60,
             "Finite authorization cannot cover the bounded job")
        print(json.dumps({"status": "AUTHORIZED_READ_ONLY_SEAL", "authorization": auth_pin,
                          "provider": actual, "native_acceptance": False}, sort_keys=True))
        return 0
    need(args.evidence is not None, "External evidence path is required")
    if args.command == "seal":
        need(args.root is not None, "Exact source checkout is required")
        return seal(args.root, args.evidence)
    return retain(args.evidence)


if __name__ == "__main__":
    raise SystemExit(main())
