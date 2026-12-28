#!/usr/bin/env python3
"""Fixed existing-file identity DATA only; never execute selected contents."""
from __future__ import annotations
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import subprocess
import sys
import time

FIXED = json.loads(r'''{"schema":"p196.fixed11277.sha256-readonly-worker.v1","scope":"EXACT_838_EXISTING_GIT_FILE_IDENTITIES_ONLY","repository":"taco-jpg/p196-algorithm","ref":"refs/heads/maintenance/subject-intake-sha256-11277-r1","controller_parent":"bcb97298c5b4f60693e17f797c84b2ca7b6fd746","source_commit":"942d9998ce461c36cd6afe933057b647982ffc54","source_tree":"768d6b262c52a88268441fda31db099e5ebeb2e9","source_root":"research/checkpoints/serotine90-zero-gap-predecessor/","typed_input":{"bytes":272651,"sha256":"492d21577a40561da3b5922f0c806806e71a9bf3e0a2cb579ff53795407fc1db","git_blob":"3be048ac0bc7cc131bfd60e7d74c60ff209e18c6"},"objects":838,"path_memberships":959,"total_bytes":284116281,"maximum_bytes":9766461,"path_argument_bytes":114026,"maximum_path_bytes":164,"maximum_depth":9,"mode":"100644","actor_id":"128518157","root_agent":301,"assembly_fence":19,"transport_fence":21,"block_bytes":1048576,"worker_seconds":240,"git_seconds":30,"kill_wait_seconds":5,"memory_bytes":536870912,"result_bytes":3145728,"journal_bytes":1048576,"git_stdout_bytes":262144,"git_stderr_bytes":65536,"git_calls":7,"evidence_bytes":16777216,"terminal_frame_bytes":8388608,"official_replays":0,"native_acceptance":false,"auxiliary_terminal_bytes":65536,"terminal_chunk_chars":49152,"environment_path_bytes":512,"provider_run_id_digits":20,"timestamp_characters":64}''')
HERE = Path(__file__).resolve().parent
CONTROL = ".fixed11277-sha256"
EVIDENCE = "p196-fixed11277-sha256"
SOURCE_FILES = {"worker.py", "test_worker.py", "typed-input.json"}
PIN_FIELDS = ("source", "input", "authority", "lease", "lease_original",
              "transport_lease", "transport_lease_original")
SCHEMA = "p196.fixed11277.sha256-readonly-worker"
SMALL = 524288
COMMANDS = []
DEADLINE = None
INTERRUPTED = None

class Stop(Exception):
    pass

def require(value, message):
    if not value:
        raise Stop(message)

def canonical(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("ascii")

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def parse(raw):
    def pairs(values):
        result = {}
        for key, value in values:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def pin_ok(pin):
    return (type(pin) is dict and set(pin) == {"bytes", "sha256", "git_blob"}
            and type(pin["bytes"]) is int and 0 <= pin["bytes"] <= SMALL
            and re.fullmatch(r"[0-9a-f]{64}", str(pin["sha256"])) is not None
            and re.fullmatch(r"[0-9a-f]{40}", str(pin["git_blob"])) is not None)

def stable(info):
    values = (info.st_dev, info.st_ino, stat.S_IMODE(info.st_mode), info.st_size,
              info.st_mtime_ns, info.st_ctime_ns, info.st_nlink)
    require(all(type(value) is int and 0 <= value < 2**64 for value in values), "bounded regular-file stat tuple")
    return values

def checked(path, cap):
    before = os.lstat(path)
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size <= cap, "bounded regular file required")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        opened = os.fstat(fd)
        require(stable(opened) == stable(before), "file replaced before read")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(cap + 1)
        require(len(raw) <= cap and stable(opened) == stable(os.fstat(fd)) == stable(os.lstat(path)),
                "bounded file changed during read")
        return raw
    finally:
        os.close(fd)

def error(exc):
    return {"type": type(exc).__name__[:64], "message": ascii(str(exc))[1:-1][:256]}

def evidence_size(root):
    total = 0
    for path in root.iterdir():
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and not path.is_symlink(), "regular evidence files only")
        total += info.st_size
    require(total <= FIXED["evidence_bytes"], "aggregate evidence bound")
    return total

def write_new(root, name, raw, cap=SMALL):
    require("/" not in name and name not in ("", ".", "..") and len(raw) <= cap, "bounded output name/body")
    require(evidence_size(root) + len(raw) <= FIXED["evidence_bytes"], "aggregate output reserve")
    fd = os.open(root / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as out:
        out.write(raw); out.flush(); os.fsync(out.fileno())
    return identity(raw)

def append_row(root, row):
    raw = canonical(row)
    require(evidence_size(root) + len(raw) <= FIXED["evidence_bytes"], "aggregate journal reserve")
    fd = os.open(root / "hash-rows.jsonl", os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW)
    with os.fdopen(fd, "ab") as out:
        require(os.fstat(out.fileno()).st_size + len(raw) <= FIXED["journal_bytes"], "row journal bound")
        out.write(raw); out.flush(); os.fsync(out.fileno())

def instant(text):
    require(type(text) is str and text.isascii() and len(text) <= FIXED["timestamp_characters"], "bounded timestamp")
    value = datetime.datetime.fromisoformat(text.replace("Z", "+00:00"))
    require(value.tzinfo is not None, "timezone required")
    return value.timestamp()

def stop_signal(signum, frame):
    global INTERRUPTED
    INTERRUPTED = signum
    raise Stop("bounded operation interrupted by signal " + str(signum))

def limits(seconds):
    global DEADLINE
    DEADLINE = time.monotonic() + seconds
    resource.setrlimit(resource.RLIMIT_AS, (FIXED["memory_bytes"], FIXED["memory_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (4194304, 4194304))
    for sig in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, stop_signal)
    signal.setitimer(signal.ITIMER_REAL, seconds)

def remaining():
    require(INTERRUPTED is None and (DEADLINE is None or time.monotonic() < DEADLINE), "worker deadline/interruption")

def paths():
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    temp = Path(os.environ["RUNNER_TEMP"])
    require(len(os.fsencode(workspace)) <= FIXED["environment_path_bytes"]
            and workspace.is_absolute() and workspace.resolve(strict=True) == workspace, "bounded physical workspace")
    require(len(os.fsencode(temp)) <= FIXED["environment_path_bytes"]
            and temp.is_absolute() and temp.resolve(strict=True) == temp, "bounded physical temporary root")
    root = temp / EVIDENCE
    require(root.is_dir() and not root.is_symlink(), "fixed evidence directory")
    return workspace, root, workspace / "source-snapshot"

def current_context(env, event):
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_EVENT_NAME") == "push"
            and env.get("GITHUB_REPOSITORY") == FIXED["repository"]
            and env.get("GITHUB_REF") == FIXED["ref"]
            and env.get("GITHUB_ACTOR_ID") == FIXED["actor_id"]
            and env.get("GITHUB_RUN_ATTEMPT") == "1", "fixed first-push provider context")
    require(re.fullmatch(r"[1-9][0-9]{0,19}", env.get("GITHUB_RUN_ID", "")) is not None
            and re.fullmatch(r"[0-9a-f]{40}", env.get("GITHUB_SHA", "")) is not None, "actual provider identities")
    require(event.get("ref") == FIXED["ref"] and event.get("before") == "0" * 40
            and event.get("after") == env["GITHUB_SHA"] and event.get("created") is True
            and event.get("deleted") is False and event.get("forced") is False, "one fresh branch creation")
    return {key: env[key] for key in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA",
                                    "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_ACTOR_ID")}

def subject(manifest, source):
    return {key: FIXED[key] for key in ("scope", "repository", "ref", "controller_parent",
            "source_commit", "source_tree", "source_root", "typed_input", "objects",
            "path_memberships", "total_bytes", "maximum_bytes")} | {
            "source_manifest": manifest, "source_approval": source}

def approve(docs, pins, mp, now, minimum_seconds=0):
    source, inp, auth = (docs[key] for key in ("source", "input", "authority"))
    expected = subject(mp, pins["source"])
    require(source.get("schema") == SCHEMA + ".source-approval.v1"
            and source.get("status") == "APPROVED_SOURCE_ONLY" and source.get("issuer_agent") == 301
            and source.get("actual_complete_source_read") is True
            and source.get("subject") == {"source_manifest": mp, "scope": FIXED["scope"]}, "genuine exact SOURCE")
    require(inp.get("schema") == SCHEMA + ".input-approval.v1"
            and inp.get("status") == "APPROVED_EXACT_EXISTING_FILE_HASH_INPUT"
            and inp.get("issuer_agent") == 301 and inp.get("subject") == expected, "genuine exact INPUT")
    require(auth.get("schema") == SCHEMA + ".authority.v1"
            and auth.get("status") == "AUTHORIZED_SINGLE_READ_ONLY_HASH_ATTEMPT"
            and auth.get("issuer_agent") == 301 and auth.get("subject") == expected
            and auth.get("assembly_fence") == FIXED["assembly_fence"] and auth.get("transport_fence") == FIXED["transport_fence"]
            and auth.get("max_runs") == 1 and auth.get("max_attempt") == 1
            and auth.get("max_objects") == 838 and auth.get("max_unique_bytes") == 284116281
            and auth.get("source_approval") == pins["source"]
            and auth.get("input_approval") == pins["input"], "finite exact hashing authority")
    issued, expires = instant(auth["issued_at"]), instant(auth["expires_at"])
    require(0 < expires - issued <= 3600 and issued <= now < expires
            and expires - now >= minimum_seconds, "finite authority time")
    for name, original, fence, schema, task in (
            ("lease", "lease_original", FIXED["assembly_fence"], "p196.root.assembly-lease-evidence.v1", "assembly_task"),
            ("transport_lease", "transport_lease_original", FIXED["transport_fence"], "p196.root.transport-lease-evidence.v1", "transport_task")):
        value = docs[name]
        require(value.get("schema") == schema and value.get("agent_id") == 301
                and value.get("fence") == fence and value.get("task") == auth.get(task)
                and value.get("original_evidence") == pins[original]
                and auth.get(name) == pins[name] and auth.get(original) == pins[original],
                "genuine original and normalized lease " + name)
        require(instant(value["observed_at"]) <= issued < instant(value["expires_at"]), "lease valid at grant")
    return expected

def controls(minimum_seconds=0):
    workspace, root, repo = paths()
    mp, bp = parse(os.environ["P196_SOURCE_MANIFEST"].encode("ascii")), parse(os.environ["P196_BINDING"].encode("ascii"))
    require(pin_ok(mp) and pin_ok(bp), "whole source/control pins")
    mr, br = checked(HERE / "source-manifest.json", SMALL), checked(HERE / "binding.json", SMALL)
    require(identity(mr) == mp and identity(br) == bp, "source/control whole identities")
    manifest, binding = parse(mr), parse(br)
    require(manifest.get("schema") == SCHEMA + ".source-manifest.v1"
            and set(manifest["files"]) == SOURCE_FILES, "exact worker source set")
    for name, pin in manifest["files"].items():
        require(pin_ok(pin) and identity(checked(HERE / name, SMALL)) == pin, "exact source file " + name)
    require(manifest["files"]["typed-input.json"] == FIXED["typed_input"], "exact fixed typed manifest")
    require(binding.get("schema") == SCHEMA + ".binding.v1" and binding.get("source_manifest") == mp
            and set(binding) == {"schema", "source_manifest", *PIN_FIELDS}, "exact binding shape")
    pins, docs = {}, {}
    for name in PIN_FIELDS:
        pin = binding[name]
        require(pin_ok(pin), "bounded genuine control")
        raw = checked(HERE / (name + ".json"), SMALL)
        require(identity(raw) == pin, "exact control " + name)
        pins[name], docs[name] = pin, parse(raw)
    expected = approve(docs, pins, mp, time.time(), minimum_seconds)
    event = parse(checked(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576))
    context = current_context(os.environ, event)
    return {"schema": SCHEMA + ".controls.v1", "source_manifest": mp, "binding": bp,
            "subject": expected, "control_pins": pins, "context": context,
            "authority_expires_at": docs["authority"]["expires_at"], "native_acceptance": False}

def validate_path(path):
    require(type(path) is str and path.isascii() and path.startswith(FIXED["source_root"])
            and len(path.encode("ascii")) <= FIXED["maximum_path_bytes"]
            and "\\" not in path and "\0" not in path and "\n" not in path and "\r" not in path
            and not path.startswith("/") and str(PurePosixPath(path)) == path
            and all(part not in ("", ".", "..") for part in path.split("/"))
            and len(path.split("/")) <= FIXED["maximum_depth"], "canonical fixed source path")

def manifest_value(raw):
    require(identity(raw) == FIXED["typed_input"], "typed manifest whole identity")
    value = parse(raw)
    require(value.get("schema") == "p196.fixed-cutoff-missing-expected-sha256.typed-readonly-handoff.v1"
            and value.get("cutoff_event") == 11277 and value.get("repository") == FIXED["repository"]
            and value.get("source_commit") == FIXED["source_commit"]
            and value.get("source_tree") == FIXED["source_tree"]
            and value.get("source_root") == FIXED["source_root"], "fixed manifest source")
    rows = value.get("rows")
    require(type(rows) is list and len(rows) == 838, "all838 typed objects required")
    seen, paths_seen, total, maximum = set(), set(), 0, 0
    for row in rows:
        require(set(row) == {"git_blob", "mode", "bytes", "sha256", "source_paths"}
                and re.fullmatch(r"[0-9a-f]{40}", str(row["git_blob"])) is not None
                and row["git_blob"] not in seen and row["mode"] == "100644"
                and type(row["bytes"]) is int and 0 <= row["bytes"] <= FIXED["maximum_bytes"]
                and row["sha256"] is None, "unique fixed typed object")
        require(type(row["source_paths"]) is list and row["source_paths"]
                and row["source_paths"] == sorted(row["source_paths"]), "ordered source paths")
        for path in row["source_paths"]:
            validate_path(path)
            require(path not in paths_seen, "duplicate source path")
            paths_seen.add(path)
        seen.add(row["git_blob"]); total += row["bytes"]; maximum = max(maximum, row["bytes"])
    require([row["git_blob"] for row in rows] == sorted(seen)
            and len(paths_seen) == FIXED["path_memberships"]
            and sum(len(path.encode("ascii")) + 1 for path in paths_seen) == FIXED["path_argument_bytes"]
            and total == FIXED["total_bytes"] and maximum == FIXED["maximum_bytes"], "whole fixed inventory totals")
    require(value["totals"]["objects"] == 838 and value["totals"]["bytes"] == total
            and value["totals"]["maximum_bytes"] == maximum, "declared inventory totals")
    return value

def open_member(root_fd, path):
    validate_path(path)
    current, fd = os.dup(root_fd), None
    try:
        parts = path.split("/")
        for part in parts[:-1]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=current)
            os.close(current); current = child
        before = os.stat(parts[-1], dir_fd=current, follow_symlinks=False)
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, "regular single-link source file")
        fd = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW, dir_fd=current)
        opened = os.fstat(fd)
        require(stable(opened) == stable(before), "source entry changed before open")
        return current, parts[-1], fd, opened
    except BaseException:
        if fd is not None:
            os.close(fd)
        os.close(current)
        raise

def source_stats(root_fd, row, path):
    parent, name, fd, info = open_member(root_fd, path)
    try:
        require(info.st_size == row["bytes"] and not (info.st_mode & 0o111), "source mode/size differs")
        require(stable(info) == stable(os.stat(name, dir_fd=parent, follow_symlinks=False)), "source path changed")
        return list(stable(info))
    finally:
        os.close(fd); os.close(parent)

def hash_member(root_fd, row, index):
    result = {"index": index, "git_blob": row["git_blob"], "mode": row["mode"], "expected_bytes": row["bytes"],
              "source_path": row["source_paths"][0], "alias_count": len(row["source_paths"]),
              "bytes_read": 0, "sha256": None, "actual_git_blob": None, "stable": False,
              "status": "FAILED", "error": None}
    parent = fd = None
    try:
        parent, name, fd, before = open_member(root_fd, result["source_path"])
        require(before.st_size == row["bytes"] and not (before.st_mode & 0o111), "selected mode/size differs")
        git_hash = hashlib.sha1(b"blob " + str(row["bytes"]).encode("ascii") + b"\0")
        sha256 = hashlib.sha256()
        while result["bytes_read"] < row["bytes"]:
            remaining()
            block = os.read(fd, min(FIXED["block_bytes"], row["bytes"] - result["bytes_read"]))
            if not block:
                break
            result["bytes_read"] += len(block)
            sha256.update(block); git_hash.update(block)
        result["sha256"], result["actual_git_blob"] = sha256.hexdigest(), git_hash.hexdigest()
        result["stable"] = stable(before) == stable(os.fstat(fd)) == stable(
            os.stat(name, dir_fd=parent, follow_symlinks=False))
        require(result["bytes_read"] == row["bytes"] and result["stable"], "source short or unstable")
        require(result["actual_git_blob"] == row["git_blob"], "whole Git blob differs")
        result["status"] = "MATCHED_TYPED_GIT_OBJECT"
    except Exception as exc:
        result["error"] = error(exc)
    finally:
        if fd is not None:
            os.close(fd)
        if parent is not None:
            os.close(parent)
    return result

def validate_results(results, rows):
    require(len(results) == len(rows) == 838, "all838 result rows required")
    total = 0
    for index, (actual, expected) in enumerate(zip(results, rows)):
        require(actual["index"] == index and actual["git_blob"] == expected["git_blob"]
                and actual["mode"] == expected["mode"] and actual["expected_bytes"] == expected["bytes"]
                and actual["source_path"] == expected["source_paths"][0]
                and actual["alias_count"] == len(expected["source_paths"])
                and actual["bytes_read"] == expected["bytes"]
                and actual["actual_git_blob"] == expected["git_blob"]
                and re.fullmatch(r"[0-9a-f]{64}", str(actual["sha256"])) is not None
                and actual["stable"] is True and actual["status"] == "MATCHED_TYPED_GIT_OBJECT"
                and actual["error"] is None, "exact complete result row")
        total += actual["bytes_read"]
    require(total == FIXED["total_bytes"], "whole unique-byte result total")

def parse_tree(raw, rows):
    require(raw.endswith(b"\0"), "complete NUL-delimited tree output")
    expected = {path: (row["mode"], "blob", row["git_blob"], row["bytes"])
                for row in rows for path in row["source_paths"]}
    actual = {}
    for record in raw[:-1].split(b"\0"):
        head, path_raw = record.split(b"\t", 1)
        mode, kind, blob, size = head.decode("ascii").split()
        path = path_raw.decode("ascii")
        require(path not in actual and path in expected, "duplicate or extra selected tree path")
        actual[path] = (mode, kind, blob, int(size))
    require(actual == expected and len(actual) == 959, "complete expected typed inventory")
    return actual

def git_read(repo, args, role, root, cap):
    remaining()
    allowed = (args in (["rev-parse", "HEAD"], ["rev-parse", "HEAD^{tree}"])
               or (role == "controller-commit" and args == ["cat-file", "-p", os.environ["GITHUB_SHA"]])
               or (role == "typed-tree" and args[:7] ==
                   ["ls-tree", "-r", "-z", "-l", "--full-tree", FIXED["source_commit"], "--"]))
    require(allowed and re.fullmatch(r"[a-z-]+", role) is not None and len(COMMANDS) < 7, "fixed bounded Git metadata command")
    argv = ["git", "--literal-pathspecs", "-c", "core.preloadIndex=false", "-c",
            "core.packedGitWindowSize=16m", "-c", "core.packedGitLimit=64m", "-C", str(repo), *args]
    require(sum(len(arg.encode()) + 1 for arg in argv) <= 131072, "bounded Git argv")
    record = {"role": role, "argv": argv, "returncode": None, "timed_out": False,
              "error": None, "cleanup_error": None, "stdout": None, "stderr": None, "complete": False}
    started, process = time.monotonic(), None
    outpath, errpath = root / ("git-" + role + ".stdout"), root / ("git-" + role + ".stderr")
    with outpath.open("xb") as out, errpath.open("xb") as err:
        try:
            process = subprocess.Popen(argv, stdout=out, stderr=err,
                                       env={**os.environ, "LC_ALL": "C", "GIT_OPTIONAL_LOCKS": "0",
                                            "GIT_TERMINAL_PROMPT": "0"})
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                record["timed_out"] = True
                process.kill(); process.wait(timeout=5)
        except BaseException as exc:
            record["error"] = error(exc)
            if process is not None and process.poll() is None:
                try:
                    process.kill(); process.wait(timeout=5)
                except BaseException as cleanup:
                    record["cleanup_error"] = error(cleanup)
        finally:
            out.flush(); err.flush(); os.fsync(out.fileno()); os.fsync(err.fileno())
            if process is not None:
                record["returncode"] = process.poll()
    retained = {}
    for name, path, limit in (("stdout", outpath, cap), ("stderr", errpath, 65536)):
        size = path.stat().st_size
        with path.open("rb") as stream:
            body = stream.read(limit)
        retained[name] = body
        record[name] = {"file_bytes": size, "complete": len(body) == size,
                        "identity": identity(body), "encoding": "base64",
                        "body": base64.b64encode(body).decode("ascii")}
    record["complete"] = record["stdout"]["complete"] and record["stderr"]["complete"]
    record["elapsed_seconds"] = round(time.monotonic() - started, 6)
    COMMANDS.append(record)
    write_new(root, "git-" + role + ".json", canonical(record), 1048576)
    require(record["error"] is None and record["cleanup_error"] is None and record["complete"]
            and not record["timed_out"] and record["returncode"] == 0, "Git metadata failed; bounded receipt retained")
    return retained["stdout"]

def authorize(root, workspace):
    bound = controls()
    require(git_read(workspace, ["rev-parse", "HEAD"], "controller-head", root, 128).decode().strip()
            == bound["context"]["GITHUB_SHA"], "actual controller checkout")
    commit = git_read(workspace, ["cat-file", "-p", bound["context"]["GITHUB_SHA"]],
                      "controller-commit", root, 65536)
    header = commit.split(b"\n\n", 1)[0]
    parents = [line.removeprefix(b"parent ").decode("ascii")
               for line in header.splitlines() if line.startswith(b"parent ")]
    require(parents == [FIXED["controller_parent"]], "sole immutable controller parent")
    write_new(root, "authorization.json", canonical({"status": "AUTHORIZED", "bound": bound,
              "git_commands": COMMANDS, "native_acceptance": False}), FIXED["result_bytes"])
    return 0

def tests_passed(root):
    raw = checked(root / "tests.json", SMALL)
    value = parse(raw)
    exits = parse(checked(root / "tests-exit.json", SMALL))
    require(value.get("schema") == SCHEMA + ".tests.v1" and value.get("tests_run") == 12
            and value.get("successful") is True and value.get("failures") == 0 and value.get("errors") == 0
            and value.get("skipped") == 0 and value.get("expected_failures") == 0
            and value.get("unexpected_successes") == 0 and value.get("forbidden_attempts") == []
            and exits.get("returncode") == 0 and exits.get("syntax_returncode") == 0, "actual current tests required")
    require(value.get("tested_sources") == {name: identity(checked(HERE / name, SMALL))
            for name in ("worker.py", "test_worker.py")}, "exact tested source identities")
    return identity(raw)

def run(root, repo):
    started = time.monotonic()
    report = {"schema": SCHEMA + ".results.v1", "status": "FAILED", "complete": False,
              "typed_input": FIXED["typed_input"], "source_commit": FIXED["source_commit"],
              "source_tree": FIXED["source_tree"], "expected_objects": 838, "expected_path_memberships": 959,
              "expected_unique_bytes": 284116281, "rows": [], "typed_paths_verified": 0,
              "alias_stats_before": None, "all_aliases_stable": False, "source_before": None,
              "source_after": None, "bound": None, "tests": None, "git_commands": COMMANDS,
              "error": None, "native_acceptance": False, "official_replays": 0}
    root_fd = None
    try:
        report["bound"] = controls(FIXED["worker_seconds"] + 30)
        prior = parse(checked(root / "authorization.json", FIXED["result_bytes"]))
        require(prior.get("status") == "AUTHORIZED" and prior.get("bound") == report["bound"],
                "same complete prior authorization")
        require([row["role"] for row in prior["git_commands"]] == ["controller-head", "controller-commit"]
                and all(row["returncode"] == 0 and row["complete"] and not row["timed_out"]
                        for row in prior["git_commands"]), "complete controller Git preflight")
        COMMANDS.extend(prior["git_commands"])
        report["tests"] = tests_passed(root)
        manifest = manifest_value(checked(HERE / "typed-input.json", SMALL))
        write_new(root, "hashing-start.json", canonical({"bound": report["bound"], "objects": 838}))
        write_new(root, "hash-rows.jsonl", b"")
        require(repo.resolve(strict=True) == repo and not repo.is_symlink(), "physical fixed checkout root")
        root_fd = os.open(repo, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        head = git_read(repo, ["rev-parse", "HEAD"], "source-head-before", root, 128).decode().strip()
        tree = git_read(repo, ["rev-parse", "HEAD^{tree}"], "source-tree-before", root, 128).decode().strip()
        require(head == FIXED["source_commit"] and tree == FIXED["source_tree"], "immutable source HEAD/tree")
        report["source_before"] = {"commit": head, "tree": tree}
        selected = sorted(path for row in manifest["rows"] for path in row["source_paths"])
        typed = git_read(repo, ["ls-tree", "-r", "-z", "-l", "--full-tree", FIXED["source_commit"], "--",
                               *selected], "typed-tree", root, FIXED["git_stdout_bytes"])
        parse_tree(typed, manifest["rows"])
        report["typed_paths_verified"] = 959
        alias_before = {}
        for row in manifest["rows"]:
            for path in row["source_paths"]:
                remaining(); alias_before[path] = source_stats(root_fd, row, path)
        report["alias_stats_before"] = alias_before
        total = 0
        for index, row in enumerate(manifest["rows"]):
            remaining()
            result = hash_member(root_fd, row, index)
            report["rows"].append(result); append_row(root, result)
            total += result["bytes_read"]
            require(total <= FIXED["total_bytes"], "finite unique byte allowance")
        for row in manifest["rows"]:
            for path in row["source_paths"]:
                remaining()
                require(source_stats(root_fd, row, path) == alias_before[path],
                        "source alias changed after hashing: " + path)
        report["all_aliases_stable"] = True
        head_after = git_read(repo, ["rev-parse", "HEAD"], "source-head-after", root, 128).decode().strip()
        tree_after = git_read(repo, ["rev-parse", "HEAD^{tree}"], "source-tree-after", root, 128).decode().strip()
        require(head_after == head and tree_after == tree, "source commit/tree changed")
        report["source_after"] = {"commit": head_after, "tree": tree_after}
        validate_results(report["rows"], manifest["rows"])
        report["status"], report["complete"] = "COMPLETE_EXACT_838_SHA256_IDENTITIES", True
    except BaseException as exc:
        report["error"] = error(exc)
    finally:
        if root_fd is not None:
            os.close(root_fd)
        report["elapsed_seconds"] = round(time.monotonic() - started, 6)
        report["interruption_signal"] = INTERRUPTED
        report["hashed_rows"] = len(report["rows"])
        report["unattempted_rows"] = 838 - len(report["rows"])
        report["successful_rows"] = sum(row["status"] == "MATCHED_TYPED_GIT_OBJECT" for row in report["rows"])
        report["bytes_read"] = sum(row["bytes_read"] for row in report["rows"])
        write_new(root, "results.json", canonical(report), FIXED["result_bytes"])
    return 0 if report["complete"] else 1

def terminal_value(root):
    names = ("results.json", "hash-rows.jsonl", "hash-outer-exit.json", "authorization.json",
             "tests.json", "tests-exit.json", "tests.stdout", "tests.stderr",
             "syntax.stdout", "syntax.stderr", "authorize.stdout", "authorize.stderr",
             "authorize-exit.json", "hash.stdout", "hash.stderr", "worker-failure.json")
    records, absent, auxiliary_bytes = {}, [], 0
    for name in names:
        path = root / name
        if path.exists() or path.is_symlink():
            cap = FIXED["result_bytes"] if name in ("results.json", "authorization.json") else FIXED["journal_bytes"]
            raw = checked(path, cap)
            if name not in ("results.json", "authorization.json", "hash-rows.jsonl"):
                auxiliary_bytes += len(raw)
                require(auxiliary_bytes <= FIXED["auxiliary_terminal_bytes"], "auxiliary terminal bytes exceed bound; originals remain in artifact")
            records[name] = {"identity": identity(raw), "encoding": "base64",
                             "body": base64.b64encode(raw).decode("ascii")}
        else:
            absent.append(name)
    journal_reconstruction = None
    if "results.json" in records and "hash-rows.jsonl" in records:
        report = parse(base64.b64decode(records["results.json"]["body"], validate=True))
        reconstructed = b"".join(canonical(row) for row in report.get("rows", []))
        journal = base64.b64decode(records["hash-rows.jsonl"]["body"], validate=True)
        if reconstructed == journal:
            journal_reconstruction = {"identity": records["hash-rows.jsonl"]["identity"],
                "rule": "Concatenate canonical sorted compact ASCII JSON plus LF for each results.json /rows entry."}
            records.pop("hash-rows.jsonl")
    value = {"schema": SCHEMA + ".terminal-frame.v1", "source_manifest": parse(os.environ["P196_SOURCE_MANIFEST"].encode()),
             "binding": parse(os.environ["P196_BINDING"].encode()),
             "context": {key: os.environ.get(key) for key in ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA",
                         "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}, "records": records, "absent": absent,
             "row_journal_exact_reconstruction": journal_reconstruction,
             "artifact_upload": None, "later_provider_terminal": None, "native_acceptance": False}
    raw = canonical(value)
    require(len(raw) <= FIXED["terminal_frame_bytes"], "complete terminal frame exceeds fixed bound")
    return value, raw

def emit(root):
    evidence_size(root)
    _value, raw = terminal_value(root)
    encoded = base64.b64encode(raw).decode("ascii")
    chunks = [encoded[start:start + FIXED["terminal_chunk_chars"]]
              for start in range(0, len(encoded), FIXED["terminal_chunk_chars"])]
    header = {"schema": SCHEMA + ".terminal-envelope.v1", "identity": identity(raw),
              "encoding": "base64", "encoded_bytes": len(encoded), "parts": len(chunks),
              "maximum_chunk_characters": FIXED["terminal_chunk_chars"]}
    lines = [b"P196_11277_SHA256_BEGIN_V1 " + canonical(header)]
    lines.extend(b"P196_11277_SHA256_PART_V1 " + canonical({"index": index, "body": body})
                 for index, body in enumerate(chunks))
    lines.append(b"P196_11277_SHA256_END_V1 " + canonical(header))
    require(sum(map(len, lines)) <= FIXED["terminal_frame_bytes"],
            "whole terminal envelope exceeds bound; originals remain in artifact")
    write_new(root, "terminal-envelope.json", canonical(header))
    for line in lines:
        sys.stdout.buffer.write(line); sys.stdout.buffer.flush()
    return 0

def main():
    require(len(sys.argv) == 2 and sys.argv[1] in ("authorize", "run", "emit"), "fixed worker command")
    command = sys.argv[1]
    limits(240 if command == "run" else 70 if command == "authorize" else 20)
    workspace, root, repo = paths()
    try:
        if command == "authorize":
            return authorize(root, workspace)
        if command == "run":
            return run(root, repo)
        return emit(root)
    except BaseException as exc:
        name = "worker-failure.json"
        if not (root / name).exists():
            write_new(root, name, canonical({"schema": SCHEMA + ".failure.v1", "command": command,
                      "status": "FAILED", "error": error(exc), "native_acceptance": False}))
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
