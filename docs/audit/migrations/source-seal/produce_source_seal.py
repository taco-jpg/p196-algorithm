#!/usr/bin/env python3
"""Produce original source-seal evidence from an isolated immutable checkout.

This program executes only the pinned final_full_gate.py seal command. It does
not run Lean, restore a cache, acquire an artifact, modify a repository, or
publish a ref. A source census is not native verification or proof acceptance.
"""
from __future__ import annotations

import base64
import datetime as dt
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

sys.dont_write_bytecode = True
REQUEST_PIN = json.loads('{"git_blob":"b82c4afdfd0cd0cd8f823ecc646e6cbf4bca49b5","bytes":4642,"sha256":"f2a8161a88649d416c2929ac4c906a5e6cd76b7649e382280a7b632518edf387"}')
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-changed-native-20261225"
PARENT = "145396124fa8b7e2d13843564c2523e72dd2b15e"
CANDIDATE = "d10729996a6029dd1923e1dff46e296ead11b665"
CANDIDATE_TREE = "a1c03f15463c5270875a1f341435c8176f9eafc0"
PACKAGE = "docs/audit/migrations/final-full-gate"
SELF_PATH = "docs/audit/migrations/source-seal/produce_source_seal.py"
REQUEST_PATH = "docs/audit/migrations/source-seal/source-seal-request.json"
WORKFLOW_PATH = ".github/workflows/subject-migration-source-seal.yml"
README_PATH = "docs/audit/migrations/source-seal/README.md"
PACKAGE_NAMES = (
    "final_full_gate.py", "report_validation.py", "prepare_runtime.py",
    "run_phase.py", "vendor/check_composed_evidence.py",
    "vendor/registry_fragments.py", "workflow.yml.in",
)
MAX_SEAL = 16 << 20
MAX_TOTAL = 20 << 20
MAX_WIRE = 28 << 20
CHUNK = 6144
MAX_FRAMES = 4096
MAX_LINE = 10000
ACTIVE_CHILD = None


class Interrupted(BaseException):
    pass


def require(value, message):
    if not value:
        raise RuntimeError(message)


def interrupted(signum, _frame):
    raise Interrupted("Source-seal producer interrupted by signal " + str(signum))


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def ident(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def strict(raw):
    def pairs(values):
        result = {}
        for key, value in values:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))


def real_path(value, directory=False):
    require(type(value) is str and value.startswith("/") and
            not any(c in value for c in "\0\r\n\\"), "Noncanonical absolute path")
    path = Path(value)
    require(path.as_posix() == value and ".." not in path.parts and
            path.resolve(strict=True) == path, "Noncanonical or missing path")
    require(not any(p.is_symlink() for p in (path, *path.parents)), "Symlink path component")
    if directory:
        require(path.is_dir(), "Expected directory")
    return path


def stable_read(path, limit):
    path = real_path(str(path))
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, "Expected unaliased regular file")
    require(0 <= before.st_size <= limit, "File exceeds explicit byte limit")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC), "rb") as stream:
        opened = os.fstat(stream.fileno())
        require((opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino), "File changed before open")
        raw = stream.read(limit + 1)
        after_fd = os.fstat(stream.fileno())
    after = path.lstat()
    def key(s):
        return (s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(key(before) == key(opened) == key(after_fd) == key(after), "File changed during read")
    require(len(raw) == before.st_size and len(raw) <= limit, "Incomplete file read")
    return raw, {**ident(raw), "filesystem_mode": stat.S_IMODE(after.st_mode)}


def write_bytes(path, raw):
    require(path.parent.is_dir() and not path.parent.is_symlink(), "Missing output directory")
    with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return {**ident(raw), "filesystem_mode": 0o600}


def write_json(path, value):
    return write_bytes(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8"))


def clean_environment():
    return {
        "PATH": "/usr/local/bin:/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
        "PYTHONDONTWRITEBYTECODE": "1", "PYTHONOPTIMIZE": "0",
        "GIT_OPTIONAL_LOCKS": "0", "GIT_NO_LAZY_FETCH": "1",
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_CONFIG_SYSTEM": "/dev/null", "GIT_ALLOW_PROTOCOL": "",
        "GIT_TERMINAL_PROMPT": "0",
    }


def git(root, *args):
    result = subprocess.run(
        ["git", "-C", str(root), *args], env=clean_environment(),
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        timeout=20, check=False)
    require(result.returncode == 0, "Local read-only Git command failed: " + args[0])
    require(len(result.stdout) <= 8 << 20 and len(result.stderr) <= 1 << 20, "Git observation exceeds bound")
    return result.stdout


def provider():
    value = {key: os.environ.get(key) for key in (
        "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_EVENT_NAME",
        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
    require(value["GITHUB_REPOSITORY"] == REPOSITORY and
            value["GITHUB_REF"] == "refs/heads/" + BRANCH and
            value["GITHUB_EVENT_NAME"] == "push" and value["GITHUB_JOB"] == "source_seal",
            "Unexpected provider repository/ref/event/job")
    require(re.fullmatch(r"[0-9a-f]{40}", value["GITHUB_SHA"] or ""), "Invalid controller commit")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", value[key] or ""), "Invalid provider numeric identity")
    return value


def checkout_state(root, commit, tree=None):
    require(git(root, "rev-parse", "--git-dir").strip() == b".git" and
            git(root, "rev-parse", "--git-common-dir").strip() == b".git", "Checkout is not isolated")
    require((root / ".git").is_dir() and not (root / ".git").is_symlink(), "Unsafe Git directory")
    head = git(root, "rev-parse", "HEAD").decode().strip()
    actual_tree = git(root, "rev-parse", "HEAD^{tree}").decode().strip()
    require(head == commit and (tree is None or actual_tree == tree), "Checkout commit/tree mismatch")
    require(git(root, "status", "--porcelain=v1", "--untracked-files=all", "-z") == b"", "Checkout is not clean")
    require(not (root / ".git/index.lock").exists(), "Unexpected index lock")
    raw_index, index_id = stable_read(root / ".git/index", 16 << 20)
    return {"commit": head, "tree": actual_tree, "clean": True, "index": index_id}


def authenticate_control(root, observed, request):
    state = checkout_state(root, observed["GITHUB_SHA"])
    commit_raw = git(root, "cat-file", "commit", observed["GITHUB_SHA"])
    header = commit_raw.split(b"\n\n", 1)[0].decode("utf-8")
    parents = [line[7:] for line in header.splitlines() if line.startswith("parent ")]
    require(parents == [PARENT], "Controller must have exactly the approved parent")
    expected_modifications = {
        WORKFLOW_PATH, SELF_PATH, REQUEST_PATH, README_PATH,
        PACKAGE + "/workflow.yml.in",
    }
    delta = git(root, "diff-tree", "--no-commit-id", "--no-renames",
                "--name-status", "-r", "-z", PARENT, observed["GITHUB_SHA"]).split(b"\0")
    require(delta[-1] == b"", "Malformed controller delta")
    delta = delta[:-1]
    require(len(delta) % 2 == 0, "Malformed controller delta pairs")
    changes = []
    for index in range(0, len(delta), 2):
        changes.append((delta[index].decode("ascii"), delta[index + 1].decode("utf-8")))
    require(len(changes) == len(expected_modifications) and
            {name for status, name in changes} == expected_modifications and
            all(status == "M" for status, _name in changes), "Unexpected controller source change")
    rows = {}
    for row in git(root, "ls-tree", "-r", "-z", "HEAD").split(b"\0"):
        if not row:
            continue
        metadata, name_raw = row.split(b"\t", 1)
        mode, kind, blob = metadata.decode("ascii").split()
        name = name_raw.decode("utf-8")
        relative = PurePosixPath(name)
        require(relative.as_posix() == name and not relative.is_absolute() and
                ".." not in relative.parts and name not in rows, "Unsafe controller tree path")
        require(kind == "blob" and mode in ("100644", "100755"), "Unsupported control tree entry")
        body, observed_id = stable_read(root / name, 4 << 20)
        actual_mode = "100755" if observed_id["filesystem_mode"] & 0o100 else "100644"
        require(observed_id["git_blob"] == blob and actual_mode == mode, "Controller tracked bytes/mode differ")
        rows[name] = {"mode": mode, **observed_id}
    require(all(rows[name]["mode"] == "100644" for name in expected_modifications),
            "Modified controller source mode differs")
    require(tuple(row["name"] for row in request["package_files"]) == PACKAGE_NAMES,
            "Seven-file package differs")
    package_ids = {}
    for row in request["package_files"]:
        require(row["path"] == PACKAGE + "/" + row["name"] and row["mode"] == "100644",
                "Invalid package source path/mode")
        actual = rows[row["path"]]
        require(all(actual[key] == row[key] for key in ("bytes", "sha256", "git_blob")),
                "Pinned package source differs: " + row["name"])
        package_ids[row["name"]] = {key: row[key] for key in ("bytes", "sha256", "git_blob")}
    require(not list((root / PACKAGE).rglob("*.pyc")) and
            not list((root / PACKAGE).rglob("__pycache__")), "Unexpected package bytecode")
    state.update(parent=PARENT, commit_body=ident(commit_raw), source_files=rows,
                 package_files=package_ids, exact_new_paths=[],
                 exact_modified_paths=sorted(expected_modifications))
    return state


def child_group_identity(owner):
    """Keep the direct child unreaped so its PID/group cannot be reused."""
    proc, pid = owner["process"], owner["pid"]
    require(proc.pid == pid and proc.returncode is None, "Owned child was reaped before group cleanup")
    os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    with (Path("/proc") / str(pid) / "stat").open("rb") as stream:
        raw = stream.read(8193)
    require(len(raw) <= 8192, "Owned child stat exceeds bound")
    text = raw.decode("ascii", "strict")
    require(text.split(" ", 1)[0] == str(pid), "Owned child PID differs")
    fields = text.rsplit(") ", 1)[1].split()
    require(len(fields) >= 20, "Incomplete owned child stat")
    identity = {"pid": pid, "parent_pid": int(fields[1]), "process_group": int(fields[2]),
                "session": int(fields[3]), "start_ticks": str(int(fields[19]))}
    require(identity["parent_pid"] == os.getpid() and
            identity["process_group"] == pid and identity["session"] == pid,
            "Owned child group/session differs")
    if owner["identity"] is not None:
        require(identity == owner["identity"], "Owned child identity changed")
    owner["identity"] = identity
    return identity


def wait_child_unreaped(owner, seconds):
    deadline = time.monotonic() + seconds
    while True:
        if os.waitid(os.P_PID, owner["pid"], os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None:
            return
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise subprocess.TimeoutExpired("pinned source-seal child", seconds)
        time.sleep(min(0.1, remaining))


def stop_child(owner):
    result = {"status": "NOT_STARTED", "term_sent": False, "kill_sent": False,
              "process_group_absent": owner is None, "signals_deferred_during_cleanup": []}
    if owner is None:
        return result
    proc, pid = owner["process"], owner["pid"]
    result.update(status="OWNED_GROUP_CLEANUP_INCOMPLETE", pid=pid, process_group=pid)
    start = time.monotonic()
    previous = {}
    def defer(signum, _frame):
        if signum not in result["signals_deferred_during_cleanup"]:
            result["signals_deferred_during_cleanup"].append(signum)
    try:
        for number in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
            previous[number] = signal.getsignal(number)
            signal.signal(number, defer)
        result["identity"] = child_group_identity(owner)
        try:
            os.killpg(pid, signal.SIGTERM)
            result["term_sent"] = True
        except ProcessLookupError:
            pass
        # The leader stays unreaped through both signals, even if it exited
        # normally. Its reserved PID prevents targeting a reused process group.
        term_deadline, cleanup_deadline = start + 5.0, start + 10.0
        while time.monotonic() < term_deadline:
            time.sleep(max(0.0, min(0.1, term_deadline - time.monotonic())))
        require(time.monotonic() < cleanup_deadline, "Owned group cleanup deadline expired")
        child_group_identity(owner)
        try:
            os.killpg(pid, signal.SIGKILL)
            result["kill_sent"] = True
        except ProcessLookupError:
            pass
        proc.wait(timeout=max(0.001, cleanup_deadline - time.monotonic()))
        result["leader_returncode"] = proc.returncode
        # No more signal is sent after reaping. Only observe absence until the
        # same ten-second cleanup deadline; survivors cause a failed producer.
        while True:
            try:
                os.killpg(pid, 0)
            except ProcessLookupError:
                result["process_group_absent"] = True
                result["status"] = "OWNED_GROUP_CLEANUP_COMPLETE"
                break
            remaining = cleanup_deadline - time.monotonic()
            if remaining <= 0:
                break
            time.sleep(min(0.1, remaining))
    except BaseException as exc:
        result["error_type"] = type(exc).__name__
        result["error"] = str(exc)[:500]
    finally:
        for number, handler in previous.items():
            signal.signal(number, handler)
        result["elapsed_seconds"] = round(time.monotonic() - start, 6)
        result["leader_returncode"] = proc.returncode
    return result


def child_limits(previous_mask):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (32 << 20, 32 << 20))
    signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)


def run_seal(control, candidate, evidence):
    global ACTIVE_CHILD
    executable = str(Path(sys.executable).resolve(strict=True))
    argv = [executable, "-B", str(control / PACKAGE / "final_full_gate.py"), "seal",
            "--root", str(candidate), "--commit", CANDIDATE, "--tree", CANDIDATE_TREE,
            "--output", str(evidence / "final-binding.json"), "--cache-epoch", "initial"]
    require(not (evidence / "final-binding.json").exists(), "Original seal output already exists")
    observation = {
        "schema": "p196.full-current-source-seal-command.v1", "status": "started",
        "argv": argv, "cwd": str(candidate), "started_at": now(),
        "timeout_seconds": 600, "returncode": None, "timed_out": False,
        "native_execution": False, "cache_restored": False,
        "child_environment_policy": "Fixed minimal noncredential environment; no network Git transport.",
    }
    write_json(evidence / "seal-command.started.json", observation)
    start = time.monotonic()
    error, proc = None, None
    cleanup = stop_child(None)
    with (evidence / "seal-command.stdout").open("xb") as stdout, \
            (evidence / "seal-command.stderr").open("xb") as stderr:
        try:
            previous_mask = signal.pthread_sigmask(
                signal.SIG_BLOCK, (signal.SIGTERM, signal.SIGINT, signal.SIGALRM))
            try:
                proc = subprocess.Popen(argv, cwd=candidate, env=clean_environment(),
                                        stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                        start_new_session=True,
                                        preexec_fn=lambda: child_limits(previous_mask))
                ACTIVE_CHILD = {"process": proc, "pid": proc.pid, "identity": None}
            finally:
                # Pending handled signals are honored only after registration.
                signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)
            observation["pid"] = proc.pid
            observation["process_group"] = proc.pid
            observation["group_identity"] = child_group_identity(ACTIVE_CHILD)
            try:
                wait_child_unreaped(ACTIVE_CHILD, 600)
            except subprocess.TimeoutExpired:
                observation["timed_out"] = True
        except BaseException as exc:
            error = exc
        finally:
            if ACTIVE_CHILD is None and proc is not None and proc.returncode is None:
                ACTIVE_CHILD = {"process": proc, "pid": proc.pid, "identity": None}
            if ACTIVE_CHILD is not None:
                cleanup = stop_child(ACTIVE_CHILD)
                if cleanup["process_group_absent"]:
                    ACTIVE_CHILD = None
            observation["returncode"] = None if proc is None else proc.returncode
            stdout.flush()
            stderr.flush()
            os.fsync(stdout.fileno())
            os.fsync(stderr.fileno())
    observation.update(status="completed", finished_at=now(),
                       elapsed_seconds=round(time.monotonic() - start, 6),
                       cleanup=cleanup, interrupted=error is not None or
                       bool(cleanup["signals_deferred_during_cleanup"]))
    for role in ("stdout", "stderr"):
        _raw, item = stable_read(evidence / ("seal-command." + role), 32 << 20)
        observation[role] = item
    write_json(evidence / "seal-command.json", observation)
    if error is not None:
        raise error
    require(cleanup["process_group_absent"] and not observation["interrupted"],
            "Owned source-seal group cleanup was incomplete or interrupted")
    require(not observation["timed_out"] and observation["returncode"] == 0,
            "Pinned source-seal command did not complete successfully")
    return observation


def validate_seal(raw, request, before):
    value = strict(raw)
    require(value.get("schema_version") == 1 and value.get("candidate_commit") == CANDIDATE and
            value.get("candidate_tree") == CANDIDATE_TREE and value.get("main_updated") is False,
            "Original seal identity or scope differs")
    require(value.get("cache_epoch") == "initial", "Unexpected seal cache epoch")
    expected_controls = {row["name"]: {key: row[key] for key in ("sha256", "bytes")}
                         for row in request["package_files"]}
    require(value.get("control_files") == expected_controls, "Seal package source identities differ")
    source = value["source"]
    inventory, mathematical, native, counts = (
        source["tracked_inventory"], source["mathematical_inputs"],
        source["native_inputs"], source["counts"])
    require(all(type(x) is dict for x in (inventory, mathematical, native, counts)),
            "Incomplete actual seal maps")
    side = {".gitattributes", "tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py"}
    require(set(native) == set(mathematical) | side, "Unexpected native selector result")
    require(all(name in inventory and native[name] == inventory[name] for name in native),
            "Native identities differ from actual tracked inventory")
    require(all(name in inventory and mathematical[name] == inventory[name]["blob"]
                for name in mathematical), "Mathematical identities differ from tracked inventory")
    require(source["tracked_fingerprint_sha256"] == hashlib.sha256(canonical(inventory)).hexdigest() and
            source["native_fingerprint_sha256"] == hashlib.sha256(canonical(native)).hexdigest() and
            source["mathematical_fingerprint_sha256"] == hashlib.sha256(canonical(mathematical)).hexdigest(),
            "Original seal fingerprint mismatch")
    require(all(type(counts.get(key)) is int and counts[key] > 0 for key in (
        "tracked_files", "native_inputs", "mathematical_inputs", "registry_fragments",
        "active_modules", "registered_projects", "registered_endpoints")), "Incomplete actual census")
    require(counts["tracked_files"] == len(inventory) and counts["native_inputs"] == len(native) and
            counts["mathematical_inputs"] == len(mathematical) and
            counts["active_modules"] == len(source["source_modules_sha256"]) and
            counts["registry_fragments"] == sum(name.startswith("lean/registry.d/") and name.endswith(".json")
                                                for name in mathematical), "Actual census/map mismatch")
    require(before["commit"] == value["candidate_commit"] and before["tree"] == value["candidate_tree"],
            "Original command checkout differs")
    return value


def emit_transport(evidence, observed):
    roles = (
        ("seal", "final-binding.json"), ("command_started", "seal-command.started.json"),
        ("command", "seal-command.json"), ("stdout", "seal-command.stdout"),
        ("stderr", "seal-command.stderr"), ("producer", "source-seal-producer.json"),
        ("request", "source-seal-request.json"), ("syntax_preflight", "syntax-preflight.json"),
    )
    files, bodies = [], []
    for ordinal, (role, name) in enumerate(roles):
        raw, identity = stable_read(evidence / name, MAX_SEAL)
        raw.decode("utf-8")
        require(not re.search(rb"(?:gh[pousr]_[A-Za-z0-9_]{20,}|github_pat_[A-Za-z0-9_]{20,})", raw),
                "Potential credential text is not transportable")
        count = (len(raw) + CHUNK - 1) // CHUNK
        files.append({"ordinal": ordinal, "role": role, "name": name,
                      **identity, "parts": count, "encoding": "base64-of-original-utf8"})
        bodies.append(raw)
    total = sum(len(raw) for raw in bodies)
    parts = sum(item["parts"] for item in files)
    require(total <= MAX_TOTAL and parts <= MAX_FRAMES, "Original evidence exceeds transport limits")
    descriptor_hash = hashlib.sha256(canonical(files)).hexdigest()
    transfer_id = hashlib.sha256(canonical({"provider": observed, "files": files})).hexdigest()
    common = {"schema": "p196.full-current-source-seal-transport.v1", "transfer_id": transfer_id}
    lines = []
    def add(marker, value):
        line = marker + " " + json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        require(len(line.encode("ascii")) + 1 <= MAX_LINE, "Transport line exceeds bound")
        lines.append(line)
    add("P196_SOURCE_SEAL_BEGIN_V1", {**common, "provider": observed, "file_count": len(files),
        "total_raw_bytes": total, "chunk_count": parts, "chunk_bytes": CHUNK,
        "files_sha256": descriptor_hash, "native_acceptance": False})
    sequence = 0
    for item, raw in zip(files, bodies):
        add("P196_SOURCE_SEAL_FILE_V1", {**common, **item})
        for part in range(item["parts"]):
            offset = part * CHUNK
            body = raw[offset:offset + CHUNK]
            encoded = base64.b64encode(body).decode("ascii")
            add("P196_SOURCE_SEAL_CHUNK_V1", {
                **common, "sequence": sequence, "file": item["ordinal"], "part": part,
                "offset": offset, "bytes": len(body), "sha256": hashlib.sha256(body).hexdigest(),
                "base64_ascii_sha256": hashlib.sha256(encoded.encode("ascii")).hexdigest(), "data": encoded})
            sequence += 1
        add("P196_SOURCE_SEAL_FILE_END_V1", {**common, "ordinal": item["ordinal"],
            "parts": item["parts"], "bytes": item["bytes"], "sha256": item["sha256"],
            "git_blob": item["git_blob"]})
    add("P196_SOURCE_SEAL_END_V1", {**common, "status": "SOURCE_SEAL_BYTES_COMPLETE",
        "file_count": len(files), "total_raw_bytes": total, "chunk_count": sequence,
        "files_sha256": descriptor_hash, "seal": files[0], "producer_receipt": files[5],
        "native_acceptance": False})
    wire_bytes = sum(len(line.encode("ascii")) + 1 for line in lines)
    require(wire_bytes <= MAX_WIRE, "Framed stdout exceeds complete wire bound")
    for item, raw in zip(files, bodies):
        current, current_id = stable_read(evidence / item["name"], MAX_SEAL)
        require(current == raw and all(current_id[key] == item[key] for key in (
            "bytes", "sha256", "git_blob", "filesystem_mode")), "Original evidence changed before framing")
    plan = {"schema": "p196.full-current-source-seal-transport-plan.v1", **common,
            "files": files, "wire_bytes": wire_bytes, "line_count": len(lines),
            "chunk_count": sequence, "status": "PREPARED_NOT_YET_EMITTED"}
    write_json(evidence / "transport-plan.json", plan)
    for line in lines:
        print(line, flush=True)
    completion = {**common, "status": "SOURCE_SEAL_TRANSPORT_EMITTED",
                  "wire_bytes": wire_bytes, "line_count": len(lines), "chunk_count": sequence,
                  "files_sha256": descriptor_hash, "native_acceptance": False, "completed_at": now()}
    write_json(evidence / "transport-completion.json", completion)
    return completion


def main():
    global ACTIVE_CHILD
    observed = None
    evidence = None
    owned_output = False
    result = 1
    for number in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(number, interrupted)
    signal.alarm(840)
    try:
        require(os.name == "posix" and sys.version_info >= (3, 11) and
                all(hasattr(os, key) for key in ("waitid", "WNOWAIT", "P_PID")) and
                hasattr(signal, "pthread_sigmask"),
                "Unsupported metadata runtime")
        observed = provider()
        workspace = real_path(os.environ["GITHUB_WORKSPACE"], directory=True)
        runner_temp = real_path(os.environ["RUNNER_TEMP"], directory=True)
        control = real_path(str(workspace / ".source-seal-control"), directory=True)
        candidate = real_path(str(workspace / ".source-seal-candidate"), directory=True)
        evidence = real_path(str(runner_temp / "full-current-source-seal-d107-checkout-repair"), directory=True)
        require(os.environ.get("P196_EVIDENCE") == str(evidence), "Evidence locator differs")
        require(not evidence.is_relative_to(workspace) and control != candidate, "Checkout/output scopes overlap")
        owner_raw, _owner_id = stable_read(evidence / "owner.json", 65536)
        owner = strict(owner_raw)
        require(owner.get("schema") == "p196.full-current-source-seal-owner.v1" and
                owner.get("provider") == observed and owner.get("path") == str(evidence),
                "Evidence directory is not owned by this invocation")
        owned_output = True
        require(set(p.name for p in evidence.iterdir()) == {"owner.json", "syntax-preflight.json"},
                "Evidence directory contains prior results")
        request_raw, request_id = stable_read(control / REQUEST_PATH, 65536)
        require(all(request_id[k] == REQUEST_PIN[k] for k in REQUEST_PIN), "Request bytes differ")
        request = strict(request_raw)
        require(request["repository"] == REPOSITORY and request["branch"] == BRANCH and
                request["expected_controller_parent"] == PARENT and
                request["candidate"] == {"commit": CANDIDATE, "tree": CANDIDATE_TREE},
                "Request provider/candidate contract differs")
        self_path = real_path(str(Path(__file__).resolve(strict=True)))
        require(self_path == control / SELF_PATH, "Unexpected producer entrypoint")
        _self_raw, self_id = stable_read(self_path, 1 << 20)
        controller_before = authenticate_control(control, observed, request)
        syntax_raw, syntax_id = stable_read(evidence / "syntax-preflight.json", 65536)
        syntax = strict(syntax_raw)
        syntax_contract = request["syntax_preflight"]
        require(syntax.get("schema") == syntax_contract["schema"] and
                syntax.get("status") == "SYNTAX_PARSE_COMPILE_PASS" and
                syntax.get("provider") == observed and
                syntax.get("observer_executed") is False and syntax.get("pyc_written") is False,
                "Original syntax preflight did not pass in this invocation")
        producer_pin = {key: self_id[key] for key in ("bytes", "sha256", "git_blob")}
        observer_pin = {key: syntax_contract["observer_heredoc"][key]
                        for key in ("bytes", "sha256", "git_blob")}
        require(syntax.get("targets") == [
            {"role": "producer", "path": SELF_PATH, "identity": producer_pin,
             "ast_parse": True, "compile": True, "executed_by_preflight": False},
            {"role": "native_observer", "path": PACKAGE + "/workflow.yml.in#P196_OBSERVE_PY",
             "identity": observer_pin, "ast_parse": True, "compile": True,
             "executed_by_preflight": False}],
            "Syntax preflight input identities or operations differ")
        require(syntax.get("observer_workflow") == syntax_contract["observer_workflow"],
                "Syntax preflight workflow identity differs")
        candidate_before = checkout_state(candidate, CANDIDATE, CANDIDATE_TREE)
        write_bytes(evidence / "source-seal-request.json", request_raw)
        write_json(evidence / "source-before.json", {
            "provider": observed, "controller": controller_before, "candidate": candidate_before,
            "request": request_id, "producer": self_id, "observed_at": now()})
        command = run_seal(control, candidate, evidence)
        raw, seal_id = stable_read(evidence / "final-binding.json", MAX_SEAL)
        value = validate_seal(raw, request, candidate_before)
        controller_after = authenticate_control(control, observed, request)
        candidate_after = checkout_state(candidate, CANDIDATE, CANDIDATE_TREE)
        require(controller_before == controller_after and candidate_before == candidate_after,
                "Read-only checkout boundary changed")
        command_raw, command_id = stable_read(evidence / "seal-command.json", 1 << 20)
        receipt = {
            "schema": "p196.full-current-source-seal-producer.v1", "status": "SOURCE_SEAL_VALIDATED",
            "recorded_at": now(), "provider": observed, "request": request_id, "producer": self_id,
            "controller_before": controller_before, "controller_after": controller_after,
            "candidate_before": candidate_before, "candidate_after": candidate_after,
            "original_seal": seal_id, "actual_counts": value["source"]["counts"],
            "command_receipt": command_id, "command_returncode": command["returncode"],
            "syntax_preflight": syntax_id,
            "actual_selector": "Unchanged pinned snapshot plus four declared native side inputs",
            "original_seal_bytes_modified": False, "native_verification": "not-run",
            "cache_restored": False, "repository_mutated": False, "remote_refs_mutated": False,
            "transport_status": "NOT_YET_EMITTED",
        }
        write_json(evidence / "source-seal-producer.json", receipt)
        completion = emit_transport(evidence, observed)
        print("P196_SOURCE_SEAL_RESULT_V1 " + json.dumps({
            "status": "SOURCE_SEAL_PRODUCER_PASS", "transport": completion,
            "seal": seal_id, "native_acceptance": False}, sort_keys=True), flush=True)
        result = 0
    except BaseException as exc:
        signal.alarm(0)
        cleanup = stop_child(ACTIVE_CHILD)
        ACTIVE_CHILD = None
        failure = {"schema": "p196.full-current-source-seal-failure.v1",
                   "status": "SOURCE_SEAL_PRODUCER_FAILED", "recorded_at": now(),
                   "provider": observed, "error_type": type(exc).__name__,
                   "error": str(exc)[:1000], "owned_child_cleanup": cleanup,
                   "original_partial_outputs_preserved": True, "native_acceptance": False}
        if owned_output and evidence is not None and evidence.is_dir() and not evidence.is_symlink():
            try:
                write_json(evidence / "producer-failure.json", failure)
            except BaseException:
                failure["failure_receipt_write_failed"] = True
        print("P196_SOURCE_SEAL_FAILURE_V1 " + json.dumps(failure, sort_keys=True), flush=True)
    finally:
        signal.alarm(0)
    return result


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
