#!/usr/bin/env python3
"""Bounded source-bound unittest discovery; never a test runner or native gate."""
import argparse
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import selectors
import signal
import shutil
import stat
import subprocess
import sys
import time

REPO = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-test-discovery301"
PARENT = "1f1939907a2da3fd91bcda1b6eea56559753484d"
FENCES = {"assembly": 29, "transport": 31, "organization": 35}
MIB = 1048576
INTERRUPTED = None


def need(ok, message):
    if not ok:
        raise ValueError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def triple(value):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}, "Exact pin fields")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= 64 * MIB, "Exact pin size")
    need(re.fullmatch("[0-9a-f]{64}", value["sha256"]) is not None, "SHA256")
    need(re.fullmatch("[0-9a-f]{40}", value["git_blob"]) is not None, "Git blob")
    return value

def pairs(items):
    out = {}
    for key, value in items:
        need(key not in out, "Duplicate JSON key")
        out[key] = value
    return out

def parsed(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()

def clean_path(path):
    path = Path(os.path.abspath(path))
    for item in (path, *path.parents):
        if item.exists() or item.is_symlink():
            need(not stat.S_ISLNK(item.lstat().st_mode), "Symlink path component")
    return path

def read_file(path, maximum, expected=None):
    path = clean_path(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, "Single-link regular input")
        need(before.st_size <= maximum, "Input size bound")
        raw = bytearray()
        while True:
            block = os.read(fd, min(65536, maximum + 1 - len(raw)))
            if not block:
                break
            raw.extend(block)
            need(len(raw) <= maximum, "Input overflow")
        after = os.fstat(fd)
        fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink", "st_mode")
        need(all(getattr(before, k) == getattr(after, k) for k in fields), "Input changed while read")
        need(len(raw) == before.st_size, "Complete input")
    finally:
        os.close(fd)
    raw = bytes(raw)
    if expected is not None:
        need(pin(raw) == triple(expected), "Whole input identity")
    return raw

def file_pin(path, maximum):
    path = clean_path(path)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= maximum,
             "Bounded regular file")
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
        count = 0
        while True:
            block = os.read(fd, 65536)
            if not block:
                break
            count += len(block)
            need(count <= maximum, "File overflow")
            sha.update(block)
            git.update(block)
        after = os.fstat(fd)
        fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink", "st_mode")
        need(count == before.st_size and all(getattr(before, k) == getattr(after, k) for k in fields),
             "File changed while hashed")
        return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
    finally:
        os.close(fd)

def write_new(path, raw, maximum=MIB):
    need(len(raw) <= maximum, "Output size bound")
    path = clean_path(path)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as out:
            out.write(raw)
            out.flush()
            os.fsync(fd)
        need(os.fstat(fd).st_nlink == 1, "Exclusive output link")
    finally:
        os.close(fd)
    return pin(raw)

def clock():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def mark_interrupt(signum, frame):
    global INTERRUPTED
    INTERRUPTED = signum

def alive(group):
    try:
        os.killpg(group, 0)
        return True
    except ProcessLookupError:
        return False

def kill(group, signum):
    try:
        os.killpg(group, signum)
    except ProcessLookupError:
        pass

def limits(cpu):
    resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 1))
    resource.setrlimit(resource.RLIMIT_AS, (1024 * MIB, 1024 * MIB))
    resource.setrlimit(resource.RLIMIT_STACK, (64 * MIB, 64 * MIB))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MIB, MIB))

def execute(label, argv, cwd, work, output, wall, term, reap, cpu, cap=MIB):
    """Capture two independent complete streams; overflow is always a failure."""
    work.mkdir(mode=0o700)
    home, tmp = work / "home", work / "tmp"
    home.mkdir(mode=0o700)
    tmp.mkdir(mode=0o700)
    env = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(home), "TMPDIR": str(tmp),
           "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TZ": "UTC", "GIT_CONFIG_NOSYSTEM": "1",
           "PYTHONOPTIMIZE": "0", "PYTHONDONTWRITEBYTECODE": "1", "GIT_OPTIONAL_LOCKS": "0",
           "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0"}
    streams, handles, selected = {}, {}, selectors.DefaultSelector()
    for role in ("stdout", "stderr"):
        path = output / (label + "." + role)
        fd = os.open(clean_path(path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        handles[role] = os.fdopen(fd, "wb")
        streams[role] = {"path": path.name, "observed_bytes": 0, "retained_bytes": 0,
                         "overflow": False, "eof": False}
    start, started = time.monotonic(), clock()
    proc, terminating, killed, timed_out, error = None, None, False, False, None
    leftover_descendants = False
    before_cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, close_fds=True,
                                start_new_session=True, preexec_fn=lambda: limits(cpu))
        for role in ("stdout", "stderr"):
            pipe = getattr(proc, role)
            os.set_blocking(pipe.fileno(), False)
            selected.register(pipe, selectors.EVENT_READ, role)
        while selected.get_map() or proc.poll() is None:
            now = time.monotonic()
            if now - start >= wall:
                timed_out = True
            bad = timed_out or INTERRUPTED is not None or any(v["overflow"] for v in streams.values())
            if proc.poll() is not None and alive(proc.pid):
                leftover_descendants = True
                bad = True
            if bad and terminating is None:
                terminating = now
                kill(proc.pid, signal.SIGTERM)
            if terminating is not None and now - terminating >= term and not killed:
                kill(proc.pid, signal.SIGKILL)
                killed = True
            if terminating is not None and now - terminating >= term + reap:
                break
            for key, _ in selected.select(0.05):
                role, pipe = key.data, key.fileobj
                block = os.read(pipe.fileno(), 65536)
                if not block:
                    streams[role]["eof"] = True
                    selected.unregister(pipe)
                    pipe.close()
                    continue
                row = streams[role]
                row["observed_bytes"] += len(block)
                room = max(0, cap - row["retained_bytes"])
                keep = block[:room]
                handles[role].write(keep)
                row["retained_bytes"] += len(keep)
                if len(block) > room:
                    row["overflow"] = True
        if proc.poll() is None:
            kill(proc.pid, signal.SIGKILL)
            killed = True
            try:
                proc.wait(timeout=max(0.0, (terminating if terminating is not None else start + wall) + term + reap - time.monotonic()))
            except subprocess.TimeoutExpired:
                pass
    except BaseException as exc:
        error = type(exc).__name__ + ": " + str(exc)[:160]
    finally:
        if proc is not None and proc.poll() is not None and alive(proc.pid):
            leftover_descendants = True
        if proc is not None and (proc.poll() is None or alive(proc.pid)):
            kill(proc.pid, signal.SIGKILL)
            killed = True
            try:
                proc.wait(timeout=max(0.0, (terminating if terminating is not None else start + wall) + term + reap - time.monotonic()))
            except subprocess.TimeoutExpired:
                pass
        for key in list(selected.get_map().values()):
            key.fileobj.close()
        selected.close()
        for out in handles.values():
            out.flush()
            os.fsync(out.fileno())
            out.close()
    reaped = proc is not None and proc.poll() is not None
    group_absent = proc is not None and not alive(proc.pid)
    after_cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    for role, row in streams.items():
        row["identity"] = file_pin(output / row["path"], cap)
        row["complete"] = row["eof"] and not row["overflow"]
    result = {"schema": "p196.infrastructure-probe.phase.v1", "phase": label, "argv": argv,
              "cwd": str(cwd), "started_at": started, "finished_at": clock(),
              "elapsed_seconds": time.monotonic() - start,
              "cpu_seconds": after_cpu.ru_utime + after_cpu.ru_stime - before_cpu.ru_utime - before_cpu.ru_stime,
              "returncode": proc.returncode if reaped else None, "timed_out": timed_out,
              "interruption_signal": INTERRUPTED, "termination_requested": terminating is not None,
              "SIGKILL_requested": killed, "process_reaped": reaped, "group_absent": group_absent,
              "leftover_descendants": leftover_descendants,
              "error": error, "streams": streams,
              "limits": {"wall": wall, "term": term, "reap": reap, "cpu_soft": cpu, "cpu_hard": cpu + 1,
                         "AS": 1024 * MIB, "stack": 64 * MIB, "FSIZE": MIB, "each_stream": cap}}
    result["capture_passed"] = bool(reaped and group_absent and proc.returncode == 0 and
        not timed_out and not leftover_descendants and INTERRUPTED is None and error is None and all(x["complete"] for x in streams.values()))
    return result

def git_value(label, args, repository, root, log):
    out = root / "git-capture"
    out.mkdir(mode=0o700, exist_ok=True)
    result = execute(label, ["/usr/bin/git", "-C", str(repository)] + args, repository,
                     root / ("work-" + label), out, 15, 1, 2, 10, 8192)
    raw = read_file(out / (label + ".stdout"), 8192)
    err = read_file(out / (label + ".stderr"), 8192)
    log.append({"receipt": result, "stdout_base64": base64.b64encode(raw).decode(),
                "stderr_base64": base64.b64encode(err).decode()})
    need(result["capture_passed"], "Fixed Git metadata command failed: " + label)
    return raw

def control_pin(name):
    raw = os.environ["P196_" + name + "_PIN"]
    value = triple(parsed(raw.encode()))
    need(json.dumps(value, sort_keys=True, separators=(",", ":")) == raw, "Canonical control pin")
    return value

def validate_controls(controller, manifest):
    names = ("SOURCE", "INPUT", "AUTHORITY")
    pins = {name: control_pin(name) for name in names}
    need(len({p["git_blob"] for p in pins.values()}) == 3, "Distinct current controls")
    raw = {name: read_file(controller / ("control/Root-" + name + ".json"), 65536, pins[name])
           for name in names}
    values = {name: parsed(body) for name, body in raw.items()}
    source, inputs, grant = (values[name] for name in names)
    need(source["schema"] == "p196.test-discovery.Root-SOURCE.v1" and
         source["issuer"] == "Root" and source["organizer_id"] == 301 and
         source["approval"] == "APPROVE_FIXED_SOURCE_ONLY", "Genuine SOURCE fields")
    expected_manifest = pin(read_file(controller / "control/manifest.json", 131072))
    need(source["manifest"] == expected_manifest, "SOURCE manifest")
    for key in ("source_packet", "independent_review", "workflow_template"):
        triple(source[key])
    for key in ("proposal", "final11_source", "final11_review"):
        need(source[key] == manifest[key], "SOURCE exact accepted subject: " + key)
    need(inputs["schema"] == "p196.test-discovery.Root-INPUT.v1" and
         inputs["issuer"] == "Root" and inputs["organizer_id"] == 301, "Genuine INPUT fields")
    need(inputs["source_control"] == pins["SOURCE"] and inputs["manifest"] == expected_manifest and
         manifest["source_cut"] is None and inputs["subjects"] == manifest["subjects"] and
         inputs["branch"] == BRANCH and inputs["controller_parent"] == PARENT,
         "Exact fixed input and controller context")
    selected = snapshot_spec(inputs["source_cut"])
    need(grant["schema"] == "p196.test-discovery.Root-AUTHORITY.v1" and
         grant["issuer"] == "Root" and grant["organizer_id"] == 301, "Genuine authority fields")
    need(grant["repository"] == REPO and grant["branch"] == BRANCH and grant["controller_parent"] == PARENT and
         grant["source_control"] == pins["SOURCE"] and grant["input_control"] == pins["INPUT"] and
         grant["manifest"] == expected_manifest and grant["ownership"] == FENCES and
         encoded(grant["uses"]) == encoded(manifest["uses"]) and
         grant["source_commit"] == selected["commit"] and grant["source_tree"] == selected["tree"],
         "Exact authority scope")
    need(set(grant["ownership_evidence"]) == set(FENCES), "Complete ownership receipts")
    for value in grant["ownership_evidence"].values():
        triple(value)
    issued = dt.datetime.fromisoformat(grant["issued_at"].replace("Z", "+00:00"))
    expires = dt.datetime.fromisoformat(grant["expires_at"].replace("Z", "+00:00"))
    now = dt.datetime.now(dt.timezone.utc)
    need(issued.tzinfo is not None and expires.tzinfo is not None and issued <= now < expires and
         0 < (expires - issued).total_seconds() <= 7200, "Current finite authority time")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
         "Exact first-attempt push context")
    event = parsed(read_file(os.environ["GITHUB_EVENT_PATH"], MIB))
    need(event["before"] == "0" * 40 and event["after"] == os.environ["GITHUB_SHA"] and
         event["created"] is True and event["deleted"] is False and event["forced"] is False,
         "First-created nonforce event")
    workflow = read_file(controller / ".github/workflows/infrastructure-probe.yml", 65536)
    text = workflow.decode()
    for name in names:
        literal = os.environ["P196_" + name + "_PIN"]
        need(text.count(literal) == 1, "Exact workflow control substitution")
        text = text.replace(literal, "__ROOT_" + name + "_PIN_JSON__")
    need(text.count(selected["commit"]) == 1, "One exact source checkout selector")
    text = text.replace(selected["commit"], "__ROOT_SNAPSHOT_COMMIT__")
    need(pin(text.encode()) == source["workflow_template"], "Complete rendered workflow inverse")
    return raw, pins, {"issued_at": grant["issued_at"], "expires_at": grant["expires_at"],
                      "ownership": grant["ownership"], "ownership_evidence": grant["ownership_evidence"]}

def controller_snapshot(controller, paths):
    return {path: file_pin(controller / path, 2 * MIB) for path in paths}

def subject_snapshot(root, manifest):
    result = {}
    for row in manifest["subject_files"]:
        result[row["path"]] = file_pin(root / row["path"], MIB)
        need(result[row["path"]] == row["identity"], "Subject whole identity: " + row["path"])
    return result

def materialize_subjects(controller, root, manifest):
    bundle = parsed(read_file(controller / "control/subjects.json", 2 * MIB, manifest["subjects"]))
    need(bundle["schema"] == "p196.test-discovery.subject-bundle.v1" and
         len(bundle["files"]) == 2 and
         [{k: r[k] for k in ("path", "mode", "identity")} for r in bundle["files"]] == manifest["subject_files"],
         "Complete fixed subject domain")
    for row in bundle["files"]:
        path = row["path"]
        need(re.fullmatch(r"measurement/exact-final11-(discovery|interpreter)[.]py", path) is not None and
             ".." not in Path(path).parts and row["mode"] == "100644", "Safe exact subject path")
        raw = row["complete_utf8"].encode()
        need(pin(raw) == row["identity"], "Bundle body identity")
        target = root / path
        target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        write_new(target, raw)
        os.chmod(target, 0o400)
    return subject_snapshot(root, manifest)

def tree_hash(rows):
    trie = {}
    for path, mode, blob in rows:
        parts = path.split("/")
        current = trie
        for part in parts[:-1]:
            current = current.setdefault(part, {})
            need(isinstance(current, dict), "Tree path collision")
        need(parts[-1] not in current, "Duplicate tree leaf")
        current[parts[-1]] = (mode, blob)
    def build(node):
        chunks = []
        for name, value in sorted(node.items(), key=lambda pair: pair[0] + ("/" if isinstance(pair[1], dict) else "")):
            mode, blob = ("40000", build(value)) if isinstance(value, dict) else value
            chunks.append(mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(blob))
        raw = b"".join(chunks)
        return hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    return build(trie)

def snapshot_spec(value):
    need(isinstance(value, dict) and set(value) ==
         {"commit", "tree", "tools_tree", "files", "source_review", "actual_review",
          "Root_adoption", "import_closure_review", "Main32_Main33_selection"},
         "Complete independently reviewed snapshot selection")
    for key in ("commit", "tree", "tools_tree"):
        need(isinstance(value[key], str) and re.fullmatch("[0-9a-f]{40}", value[key]) is not None,
             "Immutable source selector")
    for key in ("source_review", "actual_review", "Root_adoption",
                "import_closure_review", "Main32_Main33_selection"):
        triple(value[key])
    rows = value["files"]
    need(isinstance(rows, list) and 0 < len(rows) <= 128, "Bounded complete tools inventory")
    paths, tuples, total = [], [], 0
    for row in rows:
        need(isinstance(row, dict) and set(row) == {"path", "mode", "identity"},
             "Exact snapshot leaf fields")
        path = row["path"]
        need(isinstance(path, str) and len(path.encode()) <= 256 and
             re.fullmatch(r"tools/(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+", path) is not None and
             all(part not in (".", "..") for part in Path(path).parts),
             "Safe tools-only source path")
        need(row["mode"] in ("100644", "100755"), "Regular source modes")
        identity = triple(row["identity"])
        need(identity["bytes"] <= MIB, "Existing per-subject file bound")
        total += identity["bytes"]
        paths.append(path)
        tuples.append((path[6:], row["mode"], identity["git_blob"]))
    need(paths == sorted(set(paths)) and total <= 55123794,
         "Complete sorted unique source inventory within predecessor source-byte bound")
    need(any(Path(path).name.startswith("test_") and path.endswith(".py") for path in paths),
         "Actual tool test domain")
    need(tree_hash(tuples) == value["tools_tree"], "Complete inventory reconstructs tools tree")
    return value


def raw_root_entries(raw, expected):
    need(hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == expected,
         "Whole raw source root identity")
    result, order, offset = {}, [], 0
    while offset < len(raw):
        space = raw.index(b" ", offset)
        zero = raw.index(b"\0", space + 1)
        mode = raw[offset:space].decode("ascii")
        name = raw[space + 1:zero].decode("utf-8")
        need(mode in ("40000", "100644", "100755") and name not in ("", ".", "..") and
             "/" not in name and name not in result and zero + 21 <= len(raw),
             "Complete typed root entry")
        result[name] = {"mode": mode, "git": raw[zero + 1:zero + 21].hex()}
        order.append((name + ("/" if mode == "40000" else "")).encode())
        offset = zero + 21
    need(offset == len(raw) and order == sorted(order), "Canonical full root ordering")
    return result


def authenticate_snapshot(checkout, root, selected, log, label):
    selected = snapshot_spec(selected)
    head = git_value(label + "-head", ["rev-parse", "--verify", "HEAD"], checkout, root, log).strip().decode()
    body = git_value(label + "-commit", ["cat-file", "-p", "HEAD"], checkout, root, log)
    need(head == selected["commit"] and
         hashlib.sha1(b"commit " + str(len(body)).encode() + b"\0" + body).hexdigest() == head,
         "Complete immutable source commit")
    header = body.split(b"\n\n", 1)[0].decode().splitlines()
    need([line[5:] for line in header if line.startswith("tree ")] == [selected["tree"]],
         "Exact source commit tree")
    raw = git_value(label + "-root", ["cat-file", "tree", selected["tree"]], checkout, root, log)
    entries = raw_root_entries(raw, selected["tree"])
    need(entries.get("tools") == {"mode": "40000", "git": selected["tools_tree"]},
         "Source tools subtree membership")
    return {"commit": head, "tree": selected["tree"], "tools_tree": selected["tools_tree"],
            "complete_root_entries": entries}


def source_snapshot(checkout, selected):
    checkout = clean_path(checkout)
    need(checkout.is_dir() and not checkout.is_symlink(), "Source directory")
    need(sorted(path.name for path in checkout.iterdir()) == [".git", "tools"],
         "Only exact tools sparse materialization")
    need((checkout / ".git").is_dir() and not (checkout / ".git").is_symlink(),
         "Ordinary detached source checkout")
    expected = {row["path"]: row for row in selected["files"]}
    directories = set()
    for path in expected:
        directories.update(str(parent) for parent in Path(path).parents if str(parent) != ".")
    observed, result = [], {}
    for here, dirs, files in os.walk(checkout / "tools", followlinks=False):
        relative = str(Path(here).relative_to(checkout))
        need(relative in directories and not Path(here).is_symlink(), "Exact source directory domain")
        for name in dirs:
            item = clean_path(Path(here) / name)
            need(item.is_dir() and str(item.relative_to(checkout)) in directories,
                 "No extra source directory")
        for name in files:
            item = clean_path(Path(here) / name)
            path = str(item.relative_to(checkout))
            need(path in expected, "No unbound source file")
            row = expected[path]
            mode = "100755" if item.lstat().st_mode & 0o111 else "100644"
            result[path] = {"mode": mode, "identity": file_pin(item, MIB)}
            need(result[path] == {"mode": row["mode"], "identity": row["identity"]},
                 "Complete selected source body and mode")
            observed.append(path)
    need(sorted(observed) == sorted(expected), "All selected source files exist exactly once")
    return result


def interpreter_snapshot():
    target = Path(sys.executable).resolve(strict=True)
    alias = shutil.which("python3", path="/usr/local/bin:/usr/bin:/bin")
    need(alias is not None and Path(alias).resolve(strict=True) == target,
         "PATH python3 is the same exact interpreter")
    need(sys.implementation.name == "cpython" and sys.version_info.major == 3 and
         sys.flags.dont_write_bytecode == 1 and sys.flags.optimize == 0,
         "Unoptimized bytecode-free CPython supervisor")
    return {"path": str(target), "identity": file_pin(target, 64 * MIB),
            "path_python3_alias": alias, "version": list(sys.version_info[:3]),
            "implementation": sys.implementation.name}


def validate_measurement(row, printed, runtime, checkout, label):
    complete = (row["process_reaped"] and row["group_absent"] and not row["timed_out"] and
        not row["leftover_descendants"] and row["interruption_signal"] is None and
        row["error"] is None and all(stream["complete"] for stream in row["streams"].values()))
    need(complete, "Complete bounded measurement streams, exit and cleanup")
    need(isinstance(printed, dict) and printed["python"] == runtime["path"] and
         printed["version"] == runtime["version"] and printed["cwd"] == str(checkout) and
         type(printed["dont_write_bytecode"]) is int and printed["dont_write_bytecode"] == 1 and
         type(printed["optimize"]) is int and printed["optimize"] == 0,
         "Exact observed interpreter, cwd and original flags")
    if label == "interpreter":
        need(set(printed) == {"python", "version", "cwd", "dont_write_bytecode", "optimize"} and
             row["returncode"] == 0 and row["capture_passed"], "Original interpreter probe success")
        return {"measurement_complete": True, "status": "passed", "outcome_kind": "interpreter_confirmed"}
    need(label == "discovery" and set(printed) ==
         {"status", "python", "version", "dont_write_bytecode", "optimize", "cwd", "ids",
          "collected_count", "unique_count", "failed_imports", "declared_skips", "loader_errors",
          "tests_executed_by_probe"}, "Exact original discovery result fields")
    ids = printed["ids"]
    need(isinstance(ids, list) and ids and all(isinstance(item, str) and item for item in ids) and
         type(printed["collected_count"]) is int and type(printed["unique_count"]) is int and
         len(ids) == len(set(ids)) == printed["collected_count"] == printed["unique_count"],
         "Complete unique actual collected IDs")
    need(printed["failed_imports"] == [] and printed["declared_skips"] == [] and
         printed["loader_errors"] == [] and type(printed["tests_executed_by_probe"]) is int and
         printed["tests_executed_by_probe"] == 0, "No import, skip, loader or test-runner credit")
    matches = len(ids) == 968
    need(printed["status"] == ("passed" if matches else "failed") and
         row["returncode"] == (0 if matches else 1) and row["capture_passed"] is matches,
         "Unchanged original 968 predicate and true exit")
    return {"measurement_complete": True, "status": "passed" if matches else "failed",
            "outcome_kind": "matches_prior_968" if matches else "complete_count_mismatch",
            "collected_count": len(ids), "unique_count": len(set(ids)), "ordered_ids": pin(encoded(ids)),
            "complete_ids_stdout": row["streams"]["stdout"]["identity"],
            "unchanged_968_check_passed": matches, "tests_executed_by_program": 0,
            "Final11_admission": False}

def authorize(controller, root):
    output = root / "evidence"
    root.mkdir(mode=0o700)
    output.mkdir(mode=0o700)
    result = {"schema": "p196.test-discovery.authorization-result.v1", "status": "failed",
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1, "started_at": clock(),
              "git_commands": [], "source_cut_materialized": False}
    try:
        manifest_raw = read_file(controller / "control/manifest.json", 131072)
        manifest = parsed(manifest_raw)
        need(manifest["schema"] == "p196.test-discovery.manifest.v1" and
             manifest["repository"] == REPO and manifest["branch"] == BRANCH and
             manifest["controller_parent"] == PARENT and manifest["ownership"] == FENCES, "Fixed manifest context")
        for key, filename in (("runner", "run.py"), ("publisher", "publish.py")):
            need(file_pin(controller / ("control/" + filename), MIB) == manifest[key], "Producer whole identity")
        need(file_pin(controller / "control/subjects.json", 2 * MIB) == manifest["subjects"], "Bundle whole identity")
        raw_controls, pins, ownership = validate_controls(controller, manifest)
        for name, raw in raw_controls.items():
            write_new(output / ("Root-" + name + ".json"), raw, 65536)
        sha = os.environ["GITHUB_SHA"]
        need(re.fullmatch("[0-9a-f]{40}", sha) is not None, "Actual controller SHA")
        head = git_value("controller-head", ["rev-parse", "--verify", "HEAD"], controller, root, result["git_commands"]).strip().decode()
        body = git_value("controller-commit", ["cat-file", "-p", "HEAD"], controller, root, result["git_commands"])
        need(head == sha and hashlib.sha1(b"commit " + str(len(body)).encode() + b"\0" + body).hexdigest() == sha,
             "Actual complete controller commit")
        header = body.split(b"\n\n", 1)[0].decode().splitlines()
        parents = [line[7:] for line in header if line.startswith("parent ")]
        trees = [line[5:] for line in header if line.startswith("tree ")]
        need(parents == [PARENT] and len(trees) == 1, "Sole selected controller parent")
        raw_tree = git_value("controller-leaves", ["ls-tree", "-r", "-z", "--full-tree", "HEAD"],
                             controller, root, result["git_commands"])
        rows = []
        for item in raw_tree.split(b"\0"):
            if not item:
                continue
            metadata, path = item.split(b"\t", 1)
            mode, kind, blob = metadata.decode().split()
            need(kind == "blob" and mode == "100644", "Typed controller regular leaf")
            rows.append((path.decode("ascii"), mode, blob))
        need(sorted(path for path, _, _ in rows) == sorted(manifest["controller_files"]) and len(rows) == 8,
             "Minimal exact control tree; no inherited workflow")
        snapshots = controller_snapshot(controller, manifest["controller_files"])
        need(all(snapshots[path]["git_blob"] == blob for path, _, blob in rows) and tree_hash(rows) == trees[0],
             "All controller leaves and raw root")
        subjects = root / "subjects"
        subjects.mkdir(mode=0o700)
        subject_pins = materialize_subjects(controller, subjects, manifest)
        need(INTERRUPTED is None, "Authorization interrupted or timed out")
        result.update(status="passed", controller={"commit": sha, "tree": trees[0], "parents": parents},
                      manifest=pin(manifest_raw), controls=pins, ownership=ownership,
                      controller_files=snapshots, subject_files=subject_pins, Python=sys.version)
    except BaseException as exc:
        result["error"] = type(exc).__name__ + ": " + str(exc)[:240]
    result["finished_at"] = clock()
    write_new(output / "authorization.json", encoded(result))
    print(json.dumps({"phase": "authorization", "status": result["status"],
                      "receipt": file_pin(output / "authorization.json", MIB)}, sort_keys=True))
    return 0 if result["status"] == "passed" else 1

def phase_run(phase, controller, checkout, root, manifest, selected, runtime):
    output, subjects = root / "evidence", root / "subjects"
    row, source_before = None, None
    try:
        source_before = source_snapshot(checkout, selected)
        program_before = subject_snapshot(subjects, manifest)
        need(interpreter_snapshot() == runtime, "Observed interpreter unchanged before child")
        program = read_file(subjects / phase["program"], MIB).decode("utf-8")
        executable = runtime["path"] if phase["name"] == "discovery" else runtime["path_python3_alias"]
        argv = [executable, "-B", "-c", program]
        row = execute(phase["name"], argv, checkout, root / ("work-" + phase["name"]),
                      output, phase["wall"], phase["term"], phase["reap"], phase["cpu"])
        row["status"] = "failed"
        row["measurement_complete"] = False
        raw = read_file(output / (phase["name"] + ".stdout"), MIB)
        printed = parsed(raw)
        row.update(validate_measurement(row, printed, runtime, checkout, phase["name"]))
        row["program"] = pin(program.encode())
        need(subject_snapshot(subjects, manifest) == program_before, "Exact original programs unchanged")
    except BaseException as exc:
        if row is None:
            row = {"schema": "p196.test-discovery.phase.v1", "phase": phase["name"],
                   "returncode": None, "capture_passed": False}
        row["status"] = "failed"
        row["measurement_complete"] = False
        row["semantic_error"] = type(exc).__name__ + ": " + str(exc)[:240]
    row["source_before"] = pin(encoded(source_before)) if source_before is not None else None
    try:
        after = source_snapshot(checkout, selected)
        row["source_after"] = pin(encoded(after))
        need(source_before == after and interpreter_snapshot() == runtime,
             "Complete source and interpreter unchanged after child")
    except BaseException as exc:
        row["status"] = "failed"
        row["measurement_complete"] = False
        row["source_after_error"] = type(exc).__name__ + ": " + str(exc)[:240]
    for role in ("stdout", "stderr"):
        path = output / (phase["name"] + "." + role)
        if not path.exists() and not path.is_symlink():
            write_new(path, b"")
    write_new(output / (phase["name"] + ".receipt.json"), encoded(row))
    return row


def skipped(phase, root, reason):
    row = {"schema": "p196.test-discovery.phase.v1", "phase": phase["name"],
           "status": "skipped", "returncode": None, "capture_passed": False,
           "measurement_complete": False, "reason": reason}
    for role in ("stdout", "stderr"):
        write_new(root / "evidence" / (phase["name"] + "." + role), b"")
    write_new(root / "evidence" / (phase["name"] + ".receipt.json"), encoded(row))
    return row


def run_all(controller, checkout, root):
    output = root / "evidence"
    manifest = parsed(read_file(controller / "control/manifest.json", 131072))
    summary = {"schema": "p196.test-discovery.run-summary.v1", "status": "failed",
               "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1,
               "started_at": clock(), "phases": {}, "measurement_complete": False,
               "native_invocations": 0, "worker_invocations": 0, "map_edits": 0,
               "repository_ref_writes": 0, "test_runner_invocations": 0, "Final11_admission": False}
    preflight = {"schema": "p196.test-discovery.preflight.v1", "status": "failed", "git_commands": []}
    source_after = {"schema": "p196.test-discovery.source-after.v1", "status": "failed", "git_commands": []}
    admitted, selected, runtime = False, None, None
    try:
        auth = parsed(read_file(output / "authorization.json", MIB))
        need(auth["status"] == "passed" and auth["run_id"] == summary["run_id"] and
             auth["controller"]["commit"] == os.environ["GITHUB_SHA"], "Exact passed authorization")
        controls, pins, ownership = validate_controls(controller, manifest)
        need(pins == auth["controls"] and pin(encoded(manifest)) == auth["manifest"],
             "Unchanged exact controls and canonical manifest")
        need(controller_snapshot(controller, manifest["controller_files"]) == auth["controller_files"],
             "All controller files unchanged before children")
        selected = snapshot_spec(parsed(controls["INPUT"])["source_cut"])
        preflight["programs"] = subject_snapshot(root / "subjects", manifest)
        preflight["source"] = authenticate_snapshot(checkout, root, selected, preflight["git_commands"], "before")
        preflight["complete_files"] = source_snapshot(checkout, selected)
        runtime = interpreter_snapshot()
        preflight["interpreter"] = runtime
        preflight["input_source_cut"] = selected
        for row in selected["files"]:
            os.chmod(checkout / row["path"], 0o555 if row["mode"] == "100755" else 0o444)
        for here, dirs, files in os.walk(checkout / "tools", topdown=False):
            os.chmod(here, 0o555)
        need(source_snapshot(checkout, selected) == preflight["complete_files"], "Read-only source pins")
        preflight["status"] = "passed"
        admitted = True
    except BaseException as exc:
        preflight["error"] = type(exc).__name__ + ": " + str(exc)[:240]
    preflight["finished_at"] = clock()
    write_new(output / "preflight.json", encoded(preflight))
    for phase in manifest["phases"]:
        if not admitted:
            row = skipped(phase, root, "Current controls, immutable source or runtime were not admitted")
        elif INTERRUPTED is not None:
            row = skipped(phase, root, "Producer interrupted; no further child authorized")
        else:
            row = phase_run(phase, controller, checkout, root, manifest, selected, runtime)
        summary["phases"][phase["name"]] = row
    try:
        need(admitted, "No admitted source to close")
        source_after["programs"] = subject_snapshot(root / "subjects", manifest)
        source_after["controller"] = controller_snapshot(controller, manifest["controller_files"])
        source_after["complete_files"] = source_snapshot(checkout, selected)
        source_after["source"] = authenticate_snapshot(checkout, root, selected, source_after["git_commands"], "after")
        source_after["interpreter"] = interpreter_snapshot()
        need(source_after["programs"] == preflight["programs"] and
             source_after["controller"] == auth["controller_files"] and
             source_after["complete_files"] == preflight["complete_files"] and
             source_after["source"] == preflight["source"] and source_after["interpreter"] == runtime,
             "Complete current source, controller and interpreter unchanged")
        validate_controls(controller, manifest)
        need(INTERRUPTED is None, "Producer interrupted")
        source_after["status"] = "passed"
    except BaseException as exc:
        source_after["error"] = type(exc).__name__ + ": " + str(exc)[:240]
    source_after["finished_at"] = clock()
    write_new(output / "source-after.json", encoded(source_after))
    summary["preflight"] = file_pin(output / "preflight.json", MIB)
    summary["source_after"] = file_pin(output / "source-after.json", MIB)
    summary["interruption_signal"] = INTERRUPTED
    complete = (admitted and preflight["status"] == "passed" and source_after["status"] == "passed" and
                INTERRUPTED is None and set(summary["phases"]) == {"discovery", "interpreter"} and
                all(row["measurement_complete"] for row in summary["phases"].values()))
    summary["measurement_complete"] = complete
    summary["status"] = "passed" if complete and all(row["status"] == "passed"
        for row in summary["phases"].values()) else "failed"
    summary["finished_at"] = clock()
    summary["qualification"] = ("Discovery only. The original 968 mismatch retains exit1 and failed status; "
        "complete IDs may support a separately reviewed future count binding. No test execution or Final11 acceptance.")
    write_new(output / "run-summary.json", encoded(summary))
    print(json.dumps({"status": summary["status"], "measurement_complete": complete,
                      "receipt": file_pin(output / "run-summary.json", MIB),
                      "phases": {k: v["status"] for k, v in summary["phases"].items()}}, sort_keys=True))
    return 0 if summary["status"] == "passed" else 1

def main():
    sys.dont_write_bytecode = True
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("authorize", "execute"))
    cli.add_argument("--controller", required=True)
    cli.add_argument("--source-cut", required=True)
    cli.add_argument("--run-root", required=True)
    args = cli.parse_args()
    need(re.fullmatch("[1-9][0-9]{0,19}", os.environ.get("GITHUB_RUN_ID", "")) is not None and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "One exact workflow attempt")
    workspace = clean_path(os.environ["GITHUB_WORKSPACE"])
    temporary = clean_path(os.environ["RUNNER_TEMP"])
    controller, checkout, root = (clean_path(value) for value in (args.controller, args.source_cut, args.run_root))
    need(controller == workspace / "controller" and checkout == workspace / "source-cut" and
         root == temporary / ("p196-test-discovery-" + os.environ["GITHUB_RUN_ID"] + "-1"),
         "Exact isolated directories")
    for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
        signal.signal(signum, mark_interrupt)
    signal.setitimer(signal.ITIMER_REAL, 90 if args.action == "authorize" else 480)
    try:
        return authorize(controller, root) if args.action == "authorize" else run_all(controller, checkout, root)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        print(json.dumps({"status": "failed", "stage": "discovery-infrastructure",
                          "error_type": type(error).__name__}, sort_keys=True), file=sys.stderr)
        raise SystemExit(1)
