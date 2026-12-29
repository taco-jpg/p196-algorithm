#!/usr/bin/env python3
"""Fresh Root-authorized eleven-gate executor; no original acquisition or Lean run."""
from __future__ import annotations
import argparse
import contextlib
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time

PLAN_PIN = {"bytes":216585,"sha256":"da5fd1e7daab668a666fec1d574d4dd69c7734f52f773f0cee6dc4cabff34343","git_blob":"5ddc1eb2c6fdee433211346ddf267fc8be9deffe"}
NATIVE_EXTERNAL_ROLES = ["packaging_request","packaging_execution","packaging_original_inputs","packaging_outer_original","packaging_phase_original","packaging_phase_log","packaging_process_custody","baseline_projection_result","input_review"]
OWNER = FENCE = None
SEED_AUTHORIZATION_SHA256 = None
MAX_JSON = 128 * 1024 * 1024
MAX_LOG = 64 * 1024 * 1024
MAX_PATHS = 60000
ACTIVE = None
ACTIVE_ORIGIN = None
OBSERVED_CHILDREN = {}
ROOT = OUT = None
ENV = None

def need(value, message):
    if not value:
        raise RuntimeError(message)

def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def stamp(value):
    result = dt.datetime.fromisoformat(value.replace("Z", "+00:00"))
    need(result.tzinfo is not None, "Timezone-qualified timestamp required")
    return result

def pin_bytes(raw):
    digest = hashlib.sha1()
    digest.update(b"blob " + str(len(raw)).encode("ascii") + b"\0")
    digest.update(raw)
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": digest.hexdigest()}

def equal_pin(left, right):
    return all(left.get(k) == right.get(k) for k in ("bytes", "sha256", "git_blob"))

def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON field")
        result[key] = value
    return result

def decode(raw):
    def invalid(_value):
        raise ValueError("Non-finite JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates,
                      parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()

def no_nulls(value, label="request"):
    if isinstance(value, dict):
        for key, child in value.items():
            no_nulls(child, label + "." + key)
    elif isinstance(value, list):
        for index, child in enumerate(value):
            no_nulls(child, label + "." + str(index))
    else:
        need(value is not None and value != "", "Unbound selector: " + label)
        if isinstance(value, str):
            need(("$" + "{") not in value and "__ACTUAL" not in value, "Unbound placeholder")

def absolute(path, directory=False):
    path = Path(path)
    need(path.is_absolute() and path.resolve(strict=True) == path,
         "Existing unredirected absolute path required")
    current = Path(path.anchor)
    for part in path.parts[1:]:
        current /= part
        need(not stat.S_ISLNK(current.lstat().st_mode), "Symlink path rejected")
    mode = path.lstat().st_mode
    need(stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode), "Wrong path type")
    return path

def outside(path):
    need(ROOT is not None and path != ROOT and ROOT not in path.parents,
         "Controls and evidence must be outside checkout")

def relative(name):
    need(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
         "Unsafe repository path")
    path = Path(name)
    need(not path.is_absolute() and path.as_posix() == name
         and all(x not in ("", ".", "..", ".git") for x in path.parts),
         "Unsafe repository path")
    return name

def file_pin(path, limit=None):
    path = absolute(path)
    first = path.lstat()
    need(limit is None or first.st_size <= limit, "Read size bound exceeded")
    sha, git = hashlib.sha256(), hashlib.sha1()
    git.update(b"blob " + str(first.st_size).encode("ascii") + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        opened = os.fstat(fd)
        need((opened.st_dev, opened.st_ino) == (first.st_dev, first.st_ino),
             "Opened file identity changed")
        while True:
            chunk = os.read(fd, 1024 * 1024)
            if not chunk:
                break
            count += len(chunk)
            sha.update(chunk)
            git.update(chunk)
        last_fd = os.fstat(fd)
    finally:
        os.close(fd)
    last = path.lstat()
    fields = ("st_dev", "st_ino", "st_size", "st_mode", "st_mtime_ns", "st_ctime_ns")
    signature = lambda st: tuple(getattr(st, key) for key in fields)
    need(signature(first) == signature(opened) == signature(last_fd) == signature(last)
         and count == first.st_size, "File changed during complete read")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest(),
            "mode": "100755" if first.st_mode & stat.S_IXUSR else "100644",
            "filesystem_mode": stat.S_IMODE(first.st_mode)}

def pinned(path, expected, limit=None):
    actual = file_pin(path, limit)
    need(equal_pin(actual, expected), "Pinned complete identity differs")
    if "mode" in expected:
        need(actual["mode"] == expected["mode"], "Pinned mode differs")
    return actual

def read_file(path, expected=None, limit=MAX_JSON):
    path = absolute(path)
    before = pinned(path, expected, limit) if expected else file_pin(path, limit)
    chunks, count = [], 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        while True:
            chunk = os.read(fd, 1024 * 1024)
            if not chunk:
                break
            count += len(chunk)
            need(count <= limit, "Read size bound exceeded")
            chunks.append(chunk)
    finally:
        os.close(fd)
    raw = b"".join(chunks)
    need(equal_pin(pin_bytes(raw), before) and file_pin(path, limit) == before,
         "Input changed between complete reads")
    return raw

def descriptor(value, external=True):
    need(isinstance(value, dict) and set(value) == {"path", "bytes", "sha256", "git_blob"},
         "Exact file descriptor required")
    path = absolute(value["path"])
    if external:
        outside(path)
    pinned(path, value)
    return path

def write_new(path, raw):
    need(OUT is not None and OUT in path.parents
         and path.parent.resolve(strict=True) == path.parent,
         "Evidence write outside owned output")
    with path.open("xb") as stream:
        os.chmod(path, 0o600)
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(equal_pin(file_pin(path), pin_bytes(raw)), "Evidence readback mismatch")

def write_json(path, value, initial=False):
    raw = encoded(value)
    if initial:
        write_new(path, raw)
        return
    need(path.is_file() and not path.is_symlink(), "Only own receipt may be updated")
    temporary = path.with_name(path.name + ".temporary")
    write_new(temporary, raw)
    os.replace(temporary, path)

@contextlib.contextmanager
def bounded(seconds, label):
    def expired(_signal, _frame):
        raise TimeoutError(label)
    prior = signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, prior)

def interrupted(number, _frame):
    raise InterruptedError("Controller signal " + str(number))

def proc_state(pid):
    try:
        fields = (Path("/proc") / str(pid) / "stat").read_text().rsplit(") ", 1)[1].split()
        return {"pid": pid, "state": fields[0], "ppid": int(fields[1]),
                "session": int(fields[3]), "start_ticks": int(fields[19])}
    except (OSError, ValueError, IndexError):
        return None

def observe_descendants():
    if ACTIVE is None:
        return
    entries = []
    with os.scandir("/proc") as iterator:
        for entry in iterator:
            if entry.name.isdigit():
                need(len(entries) < 32768, "Process observation bound exceeded")
                row = proc_state(int(entry.name))
                if row:
                    entries.append(row)
    current_root = proc_state(ACTIVE.pid)
    known = set()
    if ACTIVE_ORIGIN and current_root and current_root["start_ticks"] == ACTIVE_ORIGIN["start_ticks"]:
        known.add(ACTIVE.pid)
    for pid, row in OBSERVED_CHILDREN.items():
        current = proc_state(pid)
        if current and current["start_ticks"] == row["start_ticks"]:
            known.add(pid)
    changed = True
    while changed:
        changed = False
        for row in entries:
            if row["ppid"] in known and row["pid"] not in known:
                need(len(known) < 1024, "Owned descendant bound exceeded")
                known.add(row["pid"])
                OBSERVED_CHILDREN[row["pid"]] = row
                changed = True

def living_owned():
    result = []
    for pid, row in OBSERVED_CHILDREN.items():
        current = proc_state(pid)
        if current and current["start_ticks"] == row["start_ticks"] and current["state"] != "Z":
            result.append(pid)
    return result

def terminate_owned():
    actions = []
    for signum in (signal.SIGTERM, signal.SIGKILL):
        try:
            observe_descendants()
        except Exception as error:
            actions.append({"observation_error": type(error).__name__})
        for pid in living_owned():
            row = OBSERVED_CHILDREN[pid]
            current = proc_state(pid)
            if current and current["start_ticks"] == row["start_ticks"]:
                try:
                    os.kill(pid, signum)
                    actions.append({"pid": pid, "start_ticks": row["start_ticks"],
                                    "signal": int(signum)})
                except ProcessLookupError:
                    pass
        if ACTIVE is not None and ACTIVE.poll() is None:
            try:
                os.killpg(ACTIVE.pid, signum)
            except ProcessLookupError:
                pass
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if (ACTIVE is None or ACTIVE.poll() is not None) and not living_owned():
                break
            time.sleep(0.05)
    need((ACTIVE is None or ACTIVE.poll() is not None) and not living_owned(),
         "Owned process remains after bounded TERM/KILL cleanup")
    return actions

def run_process(argv, label, timeout):
    global ACTIVE, ACTIVE_ORIGIN, OBSERVED_CHILDREN
    need(ACTIVE is None, "Concurrent target invocation rejected")
    OBSERVED_CHILDREN = {}
    ACTIVE_ORIGIN = None
    paths = {name: OUT / "outer" / (label + "." + name)
             for name in ("stdout", "stderr", "outcome.json")}
    result = {"status": "started", "argv": argv, "cwd": str(ROOT), "started_at": now(),
              "exit_code": None, "stdout": str(paths["stdout"]), "stderr": str(paths["stderr"]),
              "timeout_seconds": timeout, "cleanup": [], "child_started": False}
    write_json(paths["outcome.json"], result, initial=True)
    started, caught = time.monotonic(), None
    try:
        with paths["stdout"].open("xb") as out, paths["stderr"].open("xb") as err:
            os.chmod(paths["stdout"], 0o600)
            os.chmod(paths["stderr"], 0o600)
            ACTIVE = subprocess.Popen(argv, cwd=ROOT, env=ENV, stdout=out, stderr=err,
                                      start_new_session=True)
            ACTIVE_ORIGIN = proc_state(ACTIVE.pid)
            result.update(child_started=True, pid=ACTIVE.pid, process_start=ACTIVE_ORIGIN)
            write_json(paths["outcome.json"], result)
            while ACTIVE.poll() is None:
                observe_descendants()
                need(time.monotonic() - started <= timeout, "Outer process time bound exceeded")
                need(paths["stdout"].stat().st_size <= MAX_LOG
                     and paths["stderr"].stat().st_size <= MAX_LOG, "Outer stream bound exceeded")
                if label.startswith("gate-"):
                    phase = label[len("gate-"):]
                    log = OUT / "phases" / (phase + ".log")
                    if log.exists():
                        need(not log.is_symlink() and log.stat().st_size <= MAX_LOG,
                             "Phase raw-log bound exceeded")
                time.sleep(0.1)
            result["exit_code"] = ACTIVE.wait()
            result["status"] = "finished"
            out.flush()
            err.flush()
            os.fsync(out.fileno())
            os.fsync(err.fileno())
    except BaseException as error:
        caught = error
        result.update(status="failed-or-interrupted",
                      error={"type": type(error).__name__, "message": str(error)})
    finally:
        if ACTIVE is not None:
            try:
                observe_descendants()
                alive = living_owned()
                if ACTIVE.poll() is None or alive:
                    result["remaining_descendants_before_cleanup"] = alive
                    result["cleanup"] = terminate_owned()
                    if caught is None:
                        caught = RuntimeError("Owned descendant remained after outer exit")
                        result["status"] = "failed-incomplete-descendants"
                result["exit_code"] = ACTIVE.poll()
            except BaseException as cleanup_error:
                result["cleanup_failure"] = type(cleanup_error).__name__
                caught = cleanup_error
        ACTIVE = None
        ACTIVE_ORIGIN = None
        result.update(finished_at=now(), elapsed_seconds=time.monotonic() - started)
        for name in ("stdout", "stderr"):
            if paths[name].is_file():
                result[name + "_identity"] = file_pin(paths[name])
        write_json(paths["outcome.json"], result)
    if caught is not None:
        raise caught
    return result

def git_read(args, label, destination, executable):
    stdout = destination / (label + ".bin")
    stderr = destination / (label + ".stderr")
    argv = [str(executable), "-C", str(ROOT), *args]
    evidence = {"argv": argv, "cwd": str(ROOT), "started_at": now(),
                "exit_code": None, "child_started": False, "timeout_seconds": 60}
    child, caught, code = None, None, None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            os.chmod(stdout, 0o600)
            os.chmod(stderr, 0o600)
            child = subprocess.Popen(argv, env=ENV, stdout=out, stderr=err, start_new_session=True)
            evidence.update(child_started=True, pid=child.pid)
            try:
                code = child.wait(timeout=60)
            finally:
                if child.poll() is None:
                    os.killpg(child.pid, signal.SIGKILL)
                    child.wait(timeout=10)
                evidence["exit_code"] = child.returncode
                out.flush()
                err.flush()
                os.fsync(out.fileno())
                os.fsync(err.fileno())
    except BaseException as error:
        caught = error
        evidence["error"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        evidence["finished_at"] = now()
        for key, path in (("stdout", stdout), ("stderr", stderr)):
            if path.is_file():
                evidence[key] = {"path": str(path), **file_pin(path)}
        write_json(destination / (label + ".command.json"), evidence, initial=True)
    if caught is not None:
        raise caught
    need(code == 0, "Read-only Git command failed: " + label)
    return read_file(stdout, limit=MAX_JSON)

def optional_file(path):
    if not path.exists() and not path.is_symlink():
        return {"present": False}
    return {"present": True, "identity": file_pin(path)}

def control_files(bindings):
    result = {}
    for label, item in sorted(bindings.items()):
        path, expected = item
        result[label] = {"path": str(path), "identity": pinned(path, expected)}
    return result

def parse_tree(raw):
    result = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, path = record.split(b"\t", 1)
        mode, kind, oid = header.decode("ascii").split()
        name = relative(path.decode("utf-8"))
        need(kind == "blob" and mode in ("100644", "100755")
             and re.fullmatch(r"[0-9a-f]{40}", oid), "Unsupported tracked leaf")
        need(name not in result, "Duplicate tree path")
        result[name] = (mode, oid)
    need(0 < len(result) <= MAX_PATHS, "Tracked path count bound")
    return result

def parse_index(raw):
    result = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, path = record.split(b"\t", 1)
        mode, oid, stage = header.decode("ascii").split()
        name = relative(path.decode("utf-8"))
        need(stage == "0" and mode in ("100644", "100755")
             and re.fullmatch(r"[0-9a-f]{40}", oid), "Unresolved index entry")
        need(name not in result, "Duplicate index path")
        result[name] = (mode, oid)
    return result

def typed_walk(directory, suffix):
    result = set()
    for folder, dirs, names in os.walk(directory, followlinks=False):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for name in dirs:
            need(not (Path(folder) / name).is_symlink(), "Source directory symlink")
        for name in names:
            path = Path(folder) / name
            if suffix(path):
                absolute(path)
                result.add(path.relative_to(ROOT).as_posix())
                need(len(result) <= MAX_PATHS, "Source path enumeration bound")
    return result

def git_controls():
    gitdir = absolute(ROOT / ".git", directory=True)
    result = {}
    for name in ("HEAD", "index", "packed-refs", "shallow", "config", "info/grafts",
                 "objects/info/alternates", "objects/info/http-alternates"):
        result[name] = optional_file(gitdir / name)
    for name in ("index.lock", "HEAD.lock", "packed-refs.lock", "config.lock",
                 "shallow.lock"):
        path = gitdir / name
        need(not path.exists() and not path.is_symlink(), "Existing Git lock")
        result[name] = {"present": False}
    for name in ("refs", "logs"):
        base = gitdir / name
        if not base.exists():
            result[name + "/"] = {"present": False}
            continue
        absolute(base, directory=True)
        count = 0
        for folder, dirs, names in os.walk(base, followlinks=False):
            for item in dirs:
                absolute(Path(folder) / item, directory=True)
            for item in names:
                count += 1
                need(count <= 16384, "Git metadata inventory bound")
                path = Path(folder) / item
                result[path.relative_to(gitdir).as_posix()] = optional_file(path)
    return result

def guard(label, request, plan, controls):
    directory = OUT / "guards" / label
    directory.mkdir(mode=0o700)
    result = {"status": "started", "started_at": now()}
    write_json(directory / "outcome.json", result, initial=True)
    try:
        with bounded(plan["budgets"]["guard_seconds_each"], label + " guard"):
            initial_metadata = git_controls()
            need(initial_metadata["index"]["present"]
                 and equal_pin(initial_metadata["index"]["identity"], request["expected_git_index"]),
                 "Bound raw Git index differs")
            commands = [
                ("head", ["rev-parse", "--verify", "HEAD^{commit}"]),
                ("head-tree", ["rev-parse", "--verify", "HEAD^{tree}"]),
                ("candidate-tree", ["rev-parse", "--verify", request["candidate"]["commit"] + "^{tree}"]),
                ("tree", ["ls-tree", "-r", "--full-tree", "-z", request["candidate"]["tree"]]),
                ("index", ["ls-files", "--stage", "-z"]),
                ("logical-refs", ["for-each-ref", "--format=%(refname)%00%(objectname)%00%(symref)"]),
                ("worktree-diff", ["diff", "--raw", "--no-abbrev", "--no-ext-diff", "-z"]),
                ("untracked", ["ls-files", "--others", "--exclude-standard", "-z"]),
            ]
            raw = {name: git_read(args, name, directory, request["git"]["path"])
                   for name, args in commands}
            need(equal_pin(pin_bytes(raw["logical-refs"]), request["expected_logical_refs"]),
                 "Bound complete logical ref stream differs")
            need(raw["head"].decode().strip() == request["candidate"]["commit"],
                 "Actual HEAD differs from bound candidate")
            need(raw["head-tree"].decode().strip() == request["candidate"]["tree"]
                 == raw["candidate-tree"].decode().strip(), "Candidate tree differs")
            tree, index = parse_tree(raw["tree"]), parse_index(raw["index"])
            need(tree == index and len(tree) == request["candidate"]["tracked_count"],
                 "Complete index differs from immutable candidate tree")
            need(raw["worktree-diff"] == b"", "Unstaged worktree differences")
            need(raw["untracked"] == b"", "Untracked checkout files are not admitted")
            census = {}
            for name, (mode, oid) in sorted(tree.items()):
                actual = file_pin(ROOT / name)
                need(actual["git_blob"] == oid and actual["mode"] == mode,
                     "Tracked bytes or mode differ: " + name)
                census[name] = actual
            tools = {row["path"]: row for row in plan["python_tool_universe"]["files"]}
            found_tools = typed_walk(ROOT / "tools", lambda p: p.suffix == ".py")
            need(len(tools) == len(found_tools) == 103 and found_tools == set(tools),
                 "Complete103 Python tool universe differs")
            for name, expected in tools.items():
                actual = census[name]
                need(actual["git_blob"] == expected["git_blob"]
                     and actual["bytes"] == expected["bytes"] and actual["mode"] == expected["mode"],
                     "Reviewed Python tool differs: " + name)
            for name, expected in plan["canonical_gate_sources"].items():
                need(equal_pin(census[name], expected), "Canonical gate source differs: " + name)
            mathematical = typed_walk(ROOT / "lean", lambda p:
                p.suffix in (".lean", ".json", ".toml") or p.name == "lean-toolchain")
            need(mathematical <= set(census), "Untracked mathematical input")
            mathmap = {name: census[name]["git_blob"] for name in sorted(mathematical)}
            modules = {name[len("lean/"):-5].replace("/", "."): census[name]["sha256"]
                       for name in sorted(mathematical)
                       if name.startswith("lean/P196/") and name.endswith(".lean")}
            measured = require_fresh_native_scope(plan["native_evidence"])
            need(len(mathmap) == measured["mathematical_inputs"]
                 and len(modules) == measured["active_modules"],
                 "Exact current fresh FULL source census differs")
            canonical = request["canonical_records"]
            need(set(canonical) == {"lean_ci_verification.json", "lean_input_manifest.json",
                                    "current_composition_validation.json"},
                 "Exact current FULL canonical3 required")
            for name, expected in canonical.items():
                path = "docs/audit/" + name
                need(equal_pin(census[path], expected), "Canonical evidence file differs")
            manifest = decode(read_file(ROOT / "docs/audit/lean_input_manifest.json"))
            need(manifest["schema"] == 4 and manifest["verification_mode"] == "full-evidence"
                 and manifest["input_count"] == measured["mathematical_inputs"]
                 and manifest["input_git_blob_sha1"] == mathmap
                 and manifest["single_full_ci_run_claimed"] is True
                 and manifest["single_verified_checkout_matches_all_current_inputs"] is True
                 and manifest["later_extensions_required_for_extra_inputs"] is False,
                 "Canonical input manifest is not the complete exact current FULL map")
            need([str(x) for x in manifest["verified_ci_runs"]]
                 == [str(request["native"]["full"]["run_id"])]
                 and manifest["verified_source_commits"] == [
                     plan["native_evidence"]["baseline_commit"]],
                 "Canonical manifest original current FULL scope differs")
            reproduction = plan["maintenance"]["reproduction"]
            need(equal_pin(census[reproduction["wrapper"]["path"]], reproduction["wrapper"])
                 and census[reproduction["target"]["path"]]["git_blob"] == reproduction["target"]["git_blob"],
                 "Exact adopted R30 wrapper and unchanged target required")
            final_metadata = git_controls()
            need(initial_metadata == final_metadata, "Git control changed during guard")
            observed_controls = control_files(controls)
            state = {"candidate": request["candidate"], "tracked": census,
                     "python_tools": {name: census[name] for name in sorted(tools)},
                     "mathematical_input_git_blob_sha1": mathmap,
                     "source_modules_sha256": modules,
                     "git_files": final_metadata,
                     "git_commands": {name: pin_bytes(value) for name, value in raw.items()},
                     "controls": observed_controls,
                     "native_execution_performed": False}
            write_json(directory / "state.json", state, initial=True)
            result.update(status="passed", finished_at=now(),
                          state_identity=file_pin(directory / "state.json"))
            write_json(directory / "outcome.json", result)
            return state
    except BaseException as error:
        result.update(status="failed", finished_at=now(),
                      error={"type": type(error).__name__, "message": str(error)})
        write_json(directory / "outcome.json", result)
        raise

def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

def triple(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}

def read_descriptor(value, external=True, limit=MAX_JSON):
    return read_file(descriptor(value, external), value, limit)

def validate_json_pin(value):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
         and type(value["bytes"]) is int and value["bytes"] >= 0
         and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
         and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]), "Invalid identity triple")

def require_fresh_native_scope(expected):
    need(isinstance(expected, dict)
         and expected.get("route") == "FRESH_CURRENT_CANONICAL_FULL_WITH_RETAINED_R3_LITERAL_AUDITS"
         and expected.get("required_mode") == "full-evidence",
         "Exact current fresh FULL admission route required")
    for key in ("baseline_commit", "baseline_tree"):
        need(isinstance(expected.get(key), str)
             and re.fullmatch(r"[0-9a-f]{40}", expected[key]),
             "Final FULL source remains unbound: " + key)
    limits = {"tracked_files": 65536, "native_inputs": 16384,
              "mathematical_inputs": 16384, "registry_fragments": 2048,
              "active_modules": 8192, "registered_projects": 2048,
              "registered_endpoints": 65536}
    counts = expected.get("source_counts")
    need(isinstance(counts, dict) and set(counts) == set(limits)
         and all(type(counts[key]) is int and 0 < counts[key] <= limit
                 for key, limit in limits.items()),
         "Seven exact final census counts remain unbound or exceed the reviewed FULL limits")
    for key in ("source_binding", "full_producer_manifest", "full_producer_contract",
                "packager_source_reference", "packager_source_manifest_reference",
                "packager_runtime_contract"):
        item = expected.get(key)
        need(isinstance(item, dict) and set(item) == {"bytes", "sha256", "git_blob"}
             and type(item.get("bytes")) is int and item["bytes"] > 0
             and isinstance(item.get("sha256"), str)
             and re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
             and isinstance(item.get("git_blob"), str)
             and re.fullmatch(r"[0-9a-f]{40}", item["git_blob"]),
             "Exact reviewed final source identity remains unbound: " + key)
    need(expected.get("baseline_path") == "docs/audit/history/full_current_canonical.tar"
         and expected.get("full_optional_original_roles") == ["progress-restored-kernel-replay-ok.json"]
         and len(expected["full_original_roles"]) == len(set(expected["full_original_roles"])) == 68
         and expected.get("original_copy_alias_count") == 95
         and expected.get("original_copy_alias_maximum") == 96
         and expected.get("full_execution_mode") == "same-policy-build-progress"
         and expected.get("inherited_replay_credit") == 0
         and expected.get("historical_0103_or_delta_acceptance_transferred") is False,
         "Fresh FULL role, cache-credit or historical-acceptance boundary differs")
    retained = expected["retained_literal_audits"]
    need(retained.get("mode") == "RETAINED_EXACT_R3_LITERAL_AUDITS_WITH_ZERO_NEW_REPLAY_CREDIT"
         and len(retained["records"]) == 17 and len(retained["files"]) == 14
         and len(retained["dependency_imports"]) == 5
         and retained["argument_counts"] == [60, 74, 79]
         and retained["new_native_executions"] == retained["inherited_replay_credit"] == 0,
         "Separate exact retained R3 literal scope differs")
    need(expected["fresh_literal_phases"] == [
         "fresh-incoming-full-type-audit", "fresh-twelve-full-type-audit",
         "fresh-fourteen-full-type-audit", "one-low-full-type-audit",
         "full22-full-type-audit"], "All five current fresh literal audits are mandatory")
    return counts

def native_role_bindings(packaging_request, expected):
    require_fresh_native_scope(expected)
    need(packaging_request.get("schema") == "p196.native-evidence-packaging.request.v1"
         and set(packaging_request) == {"schema", "binding", "source_review", "input_review"},
         "Complete reviewed packaging request required")
    b = packaging_request["binding"]
    need(b.get("action") == "PACKAGE_ADMITTED_FRESH_CANONICAL_FULL"
         and b.get("scope") == "FRESH_ISOLATED_CANDIDATE_ONLY"
         and triple(b["helper_source"]) == expected["packager_source_reference"]
         and b.get("extension") is None
         and b.get("candidate_commit") == expected["baseline_commit"]
         and b.get("candidate_tree") == expected["baseline_tree"],
         "Exact current all-module packager source/candidate differs")
    full = b["full"]
    need(full["source_commit"] == expected["baseline_commit"]
         and full["source_tree"] == expected["baseline_tree"]
         and full["producer_manifest"] == expected["full_producer_manifest"]
         and full["producer_contract"] == expected["full_producer_contract"]
         and triple(full["source_binding"]) == expected["source_binding"],
         "Final fresh FULL source/control/census selectors differ")
    ci = full["ci"]
    need(type(full["run_id"]) is int and full["run_id"] > 0
         and type(full["attempt"]) is int and full["attempt"] == ci["attempt"] == 1
         and ci["run_id"] == full["run_id"] and ci["mode"] == "full"
         and ci["conclusion"] == ci["job_conclusion"] == "success",
         "Genuine successful first-attempt FULL provider selectors required")
    optional_role = expected["full_optional_original_roles"][0]
    has_optional = optional_role in full["original_evidence"]
    need(set(full["original_evidence"]) == set(expected["full_original_roles"]) |
         ({optional_role} if has_optional else set()),
         "All 68 required originals and only the census-conditioned ledger role are allowed")
    retained = b.get("retained_literal_audits")
    selected = expected["retained_literal_audits"]
    need(isinstance(retained, dict) and set(retained) == {"mode", "records"}
         and retained["mode"] == selected["mode"]
         and set(retained["records"]) == set(selected["records"])
         and all(triple(retained["records"][name]) == pin
                 for name, pin in selected["records"].items()),
         "Exact seventeen retained literal-audit original identities required")
    need(b["consumers"] == expected["consumers"],
         "Exact canonical packaging consumer identities required")
    result = {
        "source-review.json": triple(packaging_request["source_review"]),
        "input-review.json": triple(packaging_request["input_review"]),
        "authority.json": triple(b["authority"]["evidence"]),
        "helper.py": triple(b["helper_source"]),
        "full-original-report.json": triple(full["report"]),
        "full-original-source-binding.json": triple(full["source_binding"]),
        "full-independent-acceptance.json": triple(full["independent_acceptance"]),
    }
    for path, desc in b["consumers"].items():
        name = path.rsplit("/", 1)[-1]
        need(name not in result, "Duplicate original consumer role")
        result[name] = triple(desc)
    for index, role in enumerate(sorted(full["original_evidence"])):
        result["full-original-" + str(index).zfill(2) + ".bin"] = triple(full["original_evidence"][role])
    for name, pin in selected["records"].items():
        result["retained-r3-" + name] = pin
    need(len(result) == expected["original_copy_alias_count"] + int(has_optional)
         and len(result) <= expected["original_copy_alias_maximum"],
         "Complete current original-copy alias census differs")
    return result

datetime = dt
identity = pin_bytes
parse = decode

BASE_COMMIT = "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"
BASE_TREE = "cf93856c95ce7cdbc468fee77003b0610adbdadd"
FULL_MODULES = 7492
FULL_OPTIONAL_ORIGINAL_ROLE = "progress-restored-kernel-replay-ok.json"
FULL_PROGRESS_DONOR = {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb-52441574576-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "bae9e5842ea58076f1ebaaca102e8846daa67429", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "8e407dd2ce4514fe9df0475b37e1bccf9754dba3", "sha256": "c3adbb07bb6d0c43aebdd096753535b8c7618d7804933d7dc458674141d1bbab"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "f40fb712dee3ff8b85e350759257b7eb03cdff24", "sha256": "f6e9c852bd886a7e5a369346da962e2cc872d7dbe00c69dc4c2d5cc1f9174af3"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 12475, "git_blob": "69786d83986633044608948446825597988804b1", "sha256": "ace52551ebfab20b48d58641ec4f52b511e4b33e72bd888038178e693f4ebba5"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1890, "git_blob": "260552e388f2aa9b15d252b9ab7fa0c8465b68a5", "sha256": "cbc1adaf9870e820e2bcca19bbdab4970b73e27398debe6299bf7bd86599d12a"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13501130, "git_blob": "741fefc214d940e85ecf3bd9eea53390009b47c9", "sha256": "5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "6d08ca673c7c26e1820f9def638bcd099b9fbf8d", "sha256": "14c7851a6e7eeaeea4dcafb481e4bd98e27caf696555d1d186716c4231aca41a"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2636, "git_blob": "dd20cdefdb5af345adfd996a1bdd71ebd405f25a", "sha256": "3786bb65034ba48383e3f7fcfccce270784336257fa36887a1626da2a8fdae01"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 61896, "git_blob": "bd0602925dc33a2e3d0b3a486ae897f050c7bfb4", "sha256": "7ac1fd39805b59f9737ad09a5a7dcf07d4979d312aca707af1527a712e7b58d4"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 15573, "git_blob": "27176980b51c4d9e375fb1953fe2222608ace849", "sha256": "60873423b942eaa81d61ccdb732259a3cdc7c60533b92022ded29a7a6deaa99e"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "a6a4140c841c28509adc009ae8102fb934228d8f", "sha256": "ff2de66b710703f6bcb1c11e4b1c8600ed29f89e8d73a4f256c45a69f77565f7"}, "original_member": "source-before.json"}}, "job_id": "162225651832", "marker": {"bytes": 8014721, "sha256": "a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"}, "native_acceptance": False, "original_data_commit": "c25609d39aa4bbeb5cdfdb26e99921c751760eb0", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52441574576", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}
FULL_PROGRESS_PRIOR_EXECUTION = {"accepted_unchanged_count_required": 0, "cache_fallback_allowed": False, "cache_restore_allowed": True, "compilation_progress_only": True, "donor": {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-0717c72b7776a8141402c7f8aa617769134398568bb7168d0a3d9a9870e65a92-52378968694-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "ebdd86588eabbf104fcd10306562d1d2b7cc68ab", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "48aa3bee18e0f57bb4150753a83da6b2d319721f", "sha256": "38a34d45305cb9ed7b616b95b269da8e718238e3afb40f7b2ea66ee276027c5d"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "052d5dcf13ea1290de95bbd8f8a3b967101a0c47", "sha256": "09281ec6237a6e409ccee4e723cd6e390d88e2d24a81fa6542b26da62a163e06"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 2392, "git_blob": "34798d9dd749d265d6be1aa44f99e6915f08f789", "sha256": "4aa65282e5572f2e697d459a87fe7bff077658b9c2ab71d0e9b01b827f9b7693"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1889, "git_blob": "e2cf7e8da35289beff43552116e96bbf1f1e9eb1", "sha256": "f5215c155d50cede06d18e698f89dd396beef1d4f50efd299ff8536967085c59"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13497228, "git_blob": "d38e0a56d01fd92a1f72f654eff9c2daf2361bcd", "sha256": "0717c72b7776a8141402c7f8aa617769134398568bb7168d0a3d9a9870e65a92"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "8fdefe0e7e7a796762cc5f7b268cdd7366ec577c", "sha256": "11b1857978ea91ad181e11b45aa084e926eca68dc150104504789a70d94036ae"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2224, "git_blob": "a115b1a4184aeeb273701a41dd6907ea131d0aa9", "sha256": "8a7f8deda833d88d6ba1761b934824ead0ac893d2d2dfa310732732455e52df9"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 53446, "git_blob": "b0ceae8628142998ddb3beb6a953cfb0041bfca7", "sha256": "5d5bb64e0295282ba7240bd552b3760253670bc5e66bbd739dc92f678bb69bb7"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 14987, "git_blob": "178c4fb803f674626434292e6692e8d68e76cb93", "sha256": "4708af661822ffeea2347a3ba09f0dd4b7d7d6056d646ef37f2cb4c115877a5b"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "f163cc3cd7128882fa67c9cd804048fd4b075c81", "sha256": "783317d0f72c9ea2b4b9e7ebe99525f189ad146043b0998973ad5cdd8f77562a"}, "original_member": "source-before.json"}}, "job_id": "162014234564", "marker": {"bytes": 4014086, "sha256": "709d1a2f68cf3e52e72be86638d3a2250727f140c49ee880df931b2a12f068bc"}, "native_acceptance": False, "original_data_commit": "133a57c1bb1466f95dc61274253054d689a2a635", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52378968694", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}, "fresh_official_replays_required": 7492, "inherited_replay_acceptance": False, "mode": "same-policy-build-progress", "native_acceptance": False, "prior_probe_success_required": False, "schema": "p196.compiler-policy.same-policy-full-continuation.v1", "source_state_sha256": "983a344ed5845fc124c3cc2eba2bcc4fd8733035f8519b75b2cce7562646bbb0"}
FULL_PROGRESS_DONOR_MEMBER_COUNT = 58

TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
COMPILER_POLICY = {
    "schema_version": 1,
    "policy_id": "lean419-compiler-explicit-j1-v1",
    "compiler_argv_prefix": ["-j1"],
    "checker_argv_prefix": [],
    "competing_thread_options": "rejected-before-native",
    "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087",
    "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"
}
FULL_IDENTITY_SUPPORT = {
    "tools/verify.py": "c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "tools/registry_fragments.py": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"
}
FULL_LITERAL_ORIGINALS = {
    "literal-audit-originals/prior-source-after.json": {
        "bytes": 4334612,
        "sha256": "097c57ea0ce00b782475ff83814ab48bbc0b9fafc231cef45bae1e47b440fc89",
        "git_blob": "c5223184a63432e0b0bafdf7665f66cfc30e6ea6"
    },
    "literal-audit-originals/one-low-contract.json": {
        "bytes": 13265,
        "sha256": "07357985050b688475fca2815fdc469ac28bc3ddceb0d986c6674d161a863088",
        "git_blob": "531d4d6b207e2fe1d1e22c5e230eda876cf42249"
    },
    "literal-audit-originals/incoming-phase.json": {
        "bytes": 1942,
        "sha256": "62a541d1ee523e31f93ba0f8cf6e209809bc40eda3b987a8041baea255b73598",
        "git_blob": "ae97c09702378fc4a680e35050c418ae1485f145"
    },
    "literal-audit-originals/incoming.log": {
        "bytes": 173,
        "sha256": "3ddcc44f7e8751777d7d8a08950264333d60dc6d37e01e28cf77412ae9b3a212",
        "git_blob": "0eff03ce94a0ec5a0fa39af3292def78bdab9486"
    },
    "literal-audit-originals/twelve-phase.json": {
        "bytes": 2064,
        "sha256": "a72e0badd0e5988fd8b2a670f4ee58d67bf3d77bbdbf9da2522b490f6460394c",
        "git_blob": "7d8f17a96c44fa31cec3637105896d95441b7b2c"
    },
    "literal-audit-originals/twelve.log": {
        "bytes": 191,
        "sha256": "ca1ae86e6691cf12b716ee3917bcddb343f36862b886f29dd0a0f2e758c3a836",
        "git_blob": "0efae78fd6285ebc016016b6df2b708504c52c44"
    },
    "literal-audit-originals/fourteen-phase.json": {
        "bytes": 2069,
        "sha256": "7f93bb35e603c9f8e2545570523dda312a2a5619d8f1768341062897cb7344af",
        "git_blob": "eea2f5adbf6b943c45f591b21db6930beeba33dd"
    },
    "literal-audit-originals/fourteen.log": {
        "bytes": 202,
        "sha256": "2dceb1dea881d447e8c7a3cf23ec60e429d7c025e2bdeac8a83e1ad847b0264c",
        "git_blob": "d5bff2eb729188acd5092f83b2250a958c04927f"
    },
    "literal-audit-originals/independent-acceptance.json": {
        "bytes": 24951,
        "sha256": "7d62e0d8fd6e4a9f30127e2a6112e4ad9586da0ef469789405e9635dd7189d37",
        "git_blob": "2ff70e2c42c8af9c2120aaa532deb612b229850c"
    },
    "literal-audit-originals/root-acceptance.json": {
        "bytes": 66748,
        "sha256": "027c8ab4bc78f02bb47883880ca680e1c0f6e9af4d7d5945d719cd5ff7634527",
        "git_blob": "35e24bf63e5fbe05dd99a0378cf8b0fe44757d10"
    }
}
FULL22_AUDIT = json.loads(r'''{"phase":"full22-full-type-audit","path":"reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean","mode":"100644","identity":{"bytes":2160,"git_blob":"c126d9bf80fb9d2a39ebe2ae3f42a9369eb77237","sha256":"0e98743d506727bd78e94d2ab759f9d6b5baa082e99d80f07e2e0ea08b9fdb82"},"source":{"path":"lean/P196/Orbit196/NongrowthWindows/OlderHigh/FourNongrowingNineTenElevenProfiles.lean","mode":"100644","identity":{"bytes":11297,"git_blob":"0193a4080195e35acd738fcdb4402197b0ed3db1","sha256":"286d2256444b670aed598be805b7a0f66465b892babb6ea9059d6a487514116f"}},"registry":{"path":"lean/registry.d/orbit196/nongrowth-windows/older-high/Orbit196NongrowthWindowsOlderHighFourNongrowingNineTenElevenProfiles.json","mode":"100644","identity":{"bytes":4279,"git_blob":"26dcb7b73365a41b0279c2d7b9135bc9e9db406a","sha256":"2255560a8078f76cd9ee04db9a69c3399fb592d37132f087b76a297b18647cc9"}},"dependencies":[{"path":"lean/P196/Foundations/LychrelDigitSums.lean","mode":"100644","identity":{"bytes":218869,"git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53","sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889"}}],"module":"P196.Orbit196.NongrowthWindows.OlderHigh.FourNongrowingNineTenElevenProfiles","endpoints":["P196.Direct196Nongrowth.SevenFourNextOlderProfiles.four_nongrowing_nine_ten_eleven_profiles"],"argument_counts":[22],"full_endpoint_count":1,"anonymous_examples_required":1,"axiom_queries_required":1,"allowed_axioms":["propext","Classical.choice","Quot.sound"],"warning_or_error_acceptance":false,"command":["lake","env","lean","-DwarningAsError=true","-DElab.async=false","$ROOT/reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean"],"cwd":"$ROOT/lean","timeout_seconds":270,"shared_step_minutes":5,"conditional_scope":"The eleven implication retains its outgoing K-reflected-zero condition. No actual196 realization, global closure or inherited native/replay credit."}''')
THREE_MODULES = json.loads(r'''["P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture"]''')
THREE_FULL_TYPE_AUDITS = json.loads(r'''[{"path":"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean","mode":"100644","identity":{"bytes":6621,"sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f","git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6"},"module":"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","project":"OneLowTwoBackNineCorridor","endpoints":["P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.nine_step","P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.two_nine_return","P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.first_non_nine_same_selected"],"argument_counts":[{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.nine_step","arguments":20},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.two_nine_return","arguments":20},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.first_non_nine_same_selected","arguments":20}],"full_argument_count":60,"literal_examples":3,"command":["lake","env","lean","$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"nine-corridor-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_queries_preserved":true},{"path":"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean","mode":"100644","identity":{"bytes":9715,"sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188","git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2"},"module":"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","project":"OneLowTwoBackEightDeparture","endpoints":["P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.actual_low_zero_one_one_back_zero_zero_one","P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.physical_eight_departure","P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.selected_eight_departure"],"argument_counts":[{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.actual_low_zero_one_one_back_zero_zero_one","arguments":15},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.physical_eight_departure","arguments":27},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.selected_eight_departure","arguments":32}],"full_argument_count":74,"literal_examples":3,"command":["lake","env","lean","$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"eight-departure-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_queries_preserved":true},{"path":"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean","mode":"100644","identity":{"bytes":7250,"sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f","git_blob":"a402986da61df46b060c02594c57b13cfcaf803f"},"module":"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture","project":"OneLowTwoBackOddDeparture","endpoints":["P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_no_six","P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_four_following","P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.selected_matched_one_four_following"],"argument_counts":[{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_no_six","arguments":24},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_four_following","arguments":26},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.selected_matched_one_four_following","arguments":29}],"full_argument_count":79,"literal_examples":3,"command":["lake","env","lean","$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"odd-departure-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_queries_preserved":true}]''')
RETAINED_R3 = json.loads(r'''{"mode":"RETAINED_EXACT_R3_LITERAL_AUDITS_WITH_ZERO_NEW_REPLAY_CREDIT","historical":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"source_commit":"8df2161cb63749e8891d6b88507b427410fda83d","source_tree":"e36401a77da24d1c9c29af4f13d60964a42970d7","ci":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"mode":"changed","conclusion":"success","job_conclusion":"success","controller_commit":"0a877361138184acb2a49a4f3993708765e411e8","controller_tree":"e6c9b409cdd4f37d7583459d56657ac32d33585a"}},"files":{"lean/P196/Foundations/LychrelDigitSums.lean":{"mode":"100644","bytes":218869,"sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889","git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackBoundary.lean":{"mode":"100644","bytes":11946,"sha256":"296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb","git_blob":"139d6701dc53c4101444fd641a96917c2d38aa4b"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean":{"mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean":{"mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean":{"mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json":{"mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json":{"mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json":{"mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"},"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean":{"mode":"100644","bytes":6621,"sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f","git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6"},"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean":{"mode":"100644","bytes":9715,"sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188","git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2"},"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean":{"mode":"100644","bytes":7250,"sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f","git_blob":"a402986da61df46b060c02594c57b13cfcaf803f"},"lean/lake-manifest.json":{"mode":"100644","bytes":110,"sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331","git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e"},"lean/lakefile.toml":{"mode":"100644","bytes":105,"sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647","git_blob":"c042d94099d3a864983ba27e588b25363f244414"},"lean/lean-toolchain":{"mode":"100644","bytes":25,"sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea","git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74"}},"dependency_imports":{"P196.Foundations.LychrelDigitSums":["Std"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary":["P196.Foundations.LychrelDigitSums"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"]},"records":{"root-acceptance.json":{"bytes":13006,"sha256":"8355efa2917fd395f1a1062cf8ef1cef0881e9bd3eb5a4e096cda517e44fca49","git_blob":"45631ca295a4ba3a6d74aad1bac34c1267989eea"},"admitted.json":{"bytes":14849,"sha256":"645e20184e0fb72019ccd4abef4f35c4ef60aa5773bcb37325fbe0d3da64d9fa","git_blob":"6f79b9611e05768ea8125eb0d9661d7465c68039"},"independent-acceptance.json":{"bytes":24126,"sha256":"042ed55bcd139836ed513f2c3fe17c2a403feef85d032bee04f87f008412f89e","git_blob":"aa5b0ed3ee0091f2952d7a0af4adc53292ca1536"},"source-binding.json":{"bytes":6156,"sha256":"e711640b72843ab3d3fa26425a05598012b509ceb4d9440b329cddc6bd673d2d","git_blob":"611c4d93b47ebdad9399c6dfa8d33cb4f17e50cb"},"selection.json":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"plan.json":{"bytes":23712,"sha256":"235427f9238c687b987644b7b8000f2e2b6b3b7346ff4746a9e5c0b64d27cba9","git_blob":"cf795bb84e0fbf795db3007ca9349be57836ac19"},"output-contract.json":{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"},"target-manifest.json":{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"},"source-equivalence-review.json":{"bytes":10845,"sha256":"82f069d0ae0d79e2446732f241aba5e0eb8a0439bbb115cef8fd3fa11ec13d98","git_blob":"3d8308a432ff5ee83c570236eaaa79d0fe8cd773"},"source-equivalence-evidence.json":{"bytes":715431,"sha256":"08f5df8dc5133d461f171a350390b6c3c53068bcc25aa8b613a52a4c0628965a","git_blob":"9a08d3a48a2bcb70dcb4ae92056fecf92da72e4a"},"runtime.json":{"bytes":15103,"sha256":"e970265c11cd3304b5131705129aa6f14d30104b00e1508a2c94ab737e9464c2","git_blob":"b9b570ecdc52c488b64d1c6b80c6c41f55bd1305"},"nine-corridor-full-type-audit.json":{"bytes":1958,"sha256":"84ca12869da1b28c7d9082cf01ed9a85c9ec0982befe56bc01982611641a35a1","git_blob":"74156369e6b1025a1400247f287bdc48ade36337"},"nine-corridor-full-type-audit.log":{"bytes":392,"sha256":"e6661a3a63cf9efb17c6167af50bb26c85d9f1af4c9be209d6c68cb8f5fc7856","git_blob":"f5b520e899aa458405274c444b08c68893c15536"},"eight-departure-full-type-audit.json":{"bytes":1964,"sha256":"b484e116d0324febc6e4976b25105233ad08fd974fac5ed787b6e651b41e4225","git_blob":"3657346f2937483d9046c14fd99fefded8fcf19c"},"eight-departure-full-type-audit.log":{"bytes":438,"sha256":"2895ae23de278e7d04489ef113635515cca79aa0b2ef8e83844da12ff558d709","git_blob":"32efb9697090fa1a4574b7ea49cd513067ae55af"},"odd-departure-full-type-audit.json":{"bytes":1955,"sha256":"b8f021d9f41b1ba8a3a49f59847d10b13d4687866079d749df8a6ab04dd9e041","git_blob":"9fefd28d573b446b7656e25346109e52f26c7af2"},"odd-departure-full-type-audit.log":{"bytes":439,"sha256":"6d53b1c049489c592da1bb3d417daffb2c196932a0b5db7c37e0db769de44284","git_blob":"625f887fa6e53a3d986a9081547c15eb9c61c1d5"}},"context":{"GITHUB_EVENT_NAME":"push","GITHUB_JOB":"native_delta","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"52027032630","GITHUB_SHA":"0a877361138184acb2a49a4f3993708765e411e8","GITHUB_WORKFLOW":"Verify three exact OneLow additions with the fixed j1 policy","P196_CANDIDATE_COMMIT":"8df2161cb63749e8891d6b88507b427410fda83d","P196_CANDIDATE_TREE":"e36401a77da24d1c9c29af4f13d60964a42970d7"},"source_root":"/home/runner/work/p196-algorithm/p196-algorithm/repository","argument_counts":[60,74,79],"new_native_executions":0,"inherited_replay_credit":0}''')

def bound(value, limit):
    return read_descriptor(value, limit=limit)

def validate_original_input_map(value, expected_count):
    need(isinstance(value, dict) and len(value) == expected_count, "Exact original mathematical input map required")
    for path, oid in value.items():
        relative(path)
        need(path.startswith("lean/") and ".lake" not in Path(path).parts
             and (path.endswith((".lean", ".json", ".toml"))
                  or Path(path).name == "lean-toolchain"), "Unexpected original input path")
        need(isinstance(oid, str) and re.fullmatch(r"[0-9a-f]{40}", oid),
             "Original mathematical input Git identity required")
    return dict(sorted(value.items()))

def pair(value):
    need(isinstance(value, dict), "Byte/SHA identity object required")
    result = {key: value[key] for key in ("bytes", "sha256")}
    need(type(result["bytes"]) is int and result["bytes"] >= 0
         and isinstance(result["sha256"], str)
         and re.fullmatch(r"[0-9a-f]{64}", result["sha256"]),
         "Complete byte/SHA identity required")
    return result

def original_phase(value, log_raw, name, budget, context, candidate,
                   expected_argv=None, expected_cwd=None):
    need(isinstance(value, dict) and value.get("schema_version") == 1
         and value.get("phase") == name and value.get("status") == "passed"
         and value.get("argv_exact") is True
         and type(value.get("returncode")) is int and value["returncode"] == 0
         and type(value.get("runner_exit_code")) is int and value["runner_exit_code"] == 0
         and value.get("timeout_seconds") == budget
         and value.get("interruption_signal") is None
         and not value.get("evidence_finalization_errors")
         and not value.get("terminated_remaining_descendants")
         and value.get("native_acceptance") == "not-assessed",
         "Original completed phase differs: " + name)
    need(value.get("run") == context
         and value.get("source", {}).get("status") == "git-head-identity"
         and value["source"].get("commit") == candidate["commit"]
         and value["source"].get("tree") == candidate["tree"],
         "Original phase source/provider context differs: " + name)
    if expected_argv is not None:
        need(value.get("argv") == expected_argv, "Original phase argv differs: " + name)
    if expected_cwd is not None:
        need(value.get("cwd") == expected_cwd, "Original phase cwd differs: " + name)
    log = value["log"]
    actual = identity(log_raw)
    need(log.get("path") == name + ".log" and log.get("finalization") == "completed"
         and log.get("file_fsync_succeeded") is True
         and log.get("bytes") == log.get("stream_bytes") == actual["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == actual["sha256"],
         "Original full phase/log correspondence differs: " + name)
    started = datetime.datetime.fromisoformat(value["started_at"])
    finished = datetime.datetime.fromisoformat(value["finished_at"])
    need(started.tzinfo is not None and finished.tzinfo is not None
         and started <= finished and 0 <= value["elapsed_seconds"] <= budget + 75,
         "Original phase timing is incomplete: " + name)
    return value

def original_provider(originals, ci, source_commit, source_tree):
    run = parse(originals["provider-run"])
    job = parse(originals["provider-job"])
    need(type(ci.get("run_id")) is int and ci["run_id"] > 0
         and type(ci.get("attempt")) is int and ci["attempt"] > 0
         and type(ci.get("job_id")) is int and ci["job_id"] > 0
         and ci.get("mode") in ("full", "changed")
         and ci.get("conclusion") == ci.get("job_conclusion") == "success",
         "Successful original provider identities remain unbound")
    for key in ("controller_commit", "controller_tree"):
        need(isinstance(ci.get(key), str) and re.fullmatch(r"[0-9a-f]{40}", ci[key]),
             "Actual controller identity remains unbound")
    need(run.get("id") == ci["run_id"] and run.get("run_attempt") == ci["attempt"]
         and run.get("head_sha") == ci["controller_commit"]
         and run.get("status") == "completed" and run.get("conclusion") == "success"
         and job.get("id") == ci["job_id"] and job.get("run_id") == ci["run_id"]
         and job.get("run_attempt") == ci["attempt"]
         and job.get("head_sha") == ci["controller_commit"]
         and job.get("status") == "completed" and job.get("conclusion") == "success",
         "Actual original provider run/job did not pass exactly")
    return {"run": run, "job": job, "candidate": {
        "commit": source_commit, "tree": source_tree}}

def original_runtime(runtime, policy):
    need(runtime.get("schema_version") == 1 and runtime.get("status") == "tools-prepared"
         and runtime.get("toolchain") == TOOLCHAIN
         and runtime.get("lean_commit") == LEAN_COMMIT
         and runtime.get("checker_commit") == CHECKER_COMMIT
         and runtime.get("native_verification") == "not-run"
         and runtime.get("main_updated") is False
         and runtime.get("compiler_policy") == policy,
         "Actual official runtime/compiler policy differs")
    lean = runtime["lean"]
    need(lean.get("githash") == LEAN_COMMIT and "version 4.19.0," in lean["version"]
         and lean.get("compiler_policy") == policy
         and runtime["checker_source"].get("commit") == CHECKER_COMMIT
         and runtime["checker_source"].get("clean_before_and_after_build") is True,
         "Actual compiler/checker identity differs")
    for name, item in (("lean-native", lean["native"]),
                       ("lean-wrapper", lean["wrapper"]),
                       ("checker-native", runtime["checker_native"]),
                       ("checker-wrapper", runtime["checker_wrapper"])):
        pair(item)
        need(isinstance(item.get("path"), str) and Path(item["path"]).is_absolute()
             and item.get("mode") in ("0o755", "0o700"),
             "Original executable observation is incomplete: " + name)
    for key, expected in {"wall_seconds": 1200, "cpu_seconds": 1200,
                          "virtual_memory_kib": 8388608, "stack_kib": 65536}.items():
        need(runtime.get(key) == expected and lean.get(key) == expected,
             "Original runtime limit differs: " + key)
    need(runtime.get("exports") == {
        "LEAN4CHECKER": runtime["checker_wrapper"]["path"], "LEAN_NUM_THREADS": "1",
        "ELAN_TOOLCHAIN": TOOLCHAIN, "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"},
        "Actual runtime exports differ")
    return {"toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT,
            "checker_commit": CHECKER_COMMIT, "lean_version": lean["version"],
            "lean_native": pair(lean["native"]),
            "checker_native": pair(runtime["checker_native"]),
            "compiler_policy": policy}

def literal_axioms(raw, endpoints):
    text = raw.decode("utf-8", errors="strict")
    need(not re.search(r"\b(?:warning|error):", text, re.I),
         "Literal audit emitted a warning or error")
    rows = list(re.finditer(
        r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        text, re.M))
    need(len(rows) == len(endpoints)
         and {row.group(1) for row in rows} == set(endpoints),
         "Literal audit omitted, duplicated or added an endpoint")
    result = {}
    for row in rows:
        axioms = [value.strip() for value in (row.group(2) or "").split(",") if value.strip()]
        need(set(axioms) <= STANDARD_AXIOMS, "Literal audit used a nonstandard axiom")
        result[row.group(1)] = axioms
    return result

def validate_full_literal_evidence(originals, before, after, state, context,
                                   candidate, source_root, canonical_phase):
    prefix = "literal-audit-originals/"
    prior = parse(originals[prefix + "prior-source-after.json"])
    independent = parse(originals[prefix + "independent-acceptance.json"])
    accepted = parse(originals[prefix + "root-acceptance.json"])
    contract = parse(originals[prefix + "one-low-contract.json"])
    prior_candidate = {"commit": "badc7a32f1e20860b3ca2c35be668d8f91749ce8",
                       "tree": "351689419f45d064a5f1949cdfd8d71e0a2d10e4"}
    need(prior.get("status") == "changed-native-passed" and prior.get("action") == "after"
         and prior.get("candidate") == prior_candidate
         and prior.get("run", {}).get("GITHUB_RUN_ID") == "52004372980"
         and prior["run"].get("GITHUB_RUN_ATTEMPT") == "1"
         and prior.get("full_union_acceptance") is False,
         "Historical literal source-after differs")
    need(independent.get("schema") == "p196.independent-native46.actual-acceptance.v1"
         and independent.get("status") == "PASS_EXACT_NEW_NATIVE_DELTA_ORIGINAL_EVIDENCE"
         and independent.get("source_commit") == prior_candidate["commit"]
         and independent.get("source_tree") == prior_candidate["tree"]
         and accepted.get("schema") == "p196.root-fresh46-original-acceptance.v1"
         and accepted.get("status") == "ACCEPTED_EXACT_FRESH46_DELTA_ONLY",
         "Historical literal-audit acceptances differ")
    prior_native = prior["source"]["native_files"]
    need(all(name in state["native_inputs"] for name in prior_native),
         "A historical literal source path is absent from the final source")
    prior_native_changes = []
    for name, value in sorted(prior_native.items()):
        original = {"mode": value["mode"], "blob": value["git_blob"],
                    "bytes": value["bytes"], "sha256": value["sha256"]}
        if state["native_inputs"][name] != original:
            prior_native_changes.append({"path": name, "before": original,
                                         "after": state["native_inputs"][name]})
    audits = [prior["full_type_audit"], *prior["additional_full_type_audits"]]
    need(len(audits) == 3, "Exactly three original literal audits required")
    rows = []
    for label, audit in zip(("incoming", "twelve", "fourteen"), audits):
        spec = audit["source"]
        need(state["tracked_inventory"].get(spec["path"]) == {
            "mode": spec["mode"], "blob": spec["identity"]["git_blob"],
            "bytes": spec["identity"]["bytes"], "sha256": spec["identity"]["sha256"]},
            "Historical literal audit body differs")
        phase_raw = originals[prefix + label + "-phase.json"]
        log_raw = originals[prefix + label + ".log"]
        need(identity(phase_raw) == triple(audit["phase"]["receipt"])
             and identity(log_raw) == triple(audit["phase"]["log"]),
             "Historical literal original identity differs")
        phase = parse(phase_raw)
        need(phase == audit["phase"]["original"]
             and phase["run"].get("GITHUB_RUN_ID") == "52004372980"
             and phase["run"].get("GITHUB_RUN_ATTEMPT") == "1"
             and phase["run"].get("GITHUB_SHA") == prior["run"]["GITHUB_SHA"],
             "Historical literal phase/provider correspondence differs")
        original_phase(phase, log_raw, spec["phase"], 270, phase["run"],
                       prior_candidate, phase["argv"], phase["cwd"])
        axioms = literal_axioms(log_raw, [spec["endpoint"]])
        need(set(axioms[spec["endpoint"]]) == set(audit["observed_axioms"]),
             "Historical literal axiom observation differs")
        rows.append({"source": spec, "phase": audit["phase"]["receipt"],
                     "log": audit["phase"]["log"], "observed_axioms": axioms,
                     "reuse_scope": "Historical complete type and dependency evidence only; fresh current execution is mandatory",
                     "new_compiler_policy_replay_credit": 0})
    need(contract.get("schema") ==
         "p196.one-low-two-back-boundary.verification-contract.v1",
         "OneLow complete literal contract differs")
    spec = contract["literal_full_type_audit"]
    for expected in [contract["source"], contract["registry"], *contract["dependencies"], spec]:
        need(state["tracked_inventory"].get(expected["path"]) == {
            "mode": expected["mode"], "blob": expected["identity"]["git_blob"],
            "bytes": expected["identity"]["bytes"], "sha256": expected["identity"]["sha256"]},
            "OneLow source/dependency/registry/audit tuple differs")
    need(spec["command"] == ["lake", "env", "lean", "$ROOT/" + spec["path"]]
         and spec["cwd"] == "$ROOT/lean" and spec["full_endpoint_count"] == 6
         and spec["argument_counts"] == [17, 10, 9, 15, 12, 23]
         and sum(spec["argument_counts"]) == 86
         and len(spec["complete_original_types"]) == 6
         and spec["anonymous_examples_required"] == spec["axiom_queries_required"] == 6
         and len(spec["endpoints"]) == len(set(spec["endpoints"])) == 6
         and set(spec["allowed_axioms"]) == STANDARD_AXIOMS
         and spec["warning_or_error_acceptance"] is False,
         "Six complete OneLow type/argument obligations differ")
    full22_spec = FULL22_AUDIT
    for expected in [full22_spec["source"], full22_spec["registry"],
                     *full22_spec["dependencies"], full22_spec]:
        need(state["tracked_inventory"].get(expected["path"]) == {
            "mode": expected["mode"], "blob": expected["identity"]["git_blob"],
            "bytes": expected["identity"]["bytes"], "sha256": expected["identity"]["sha256"]},
            "Full22 source/dependency/registry/complete audit tuple differs")
    preserved = {key[len(prefix):]: value for key, value in FULL_LITERAL_ORIGINALS.items()}
    literal_before_raw = originals["literal-audits-before.json"]
    expected_before = {
        "schema": "p196.compiler-policy.literal-audits.before.v1",
        "status": "EXACT_HISTORICAL_LITERALS_AND_FIVE_FRESH_AUDIT_SOURCES_BOUND",
        "candidate": candidate,
        "prior_source_after": preserved["prior-source-after.json"],
        "root_acceptance": preserved["root-acceptance.json"],
        "independent_acceptance": preserved["independent-acceptance.json"],
        "prior_native_tuples_unchanged": len(prior_native) - len(prior_native_changes),
        "prior_native_changes": prior_native_changes,
        "prior_native_source": {"historical_source_after": preserved["prior-source-after.json"],
                                "current_binding_source_sha256": hashlib.sha256(
                                    json.dumps(state, sort_keys=True, separators=(",", ":")).encode()).hexdigest()},
        "prior_literal_audits": rows, "preserved_originals": preserved,
        "new_literal_contract": preserved["one-low-contract.json"],
        "new_literal_audit": spec, "new_literal_phase": "one-low-full-type-audit",
        "full22_literal_audit": full22_spec,
        "new_literal_timeout_seconds": 270, "current_native_acceptance": False,
        "new_compiler_policy_replay_credit": 0}
    need(parse(literal_before_raw) == expected_before
         and before.get("literal_audit_inputs") == pair(identity(literal_before_raw)),
         "Original literal source preflight differs")
    phase_raw = originals["one-low-full-type-audit.json"]
    log_raw = originals["one-low-full-type-audit.log"]
    phase = parse(phase_raw)
    original_phase(phase, log_raw, "one-low-full-type-audit", 270, context, candidate,
                   ["lake", "env", "lean", str(Path(source_root) / spec["path"])],
                   str(Path(source_root) / "lean"))
    need(datetime.datetime.fromisoformat(phase["started_at"]) >=
         datetime.datetime.fromisoformat(canonical_phase["finished_at"]),
         "New full-type audit did not follow complete canonical verification")
    final_phase = parse(originals["final-report-binding.json"])
    need(datetime.datetime.fromisoformat(final_phase["started_at"]) >=
         datetime.datetime.fromisoformat(phase["finished_at"]),
         "Completed after-binding phase predates the new literal audit")
    fresh_prior = []
    previous_finished = datetime.datetime.fromisoformat(canonical_phase["finished_at"])
    literal_limit = datetime.datetime.fromisoformat(phase["started_at"])
    for label, old_audit in zip(("incoming", "twelve", "fourteen"), rows):
        historical_spec = old_audit["source"]
        phase_name = "fresh-" + label + "-full-type-audit"
        fresh_phase_raw, fresh_log_raw = originals[phase_name + ".json"], originals[phase_name + ".log"]
        fresh_phase = parse(fresh_phase_raw)
        fresh_argv = [token.replace("$ROOT/", str(source_root) + "/")
                      for token in historical_spec["command"] if token != "-j1"]
        original_phase(fresh_phase, fresh_log_raw, phase_name, 270, context, candidate,
                       fresh_argv, str(Path(source_root) / "lean"))
        fresh_started = datetime.datetime.fromisoformat(fresh_phase["started_at"])
        fresh_finished = datetime.datetime.fromisoformat(fresh_phase["finished_at"])
        need(previous_finished <= fresh_started <= fresh_finished <= literal_limit,
             "Current three literal audits are missing or outside their exact fresh phase order")
        previous_finished = fresh_finished
        fresh_prior.append({"source": historical_spec,
                            "phase": identity(fresh_phase_raw), "log": identity(fresh_log_raw),
                            "observed_axioms": literal_axioms(fresh_log_raw, [historical_spec["endpoint"]]),
                            "argv": fresh_argv,
                            "compiler_thread_option": "sole wrapper -j1; duplicate historical -j1 removed",
                            "source_commit": candidate["commit"], "source_tree": candidate["tree"],
                            "fresh_execution": True, "new_compiler_policy_replay_credit": 0})
    full22_phase_raw = originals["full22-full-type-audit.json"]
    full22_log_raw = originals["full22-full-type-audit.log"]
    full22_phase = parse(full22_phase_raw)
    full22_argv = [token.replace("$ROOT/", str(source_root) + "/")
                  for token in full22_spec["command"]]
    original_phase(full22_phase, full22_log_raw, "full22-full-type-audit", 270,
                   context, candidate, full22_argv, str(Path(source_root) / "lean"))
    shared_started = datetime.datetime.fromisoformat(
        parse(originals["fresh-incoming-full-type-audit.json"])["started_at"])
    one_low_finished = datetime.datetime.fromisoformat(phase["finished_at"])
    full22_started = datetime.datetime.fromisoformat(full22_phase["started_at"])
    full22_finished = datetime.datetime.fromisoformat(full22_phase["finished_at"])
    need(shared_started <= one_low_finished <= full22_started <= full22_finished
         and (full22_finished - shared_started).total_seconds() <= 300,
         "Full22 must follow OneLow within the unchanged shared five-minute audit step")
    need(datetime.datetime.fromisoformat(final_phase["started_at"]) >= full22_finished,
         "Completed after-binding phase predates the fifth Full22 literal audit")
    full22 = {"source": full22_spec, "phase": identity(full22_phase_raw),
              "log": identity(full22_log_raw),
              "observed_axioms": literal_axioms(full22_log_raw, full22_spec["endpoints"]),
              "argv": full22_argv, "source_commit": candidate["commit"],
              "source_tree": candidate["tree"], "fresh_execution": True,
              "full_type_argument_count": 22, "new_compiler_policy_replay_credit": 0}
    expected_after = {
        "schema": "p196.compiler-policy.literal-audits.after.v1",
        "status": "FIVE_FRESH_LITERAL_AUDITS_PASSED_WITH_EXACT_HISTORICAL_ORIGINALS",
        "source_before": identity(literal_before_raw), "prior_literal_audits": rows,
        "fresh_prior_literal_audits": fresh_prior,
        "fresh_full22_literal_audit": full22,
        "prior_native_changes": prior_native_changes,
        "preserved_originals": preserved,
        "new_literal_contract": preserved["one-low-contract.json"],
        "new_literal_audit": spec, "actual_new_phase": identity(phase_raw),
        "actual_new_log": identity(log_raw),
        "observed_axioms": literal_axioms(log_raw, spec["endpoints"]),
        "complete_type_argument_count": 86, "new_compiler_policy_replay_credit": 0,
        "scope": "Literal statement obligations only; full-current build/replay/axioms remain separate"}
    need(after.get("literal_type_audits") == expected_after,
         "Original complete five-audit statement correspondence differs")
    return expected_after

def validate_full_progress_metadata(actual, before, source_root):
    """Check the original pre-checkout metadata phase without inventing a Git HEAD."""
    names = ("cache-metadata-preflight.json", "cache-metadata-request.json",
             "cache-metadata-response.body", "cache-metadata-phase.json",
             "cache-metadata-phase.log")
    need(all(len(actual[name]) <= 1024 * 1024 for name in names),
         "Original metadata records exceed their unchanged producer bound")
    value, request = parse(actual[names[0]]), parse(actual[names[1]])
    response, phase = parse(actual[names[2]]), parse(actual[names[3]])
    response_pin = identity(actual[names[2]])
    endpoint = ("https://api.github.com/repos/taco-jpg/p196-algorithm/actions/caches?key="
                + FULL_PROGRESS_DONOR["cache_key"] + "&ref="
                + FULL_PROGRESS_DONOR["ref"].replace("/", "%2F")
                + "&per_page=100&page=1")
    need(value.get("schema") == "p196.same-policy-full-progress.cache-metadata-preflight.v1"
         and value.get("status") == "EXACT_KEY_REF_PRESENT_METADATA_ONLY"
         and value.get("repository") == "taco-jpg/p196-algorithm"
         and value.get("ref") == FULL_PROGRESS_DONOR["ref"]
         and value.get("key") == FULL_PROGRESS_DONOR["cache_key"]
         and value.get("endpoint") == request.get("endpoint") == endpoint
         and value.get("request_initiations") == 1
         and value.get("response_complete") is True
         and value.get("response_retained") is True and value.get("http_status") == 200
         and value.get("native_acceptance") is False
         and value.get("cache_restore_performed") is False and value.get("error") is None,
         "Original exact-key/ref metadata preflight did not pass")
    need(value.get("response", {}).get("path") == names[2]
         and triple(value["response"]) == response_pin
         and value.get("response_observed_identity") == response_pin
         and request.get("schema") == "p196.same-policy-full-progress.cache-metadata-request.v1"
         and request.get("method") == "GET"
         and request.get("redirects_allowed") is False
         and request.get("automatic_retry") is False
         and request.get("token_retained") is False,
         "Complete original metadata request/response differs")
    entries = response.get("actions_caches")
    need(type(response.get("total_count")) is int and type(entries) is list
         and 0 <= response["total_count"] <= 100
         and len(entries) == response["total_count"]
         and value.get("total_count") == response["total_count"],
         "Original metadata page is not complete and bounded")
    matches = [item for item in entries if type(item) is dict
               and item.get("key") == FULL_PROGRESS_DONOR["cache_key"]
               and item.get("ref") == FULL_PROGRESS_DONOR["ref"]]
    need(matches and value.get("matching_caches") == matches,
         "The original metadata response lacks the exact donor key/ref")
    source_path = Path(source_root)
    need(source_path.is_absolute() and source_path.name == "repository",
         "Continuation candidate root differs from the exact workflow")
    workspace = source_path.parent
    control = workspace / ".migration-control/docs/audit/migrations/final-full-gate"
    context = before["provider_context"]
    need(phase.get("schema_version") == 1
         and phase.get("phase") == "cache-metadata-phase" and phase.get("status") == "passed"
         and phase.get("argv_exact") is True
         and type(phase.get("returncode")) is int and phase["returncode"] == 0
         and type(phase.get("runner_exit_code")) is int and phase["runner_exit_code"] == 0
         and phase.get("timeout_seconds") == 45 and phase.get("interruption_signal") is None
         and not phase.get("evidence_finalization_errors")
         and not phase.get("terminated_remaining_descendants")
         and phase.get("native_acceptance") == "not-assessed"
         and phase.get("run") == context
         and phase.get("argv") == [before["python_executable"], "-I", "-B",
                                   str(control / "cache_metadata_preflight.py")]
         and phase.get("cwd") == str(workspace),
         "Original pre-checkout metadata command/provider context differs")
    # This phase precedes the candidate checkout. The producer does not require a
    # candidate Git HEAD here; all later native phases retain original_phase().
    log, log_pin = phase["log"], identity(actual[names[4]])
    need(log.get("path") == names[4] and log.get("finalization") == "completed"
         and log.get("file_fsync_succeeded") is True
         and log.get("stdout_forwarded_completely") is True
         and log.get("bytes") == log.get("stream_bytes") == log_pin["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == log_pin["sha256"],
         "Original complete metadata phase/log correspondence differs")
    started = datetime.datetime.fromisoformat(phase["started_at"])
    finished = datetime.datetime.fromisoformat(phase["finished_at"])
    need(started.tzinfo is not None and finished.tzinfo is not None
         and started <= finished and 0 <= phase["elapsed_seconds"] <= 120,
         "Original metadata phase timing is incomplete")
    return {key: identity(actual[name]) for key, name in zip(
        ("preflight", "request", "response", "phase", "log"), names)}


def validate_full_progress(actual, binding, binding_raw, cache, runtime, before, source_root):
    """Admit only the pinned failed donor's build bytes; never its replay acceptance."""
    donor = {}
    pins = {}
    for name, item in FULL_PROGRESS_DONOR["files"].items():
        raw = actual["donor/" + name]
        need(identity(raw) == item["identity"], "Original donor record differs: " + name)
        donor[name], pins[name] = parse(raw), identity(raw)
    old = donor["final-binding.json"]
    need(binding["candidate_commit"] == old["candidate_commit"] == BASE_COMMIT
         and binding["candidate_tree"] == old["candidate_tree"] == BASE_TREE
         and binding["source"] == old["source"]
         and binding["source"]["counts"] == FULL_PROGRESS_DONOR["source_counts"]
         and binding["runtime_contract"] == old["runtime_contract"]
         and binding["native_command"] == old["native_command"]
         and binding["cache_epoch"] == old["cache_epoch"],
         "Continuation changed the exact donor source/runtime/native-command domain")
    changed = {"compilation_progress.py", "cache_metadata_preflight.py",
               "test_compiler_policy_transition.py", "workflow.yml.in"}
    policy_name = "compiler_policy_transition.py"
    gate_name = "final_full_gate.py"
    need(old["control_files"].get(policy_name) == {"bytes": 22363, "sha256": "ae6c7974da1e6b933aeebf97fccc18667ba027cd8d1ba3ba108284fb6d87e505"}
         and binding["control_files"].get(policy_name) == {"bytes": 22363, "sha256": "846ba695e62bc19cce9df618ab0904158baab8f4a589cbd62aac59b0767f9a08"},
         "Only the exact donor26/28 to current29/31 policy transition is admitted")
    need(old["control_files"].get(gate_name) == {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"}
         and binding["control_files"].get(gate_name) == {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"},
         "The reviewed complete-contract gate is literal on both sides")
    need(len(binding["control_files"]) == len(old["control_files"]) == 12
         and set(binding["control_files"]) == set(old["control_files"])
         and all(binding["control_files"][name] == value
                 for name, value in old["control_files"].items()
                 if name not in changed and name not in (policy_name, gate_name)),
         "An unchanged donor runtime/phase/report/literal control differs")
    prior_execution = old["compiler_policy_execution"]
    need(prior_execution == FULL_PROGRESS_PRIOR_EXECUTION
         and prior_execution.get("schema") == "p196.compiler-policy.same-policy-full-continuation.v1"
         and prior_execution.get("mode") == "same-policy-build-progress"
         and prior_execution.get("source_state_sha256") == fingerprint(old["source"])
         and prior_execution.get("fresh_official_replays_required") == FULL_MODULES
         and prior_execution.get("accepted_unchanged_count_required") == 0
         and prior_execution.get("inherited_replay_acceptance") is False
         and prior_execution.get("native_acceptance") is False,
         "The exact complete prior same-source progress execution differs")
    members = donor["member-inventory.json"].get("members")
    need(type(members) is list and len(members) == FULL_PROGRESS_DONOR_MEMBER_COUNT
         and donor["member-inventory.json"].get("regular_members") == FULL_PROGRESS_DONOR_MEMBER_COUNT
         and donor["member-inventory.json"].get("status") ==
             "COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY",
         "Original complete donor custody differs")
    by_path = {}
    for member in members:
        need(type(member) is dict and type(member.get("path")) is str
             and member["path"] not in by_path, "Duplicate original donor member")
        by_path[member["path"]] = member
    for name, item in FULL_PROGRESS_DONOR["files"].items():
        if item["original_member"] is not None:
            member = by_path.get(item["original_member"], {})
            need(triple(member.get("complete_body", {})) == pins[name]
                 and member.get("member_read_status") == "COMPLETE_SIZE_CRC_HASH_READBACK",
                 "Donor record is not the exact retained member: " + name)
    donor_before, donor_runtime = donor["source-before.json"], donor["runtime-preparation.json"]
    summary = {key: value for key, value in old["source"].items()
               if key not in ("tracked_inventory", "native_inputs",
                              "mathematical_inputs", "source_modules_sha256")}
    donor_context = donor_before["provider_context"]
    need(donor_before.get("status") == "ready-for-full-verification"
         and donor_before.get("source") == summary
         and donor_before.get("runtime") == FULL_PROGRESS_DONOR["runtime_key"]
         and donor_before.get("runtime_receipt") == pair(pins["runtime-preparation.json"])
         and donor_context.get("GITHUB_SHA") == FULL_PROGRESS_DONOR["controller_commit"]
         and donor_context.get("GITHUB_RUN_ID") == FULL_PROGRESS_DONOR["run_id"]
         and donor_context.get("GITHUB_RUN_ATTEMPT") == str(FULL_PROGRESS_DONOR["attempt"])
         and donor_context.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and donor_context.get("GITHUB_JOB") == "native"
         and donor_context.get("P196_CANDIDATE_COMMIT") == BASE_COMMIT
         and donor_context.get("P196_CANDIDATE_TREE") == BASE_TREE,
         "Original failed donor source/runtime/provider binding differs")
    failed, saved = donor["canonical-verification.json"], donor["cache-save-phase.json"]
    need(failed.get("run") == saved.get("run") == donor_context
         and failed.get("status") == "timed-out" and failed.get("returncode") == -9
         and failed.get("runner_exit_code") == 124 and failed.get("timeout_seconds") == 18480
         and failed.get("interruption_signal") is None
         and saved.get("status") == "passed" and saved.get("returncode") == 0
         and saved.get("runner_exit_code") == 0 and saved.get("interruption_signal") is None,
         "Original failed donor or successful progress-save phase was relabelled")
    report = donor["final-verification.json"]
    need(report.get("status") == "incomplete" and report.get("mode") == "full"
         and report.get("source_commit") == BASE_COMMIT
         and report.get("source_modules_sha256") == old["source"]["source_modules_sha256"]
         and set(report.get("phases", {})) == {"rules"}
         and report["phases"]["rules"].get("status") == "passed"
         and donor["cache-save-guard.json"].get("status") == "source-bound-progress-preserved"
         and donor["cache-save-guard.json"].get("marker") == FULL_PROGRESS_DONOR["marker"]
         and donor["cache-save-guard.json"].get("native_acceptance") == "not-asserted"
         and donor["job-outcomes.json"]["steps"]["cache_save"]["outcome"] == "success"
         and donor["job-outcomes.json"]["steps"]["canonical_gate"]["outcome"] == "failure",
         "Failed original report/progress custody must retain its actual status")
    need(original_runtime(donor_runtime, COMPILER_POLICY) == FULL_PROGRESS_DONOR["runtime_key"]
         and original_runtime(runtime, COMPILER_POLICY) == FULL_PROGRESS_DONOR["runtime_key"]
         and donor_runtime.get("replay_cache", {}).get("action") == "fresh-ledger-required"
         and donor_runtime["replay_cache"].get("previous_binding_matches") is False
         and donor_runtime.get("compiler_policy_transition", {}).get("inherited_replay_acceptance") is False,
         "Official compiler/checker policy differs from the exact donor")
    marker_name = "p196-final-source-cache.json"
    runtime_name = "p196-runtime-binding.json"
    ledger_name = "kernel-replay-ok.json"
    marker_raw, census_raw = (actual["progress-restored-cache-marker.json"],
                              actual["progress-restored-census.json"])
    need(len(actual["cache-source-check.json"]) <= 1024 * 1024
         and len(marker_raw) <= 16 * 1024 * 1024 and len(census_raw) <= 16 * 1024 * 1024
         and pair(identity(marker_raw)) == FULL_PROGRESS_DONOR["marker"],
         "The exact saved marker or bounded compact preflight differs")
    marker, census = parse(marker_raw), parse(census_raw)
    need(set(marker) == {"schema_version", "source", "runtime", "contents", "native_acceptance"}
         and marker.get("schema_version") == 1
         and marker.get("source") == donor_before["cache_source"]
         and marker.get("runtime") == FULL_PROGRESS_DONOR["runtime_key"]
         and marker.get("native_acceptance") ==
             "not-asserted; inspect original full report and final receipt"
         and marker.get("contents") == census
         and set(census) == {"files", "directories"},
         "Original complete marker/source/runtime/census correspondence differs")
    files, directories = census["files"], census["directories"]
    need(type(files) is dict and 0 < len(files) <= 65536
         and type(directories) is list and 0 < len(directories) <= 65536
         and all(type(name) is str for name in directories)
         and directories == sorted(set(directories)) and "build" in directories
         and runtime_name in files,
         "Original complete restored census shape differs")
    for name in list(files) + directories:
        need(type(name) is str and len(name.encode()) <= 4096
             and not name.startswith("/") and "\\" not in name
             and all(part not in ("", ".", "..") for part in name.split("/"))
             and (name == "build" or name.startswith("build/")
                  or name in (runtime_name, ledger_name)),
             "Restored census contains an invalid path")
    need(all(name == "build" or name.startswith("build/") for name in directories),
         "Restored directory census extends beyond the build tree")
    total = 0
    for name, item in files.items():
        need(type(item) is dict and set(item) == {"sha256", "bytes", "mode"}
             and type(item["bytes"]) is int and 0 <= item["bytes"] <= 2 * 1024 ** 3
             and type(item["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
             and type(item["mode"]) is str and re.fullmatch(r"0o[0-7]{1,4}", item["mode"])
             and name not in directories,
             "Restored file/mode identity is incomplete")
        total += item["bytes"]
    need(total <= 64 * 1024 ** 3, "Restored census exceeds its unchanged producer bound")
    has_ledger = ledger_name in files
    need((FULL_OPTIONAL_ORIGINAL_ROLE in actual) == has_ledger,
         "The original ledger role must exist exactly when the authenticated census lists it")
    retained = {marker_name: identity(marker_raw)}
    for name in (runtime_name, ledger_name):
        if name in files:
            raw = actual["progress-restored-" + name]
            need(len(raw) <= 16 * 1024 * 1024
                 and pair(identity(raw)) == pair(files[name]),
                 "Complete retained runtime/ledger bytes differ from the original census")
            retained[name] = identity(raw)
    previous = parse(actual["progress-restored-" + runtime_name])
    need(previous == donor_runtime["replay_cache"]["expected"],
         "Preserved donor runtime binding is not the authenticated original")
    expected_build = {"files": {name: item for name, item in files.items()
                                 if name.startswith("build/")},
                      "directories": directories}
    build_digest = fingerprint(expected_build)
    metadata = validate_full_progress_metadata(actual, before, source_root)
    progress = {
        "schema": "p196.same-policy-full-progress.restored-build.v1",
        "preserved_originals": retained, "observed_census": identity(census_raw),
        "build_census_sha256": build_digest,
        "restored_file_count": len(files), "restored_file_bytes": total,
        "retired_metadata": [name for name in (ledger_name, runtime_name, marker_name)
                             if name in retained],
        "build_artifacts_preserved": True, "inherited_replay_acceptance": False,
        "native_acceptance": False, "donor": FULL_PROGRESS_DONOR,
        "donor_record_pins": pins, "metadata": metadata,
    }
    binding_pin = identity(binding_raw)
    need(cache.get("schema_version") == 1
         and cache.get("action") == "same-policy-compilation-progress-fresh-replay-required"
         and cache.get("source") == summary
         and cache.get("cache_source") == {
             "binding_sha256": binding_pin["sha256"], "candidate_commit": BASE_COMMIT,
             "candidate_tree": BASE_TREE,
             "tracked_fingerprint_sha256": binding["source"]["tracked_fingerprint_sha256"],
             "mathematical_fingerprint_sha256": binding["source"]["mathematical_fingerprint_sha256"],
             "cache_epoch": binding["cache_epoch"]}
         and before.get("cache_source") == cache.get("cache_source")
         and cache.get("previous_marker") == identity(marker_raw)
         and cache.get("compiler_policy") == COMPILER_POLICY
         and cache.get("policy_binding") == binding_pin
         and cache.get("native_verification") == "not-run"
         and cache.get("main_updated") is False
         and cache.get("compilation_progress") == progress,
         "Original same-policy build-only transition differs")
    triple(cache["root_policy_authorization"])
    setup = runtime["compiler_policy_transition"]
    need(setup == {
             "status": "AUTHORIZED_SAME_POLICY_BUILD_PROGRESS_RUNTIME_SETUP",
             "binding": binding_pin, "preflight": identity(actual["cache-source-check.json"]),
             "root_authorization": cache["root_policy_authorization"],
             "compiler_policy": COMPILER_POLICY,
             "restored_build_census_sha256": build_digest,
             "preserved_originals": retained, "inherited_replay_acceptance": False,
             "native_acceptance": False},
         "Actual runtime did not consume the exact authenticated build-only transition")
    replay = runtime["replay_cache"]
    need(replay.get("action") == "fresh-ledger-required"
         and replay.get("previous_binding_matches") is False
         and replay.get("previous_binding_parse_error") is None
         and replay.get("retained_previous_binding") is None
         and replay.get("canonical_ledger_entries_rewritten") is False
         and "ledger_before" not in replay and "retained_ledger" not in replay
         and replay.get("expected") == previous,
         "Continuation must start with fresh replay accounting and zero inherited credit")
    validate_full_current_policy_tests(actual, before, source_root)


def validate_full_current_policy_tests(actual, before, source_root):
    """Preserve the complete current 40-case and setup-phase admission."""
    tests = parse(actual["compiler-policy-tests.json"])
    need(tests.get("schema") == "p196.compiler-policy.synthetic-tests.v1"
         and tests.get("synthetic_only") is True and tests.get("status") == "passed"
         and tests.get("expected_count") == tests.get("actual_count") == 40
         and type(tests.get("selected_tests")) is list
         and len(tests["selected_tests"]) == len(set(tests["selected_tests"])) == 40
         and all(type(name) is str for name in tests["selected_tests"])
         and all(tests.get(key) == [] for key in
                 ("failures", "errors", "skips", "expected_failures", "unexpected_successes"))
         and tests.get("network_calls") == tests.get("native_invocations") == 0
         and tests.get("production_approval") is False and tests.get("native_acceptance") is False,
         "All actual finite producer regression cases must pass without omissions")
    test_phase = parse(actual["compiler-policy-tests-phase.json"])
    log = test_phase.get("log", {})
    test_log_pin = identity(actual["compiler-policy-tests-phase.log"])
    need(test_phase.get("phase") == "compiler-policy-tests-phase"
         and test_phase.get("status") == "passed"
         and type(test_phase.get("returncode")) is int and test_phase["returncode"] == 0
         and type(test_phase.get("runner_exit_code")) is int and test_phase["runner_exit_code"] == 0
         and test_phase.get("timeout_seconds") == 45
         and test_phase.get("argv_exact") is True
         and test_phase.get("run") == before["provider_context"]
         and test_phase.get("interruption_signal") is None
         and not test_phase.get("evidence_finalization_errors")
         and not test_phase.get("terminated_remaining_descendants")
         and log.get("path") == "compiler-policy-tests-phase.log"
         and log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True
         and log.get("bytes") == log.get("stream_bytes") == test_log_pin["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == test_log_pin["sha256"],
         "Actual pre-checkout non-native regression phase/log differs")
    context, candidate = before["provider_context"], {"commit": BASE_COMMIT, "tree": BASE_TREE}
    for name, budget in (("cache-preflight", 210), ("runtime-setup", 540), ("source-before-phase", 210)):
        original_phase(parse(actual[name + ".json"]), actual[name + ".log"],
                       name, budget, context, candidate, expected_cwd=source_root)


def validate_full_build_streams(actual, report, validated, source_root):
    raw = actual["native-build-capture.json"]
    need(len(raw) <= 262144, "Native build capture receipt exceeds its finite bound")
    capture = parse(raw)
    need(capture == report["phases"]["build"].get("complete_streams")
         and capture.get("schema") == "p196.native-build.complete-streams.v1"
         and capture.get("status") == "COMPLETE_NATIVE_BUILD_STREAMS"
         and capture.get("complete") is True and capture.get("overflow") is False
         and capture.get("errors") == [] and capture.get("process_started") is True
         and type(capture.get("returncode")) is int and capture["returncode"] == 0
         and capture.get("argv") == ["lake", "build"] and capture.get("argv_exact") is True
         and capture.get("cwd") == str(Path(source_root) / "lean")
         and capture.get("maximum_combined_bytes") == 16 * 1024 * 1024
         and capture.get("native_acceptance") is False
         and set(capture.get("streams", {})) == {"stdout", "stderr"},
         "Actual complete FULL build stream capture differs")
    summary = validated["native_build_streams"]
    need(summary.get("complete") is True
         and summary.get("maximum_combined_bytes") == 16 * 1024 * 1024
         and triple(summary["receipt"]) == identity(raw),
         "Original validator did not retain the exact complete capture receipt")
    total = 0
    for name in ("stdout", "stderr"):
        data = actual["native-build." + name]
        pin = identity(data)
        need(capture["streams"][name] == {"path": "native-build." + name, **pin}
             and triple(summary[name]) == pin,
             "Original complete native build stream bytes differ: " + name)
        total += len(data)
    need(type(capture.get("retained_bytes")) is int
         and capture["retained_bytes"] == total <= 16 * 1024 * 1024,
         "Complete native build stream total exceeds its unchanged finite capture bound")

def validate_current_full_input(full, admission, expected):
    FULL_SOURCE_COUNTS = require_fresh_native_scope(expected)
    BASE_COMMIT, BASE_TREE = expected["baseline_commit"], expected["baseline_tree"]
    need({"commit": BASE_COMMIT, "tree": BASE_TREE} == FULL_PROGRESS_DONOR["candidate"]
         and FULL_SOURCE_COUNTS == FULL_PROGRESS_DONOR["source_counts"],
         "Progress-mode FULL must bind the exact frozen source and seven census counts")
    FULL_MODULES = FULL_SOURCE_COUNTS["active_modules"]
    FULL_INPUTS = FULL_SOURCE_COUNTS["mathematical_inputs"]
    FULL_PROJECTS = FULL_SOURCE_COUNTS["registered_projects"]
    FULL_ENDPOINTS = FULL_SOURCE_COUNTS["registered_endpoints"]
    FULL_COVERAGE = {"active_modules": FULL_MODULES, "mathematical_inputs": FULL_INPUTS,
                     "registered_projects": FULL_PROJECTS, "endpoint_entries": FULL_ENDPOINTS}
    FULL_PRODUCER_MANIFEST = expected["full_producer_manifest"]
    FULL_PRODUCER_CONTRACT = expected["full_producer_contract"]
    FULL_CONTROL_FILES = expected["full_control_files"]
    FULL_ORIGINAL_ROLES = set(expected["full_original_roles"])
    MAX_JSON, MAX_INPUT = 32 * 1024 * 1024, 256 * 1024 * 1024
    need(triple(full["source_binding"]) == expected["source_binding"],
         "The fresh FULL source binding is not the reviewed exact final census")
    need(full.get("source_commit") == BASE_COMMIT and full.get("source_tree") == BASE_TREE
         and full.get("producer_manifest") == FULL_PRODUCER_MANIFEST
         and full.get("producer_contract") == FULL_PRODUCER_CONTRACT,
         "Exact fresh-replay complete-source FULL contract required")
    report_raw = bound(full["report"], MAX_JSON)
    report = parse(report_raw)
    binding_raw = bound(full["source_binding"], MAX_JSON)
    binding = parse(binding_raw)
    need(binding.get("schema_version") == 1
         and binding.get("candidate_commit") == BASE_COMMIT
         and binding.get("candidate_tree") == BASE_TREE
         and binding.get("control_files") == FULL_CONTROL_FILES
         and binding.get("cache_epoch") == "compiler_j1_fresh_replay_v1"
         and binding.get("runtime_contract", {}).get("compiler_policy") == COMPILER_POLICY,
         "Original FULL source/control/policy binding differs")
    state = binding["source"]
    base_inputs = validate_original_input_map(state["mathematical_inputs"], FULL_INPUTS)
    native_names = set(base_inputs) | set(FULL_IDENTITY_SUPPORT) | {".gitattributes"}
    need(state["native_inputs"] == {
             name: state["tracked_inventory"][name] for name in sorted(native_names)},
         "Original FULL native domain must preserve every mathematical and side input")
    counts = state["counts"]
    need(counts.get("tracked_files") == len(state["tracked_inventory"])
         and counts.get("native_inputs") == len(state["native_inputs"])
         and counts.get("mathematical_inputs") == len(base_inputs)
         and state.get("tracked_fingerprint_sha256") == fingerprint(state["tracked_inventory"])
         and state.get("native_fingerprint_sha256") == fingerprint(state["native_inputs"]),
         "Original complete source inventory/count fingerprints differ")
    need(all(counts.get(k) == v for k, v in FULL_SOURCE_COUNTS.items())
         and state.get("mathematical_fingerprint_sha256") == fingerprint(base_inputs)
         and state.get("toolchain") == TOOLCHAIN,
         "Original full mathematical universe/counts differ")
    execution = binding["compiler_policy_execution"]
    need(execution == {
             "schema": "p196.compiler-policy.same-policy-full-continuation.v1",
             "mode": "same-policy-build-progress",
             "source_state_sha256": fingerprint(state), "donor": FULL_PROGRESS_DONOR,
             "cache_restore_allowed": True, "cache_fallback_allowed": False,
             "compilation_progress_only": True, "inherited_replay_acceptance": False,
             "fresh_official_replays_required": FULL_MODULES,
             "accepted_unchanged_count_required": 0,
             "prior_probe_success_required": False, "native_acceptance": False},
         "Original exact same-source build-progress execution binding differs")
    originals = full["original_evidence"]
    need(isinstance(originals, dict) and set(originals) == FULL_ORIGINAL_ROLES |
         ({FULL_OPTIONAL_ORIGINAL_ROLE} if FULL_OPTIONAL_ORIGINAL_ROLE in originals else set()),
         "Complete finite original FULL evidence roles required")
    need(sum(triple(d)["bytes"] for d in originals.values()) <= MAX_INPUT,
         "Complete original FULL evidence exceeds finite total bound")
    actual = {role: bound(desc, MAX_INPUT if role == "original-zip" else MAX_JSON)
              for role, desc in originals.items()}
    ci = full["ci"]
    need(ci.get("mode") == "full" and full.get("run_id") == ci.get("run_id")
         and full.get("attempt") == ci.get("attempt"),
         "Original full provider selectors differ")
    provider = original_provider(actual, ci, BASE_COMMIT, BASE_TREE)
    before = parse(actual["source-before.json"])
    after = parse(actual["final-full-gate.json"])
    runtime = parse(actual["runtime/runtime-preparation.json"])
    phase = parse(actual["canonical-verification.json"])
    cache = parse(actual["cache-source-check.json"])
    runtime_key = original_runtime(runtime, COMPILER_POLICY)
    source_summary = {key: value for key, value in state.items()
                      if key not in ("tracked_inventory", "mathematical_inputs",
                                     "source_modules_sha256", "native_inputs")}
    context = before["provider_context"]
    need(context.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and context.get("GITHUB_SHA") == ci["controller_commit"]
         and context.get("GITHUB_RUN_ID") == str(ci["run_id"])
         and context.get("GITHUB_RUN_ATTEMPT") == str(ci["attempt"])
         and context.get("P196_CANDIDATE_COMMIT") == BASE_COMMIT
         and context.get("P196_CANDIDATE_TREE") == BASE_TREE
         and isinstance(context.get("GITHUB_JOB"), str) and context["GITHUB_JOB"],
         "Original source-before provider context differs")
    need(before.get("status") == "ready-for-full-verification"
         and before.get("source") == after.get("source") == source_summary
         and before.get("runtime") == runtime_key
         and before.get("runtime_receipt") == pair(identity(actual["runtime/runtime-preparation.json"]))
         and before.get("native_verification") == "not-run"
         and before.get("main_updated") is False,
         "Actual original source/runtime before/after equality differs")
    need(after.get("schema_version") == 1
         and after.get("status") == "passed-final-integrated-full-verification"
         and after.get("candidate_commit") == BASE_COMMIT
         and after.get("candidate_tree") == BASE_TREE
         and after.get("provider_context") == context
         and after.get("source_before") == pair(identity(actual["source-before.json"]))
         and after.get("runtime_receipt") == pair(identity(actual["runtime/runtime-preparation.json"]))
         and after.get("phase_receipt") == pair(identity(actual["canonical-verification.json"]))
         and after.get("raw_report") == pair(identity(report_raw))
         and after.get("raw_report_modified") is False and after.get("main_updated") is False
         and after.get("compiler_policy") == COMPILER_POLICY
         and after.get("fresh_official_kernel_replays") == FULL_MODULES
         and after.get("accepted_unchanged_replays") == 0,
         "Original final FULL gate did not pass the exact fresh scope")
    validated = after["validated_report"]
    source_root = validated["candidate"]["root"]
    need(isinstance(source_root, str) and Path(source_root).is_absolute()
         and validated["candidate"].get("commit") == BASE_COMMIT
         and validated["candidate"].get("tree") == BASE_TREE
         and validated.get("schema") == "p196.final-integrated-full.report-validation.v1"
         and validated.get("status") == "passed" and validated.get("mode") == "full"
         and validated.get("coverage") == FULL_COVERAGE
         and validated.get("original_report_untouched") is True
         and validated.get("validation_performed_native_execution") is False
         and validated.get("projects_without_endpoints") == [],
         "Original complete-source validation scope differs")
    validate_full_progress(actual, binding, binding_raw, cache, runtime, before, source_root)
    validate_full_build_streams(actual, report, validated, source_root)
    original_phase(phase, actual["canonical-verification.log"],
                   "canonical-verification", 18480, context, provider["candidate"],
                   [before["python_executable"], "-B", "tools/verify.py", "--report-json",
                    validated["report"]["path"]], source_root)
    for key, raw in (("report", report_raw),
                     ("phase_receipt", actual["canonical-verification.json"]),
                     ("phase_log", actual["canonical-verification.log"]),
                     ("runtime_receipt", actual["runtime/runtime-preparation.json"])):
        need(pair(validated[key]) == pair(identity(raw)),
             "Original validator identity differs: " + key)
    need(actual["canonical-verification.log"].splitlines()
         and actual["canonical-verification.log"].splitlines()[-1] == b"ALL CHECKS PASSED",
         "Complete original full log lacks its final completion marker")
    need(report.get("status") == "passed" and report.get("errors") == []
         and report.get("mode") == "full" and report.get("source_commit") == BASE_COMMIT
         and report.get("source_modules_sha256") == state["source_modules_sha256"]
         and report.get("requested_build_modules") == sorted(state["source_modules_sha256"])
         and report.get("registered_projects") == FULL_PROJECTS
         and report.get("registered_endpoint_entries") == FULL_ENDPOINTS
         and report.get("registry_sha256") == state["registry_sha256"]
         and report.get("compiler_version") == runtime["lean"]["version"]
         and report.get("verification_script_sha256") == FULL_IDENTITY_SUPPORT["tools/verify.py"]
         and report.get("verification_support_sha256") == {
             Path(path).name: digest for path, digest in FULL_IDENTITY_SUPPORT.items()
             if path != "tools/verify.py"}
         and set(report.get("allowed_axioms", [])) == STANDARD_AXIOMS,
         "Original full report/source snapshot differs")
    replay = report["phases"]["kernel_replay"]
    need(replay.get("module_count") == replay.get("requested_replay_count") == FULL_MODULES
         and replay.get("accepted_unchanged_count") == replay.get("incomplete_count") == 0
         and set(replay["accepted_module_keys"]) == set(state["source_modules_sha256"])
         and validated.get("kernel_replay") == {
             key: replay[key] for key in ("module_count", "accepted_unchanged_count",
                                         "requested_replay_count", "incomplete_count")},
         "Original complete fresh replay was not established")
    final_phase = parse(actual["final-report-binding.json"])
    original_phase(final_phase, actual["final-report-binding.log"],
                   "final-report-binding", 270, context, provider["candidate"],
                   expected_cwd=source_root)
    need(datetime.datetime.fromisoformat(final_phase["started_at"]) >=
         datetime.datetime.fromisoformat(phase["finished_at"]),
         "Completed final binding phase does not follow the native phase")
    for key, raw in actual.items():
        if key.startswith("literal-audit-originals/"):
            need(identity(raw) == FULL_LITERAL_ORIGINALS[key],
                 "Retained historical literal source changed: " + key)
    validate_full_literal_evidence(actual, before, after, state, context,
                                   provider["candidate"], source_root, phase)
    accepted = {"run_id": full["run_id"], "source_commit": BASE_COMMIT,
                "source_tree": BASE_TREE, "report": triple(full["report"]),
                "source_binding": triple(full["source_binding"]), "ci": ci,
                "original_evidence": {key: triple(value) for key, value in originals.items()},
                "independent_acceptance": triple(full["independent_acceptance"]),
                "native_evidence_accepted": True, "fresh_official_replays": FULL_MODULES,
                "accepted_unchanged_replays": 0, "compiler_policy": COMPILER_POLICY}
    need(admission.get("admitted_full") == accepted,
         "Genuine Root acceptance of these complete original FULL bytes required")
    need(isinstance(parse(bound(full["independent_acceptance"], MAX_JSON)), dict),
         "Bound independent actual FULL acceptance is required")
    return {"report": report, "report_raw": report_raw, "binding": binding,
            "base_inputs": base_inputs, "originals": actual,
            "before": before, "after": after, "runtime": runtime,
            "validated": validated, "acceptance": accepted}

def validate_retained_literal_audits(value, admission, full, expected):
    """Reuse only the fixed accepted R3 literal audits with exact current inputs."""
    BASE_COMMIT, BASE_TREE = expected["baseline_commit"], expected["baseline_tree"]
    FULL_MODULES = expected["source_counts"]["active_modules"]
    MAX_JSON = 32 * 1024 * 1024
    need(expected["retained_literal_audits"] == RETAINED_R3
         and expected["retained_full_type_audits"] == THREE_FULL_TYPE_AUDITS,
         "Exact retained literal source constants differ")
    need(isinstance(value, dict) and set(value) == {"mode", "records"}
         and value["mode"] == RETAINED_R3["mode"]
         and isinstance(value["records"], dict)
         and set(value["records"]) == set(RETAINED_R3["records"]),
         "Exact separately retained R3 literal-audit roles required")
    descriptors = value["records"]
    need(all(triple(descriptors[name]) == pin
             for name, pin in RETAINED_R3["records"].items())
         and sum(pin["bytes"] for pin in RETAINED_R3["records"].values()) <= MAX_JSON,
         "Retained R3 complete identities or existing finite byte bound differ")
    raw = {name: bound(descriptors[name], MAX_JSON) for name in sorted(descriptors)}
    root = parse(raw["root-acceptance.json"])
    admitted = parse(raw["admitted.json"])
    peer = parse(raw["independent-acceptance.json"])
    proof = parse(raw["source-equivalence-review.json"])
    proof_evidence = parse(raw["source-equivalence-evidence.json"])
    historical = RETAINED_R3["historical"]
    candidate = {"commit": historical["source_commit"], "tree": historical["source_tree"]}
    need(root.get("reviewer_task") == "/root"
         and root.get("status") == "ACCEPTED_ACTUAL_THREE_MODULE_NATIVE_EVIDENCE"
         and all(root.get(key) == historical[key] for key in
                 ("run_id", "attempt", "job_id", "source_commit", "source_tree"))
         and root.get("accepted_extension_data") == identity(raw["admitted.json"])
         and root.get("independent_native_review") == identity(raw["independent-acceptance.json"])
         and peer.get("status") == "PASS_NATIVE_EXTENSION_ONLY"
         and peer.get("native_evidence_accepted") is True
         and peer.get("ci") == admitted.get("ci") == historical["ci"]
         and peer.get("source_commit") == admitted.get("source_commit") == candidate["commit"]
         and peer.get("source_tree") == admitted.get("source_tree") == candidate["tree"],
         "Genuine fixed R3 Root, admitted and independent receipts differ")
    need(admitted.get("native_evidence_accepted") is True
         and admitted.get("fresh_official_replays") == 3
         and admitted.get("accepted_unchanged_replays") == 0
         and admitted.get("audited_projects") == 3 and admitted.get("audited_endpoints") == 9
         and admitted.get("literal_full_type_audits") == 3
         and admitted.get("compiler_policy") == COMPILER_POLICY
         and admitted.get("full_baseline_acceptance_transferred") is False
         and peer.get("scope", {}).get("original_public_type_arguments") == 213
         and peer["scope"].get("literal_full_type_audits") == 3
         and peer["scope"].get("full_baseline_acceptance_transferred") is False,
         "Historical R3 scope must stay three audits and grant no FULL credit")
    need(admitted.get("source_binding") == identity(raw["source-binding.json"])
         and admitted.get("selection") == identity(raw["selection.json"])
         and admitted.get("producer_contract") == identity(raw["output-contract.json"])
         and admitted.get("target_manifest") == identity(raw["target-manifest.json"])
         and parse(raw["plan.json"]).get("full_type_audits") == THREE_FULL_TYPE_AUDITS
         and parse(raw["selection.json"]).get("full_type_audits") == THREE_FULL_TYPE_AUDITS
         and [row["full_argument_count"] for row in THREE_FULL_TYPE_AUDITS]
             == RETAINED_R3["argument_counts"],
         "Retained exact three full types, original arguments or source selectors differ")
    need(proof.get("status") == "PASS_EXACT_RETAINED_LITERAL_SCOPE_AT_CURRENT_9FA"
         and proof.get("historical", {}).get("Root_acceptance")
             == identity(raw["root-acceptance.json"])
         and proof.get("historical", {}).get("admitted") == identity(raw["admitted.json"])
         and proof.get("historical", {}).get("independent")
             == identity(raw["independent-acceptance.json"])
         and proof.get("dependencies", {}).get("imports") == RETAINED_R3["dependency_imports"]
         and proof.get("complete_evidence") == identity(raw["source-equivalence-evidence.json"]),
         "Exact independent retained-source equivalence evidence differs")
    need({row["path"]: {"mode": "100644", **row["identity"]}
          for row in proof_evidence["complete_source_records"]} == RETAINED_R3["files"],
         "Retained equivalence evidence omitted or changed a source/configuration file")
    state = full["binding"]["source"]
    need(all(state["tracked_inventory"].get(path) ==
             {"mode": pin["mode"], "bytes": pin["bytes"], "sha256": pin["sha256"],
              "blob": pin["git_blob"]}
             for path, pin in RETAINED_R3["files"].items()),
         "The final FULL candidate changed a retained R3 source, audit, registry or configuration")
    need(all(state["source_modules_sha256"].get(module) ==
             RETAINED_R3["files"]["lean/" + module.replace(".", "/") + ".lean"]["sha256"]
             for module in RETAINED_R3["dependency_imports"])
         and set(RETAINED_R3["dependency_imports"]) ==
             {"P196.Foundations.LychrelDigitSums",
              "P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary", *THREE_MODULES},
         "The exact five-module retained R3 dependency closure changed")
    runtime = parse(raw["runtime.json"])
    need(admitted["original_evidence"].get("runtime/runtime-preparation.json") == identity(raw["runtime.json"]),
         "Retained R3 runtime receipt is not the admitted original")
    runtime_key = original_runtime(runtime, COMPILER_POLICY)
    need(runtime_key == original_runtime(full["runtime"], COMPILER_POLICY),
         "Current FULL and retained literal-audit official runtime identities differ")
    literals = []
    previous_finish = None
    for expected, arguments, reviewed in zip(
            THREE_FULL_TYPE_AUDITS, RETAINED_R3["argument_counts"], peer["literal_audits"]):
        name = expected["phase"]
        phase_raw, log_raw = raw[name + ".json"], raw[name + ".log"]
        need(admitted["original_evidence"].get(name + ".json") == identity(phase_raw)
             and admitted["original_evidence"].get(name + ".log") == identity(log_raw),
             "A retained literal phase/log is not the exact admitted original")
        phase = original_phase(parse(phase_raw), log_raw, name, 270,
                               RETAINED_R3["context"], candidate,
                               ["lake", "env", "lean",
                                str(Path(RETAINED_R3["source_root"]) / expected["path"])],
                               str(Path(RETAINED_R3["source_root"]) / "lean"))
        axioms = literal_axioms(log_raw.replace(b"\n ", b" "), expected["endpoints"])
        need(reviewed == {"path": expected["path"], "source": expected["identity"],
                          "phase": identity(phase_raw), "log": identity(log_raw),
                          "observed_axioms": axioms, "full_argument_count": arguments,
                          "literal_examples": 3}
             and expected["full_argument_count"] == arguments
             and expected["literal_examples"] == 3
             and expected["anonymous_full_type_check_required"] is True
             and expected["standard_axiom_audit_required"] is True
             and expected["original_queries_preserved"] is True
             and (previous_finish is None or
                  datetime.datetime.fromisoformat(phase["started_at"]) >=
                  datetime.datetime.fromisoformat(previous_finish)),
             "Retained R3 anonymous full type, axioms, arguments, query or order differs")
        previous_finish = phase["finished_at"]
        literals.append(reviewed)
    need(len(literals) == 3 and sum(row["full_argument_count"] for row in literals) == 213,
         "All three retained R3 literal audits and 213 arguments are mandatory")
    accepted = {
        "mode": RETAINED_R3["mode"], "historical": historical,
        "records": RETAINED_R3["records"], "source_files": RETAINED_R3["files"],
        "source_files_fingerprint_sha256": fingerprint(RETAINED_R3["files"]),
        "dependency_imports": RETAINED_R3["dependency_imports"],
        "final_candidate": {"commit": BASE_COMMIT, "tree": BASE_TREE},
        "final_full": {"run_id": full["acceptance"]["run_id"],
                       "source_binding": full["acceptance"]["source_binding"],
                       "fresh_official_replays": FULL_MODULES, "accepted_unchanged_replays": 0},
        "runtime": runtime_key, "literal_audits": literals,
        "new_native_executions": 0, "inherited_replay_credit": 0,
        "final_fresh_full_required": True,
        "historical_full_baseline_acceptance_transferred": False}
    need(admission.get("admitted_retained_literal_audits") == accepted,
         "Genuine Root INPUT must bind the separate exact retained R3 predicate")
    return accepted

def validate_final_fresh_audit_sources(full, state):
    audits = full["after"]["literal_type_audits"]
    selected = [item["source"] for item in audits["fresh_prior_literal_audits"]]
    selected += [audits["new_literal_audit"], audits["fresh_full22_literal_audit"]["source"]]
    need(len(selected) == len({item["path"] for item in selected}) == 5,
         "All five distinct fresh literal-audit sources are required at finalization")
    result = {}
    for item in selected:
        path = item["path"]
        row = full["binding"]["source"]["tracked_inventory"][path]
        wanted = {"mode": row["mode"], "bytes": row["bytes"],
                  "sha256": row["sha256"], "git_blob": row["blob"]}
        actual = state["tracked"][path]
        need(actual["mode"] == wanted["mode"] and equal_pin(actual, wanted),
             "A fresh literal-audit source changed after the complete FULL: " + path)
        result[path] = wanted
    return result


def native_inputs(request, plan, state):
    native, expected = request["native"], plan["native_evidence"]
    counts = require_fresh_native_scope(expected)
    required = {"baseline_archive", "baseline_members", "full", "retained_literal_audits", "original_copies"} | set(NATIVE_EXTERNAL_ROLES)
    need(set(native) == required, "Exact whole-current native input roles required")
    packaging_raw = read_descriptor(native["packaging_request"])
    packaging_request = decode(packaging_raw)
    role_pins = native_role_bindings(packaging_request, expected)
    b = packaging_request["binding"]
    original_index = decode(read_descriptor(native["packaging_original_inputs"]))
    need(set(original_index) == set(native["original_copies"]) == set(role_pins),
         "Complete genuine packaging original-copy census differs")
    original_files = {}
    total = 0
    for role, row in sorted(original_index.items()):
        need(relative(role) == role and "/" not in role and set(row) == {"original", "retained"},
             "Original inventory row differs")
        item = native["original_copies"][role]
        actual = pinned(descriptor(item), item)
        need(equal_pin(actual, row["original"]) and equal_pin(actual, row["retained"])
             and equal_pin(actual, role_pins[role]), "Original complete identity differs")
        total += actual["bytes"]
        need(total <= 512 * 1024 * 1024, "Complete original evidence exceeds bound")
        original_files[role] = {"path": item["path"], **triple(actual)}
    def original(role):
        return read_file(Path(original_files[role]["path"]), original_files[role])
    def original_json(role):
        return decode(original(role))
    def evidence(label, role):
        names = sorted(b[label]["original_evidence"])
        need(role in names, "Required original role absent")
        return original(label + "-original-" + str(names.index(role)).zfill(2) + ".bin")
    def record(label, role):
        return decode(evidence(label, role))
    source_review = original_json("source-review.json")
    input_review = original_json("input-review.json")
    need(source_review.get("status") == "PASS"
         and source_review.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_SOURCE"
         and source_review.get("reviewer_task") == "/root"
         and source_review.get("binding") == {
             "helper_source": expected["packager_source_reference"], "consumers": b["consumers"]},
         "Genuine exact packager SOURCE review required")
    need(input_review.get("status") == "PASS"
         and input_review.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_INPUT"
         and input_review.get("reviewer_task") == "/root"
         and input_review.get("binding_sha256") == fingerprint(b)
         and input_review.get("source_review") == triple(packaging_request["source_review"]),
         "Genuine exact packaging INPUT review required")
    item, summary = b["full"], native["full"]
    need(set(summary) == {"run_id", "report", "source_binding", "independent_acceptance"}
         and summary == {"run_id": item["run_id"], "report": triple(item["report"]),
             "source_binding": triple(item["source_binding"]),
             "independent_acceptance": triple(item["independent_acceptance"])},
         "Bound current FULL run/report/acceptance summary differs")
    selected = expected["retained_literal_audits"]
    need(native["retained_literal_audits"] == {
         "mode": selected["mode"], "records": selected["records"]},
         "The separate retained R3 summary differs")
    actual_full = dict(item)
    actual_full.update(
        report=original_files["full-original-report.json"],
        source_binding=original_files["full-original-source-binding.json"],
        independent_acceptance=original_files["full-independent-acceptance.json"],
        original_evidence={role: original_files["full-original-" + str(index).zfill(2) + ".bin"]
                           for index, role in enumerate(sorted(item["original_evidence"]))})
    admitted_full = validate_current_full_input(actual_full, input_review, expected)
    actual_retained = {"mode": selected["mode"],
        "records": {name: original_files["retained-r3-" + name] for name in selected["records"]}}
    retained_acceptance = validate_retained_literal_audits(
        actual_retained, input_review, admitted_full, expected)
    baseline = ROOT / expected["baseline_path"]
    archive_pin = pinned(baseline, native["baseline_archive"], 128 * 1024 * 1024)
    names = {"active_ci_report.json", "lean_ci_verification.json", "lean_input_manifest.json"}
    need(set(native["baseline_members"]) == names, "Exact three baseline members required")
    members_raw = {}
    with tarfile.open(baseline, "r:") as archive:
        members = archive.getmembers()
        need(len(members) == 3 and {m.name for m in members} == names
             and all(m.isfile() and not m.linkname for m in members)
             and sum(m.size for m in members) <= 64 * 1024 * 1024,
             "Bounded original-report baseline archive differs")
        for m in members:
            need(0 < m.size <= 32 * 1024 * 1024, "Baseline member bound")
            with archive.extractfile(m) as stream:
                body = stream.read(m.size + 1)
            need(len(body) == m.size and equal_pin(pin_bytes(body), native["baseline_members"][m.name]),
                 "Complete baseline member identity differs")
            members_raw[m.name] = body
    need(file_pin(baseline) == archive_pin, "Baseline archive changed")
    need(members_raw["active_ci_report.json"] == original("full-original-report.json"),
         "Archived FULL report differs from retained original")
    full = admitted_full["report"]
    source_binding = admitted_full["binding"]
    base_state = source_binding["source"]
    base_map = base_state["mathematical_inputs"]
    need(state["mathematical_input_git_blob_sha1"] == base_map
         and state["source_modules_sha256"] == base_state["source_modules_sha256"]
         and len(base_map) == counts["mathematical_inputs"]
         and len(state["source_modules_sha256"]) == counts["active_modules"],
         "Every current mathematical input/module must be in the fresh complete FULL")
    for name, row in base_state["native_inputs"].items():
        current = state["tracked"][name]
        need(current["mode"] == row["mode"] and current["git_blob"] == row["blob"]
             and current["sha256"] == row["sha256"] and current["bytes"] == row["bytes"],
             "A complete fresh FULL native input changed")
    final_fresh_audit_sources = validate_final_fresh_audit_sources(admitted_full, state)
    for name, row in selected["files"].items():
        current = state["tracked"][name]
        need(current["mode"] == row["mode"] and equal_pin(current, row),
             "A retained R3 source, audit, registry or configuration changed after FULL")
    for member in ("lean_ci_verification.json", "lean_input_manifest.json"):
        derived = decode(members_raw[member])
        derivation = derived["packaging_derivation"]
        need(derived["schema"] == 4 and derived["status"] == "passed"
             and derivation["classification"] == "DERIVED_PACKAGING_METADATA_FROM_ADMITTED_ORIGINALS"
             and derivation["original_program_receipt_claimed"] is False
             and derivation["original_report"] == native["full"]["report"]
             and derivation["original_source_binding"] == native["full"]["source_binding"]
             and derivation["compiler_policy"] == expected["compiler_policy"]
             and derivation["fresh_official_kernel_replays"] == counts["active_modules"]
             and derivation["accepted_unchanged_replays"] == 0
             and derivation["historical_0103_or_delta_acceptance_transferred"] is False,
             "Baseline derived metadata relabels an original or historical acceptance")
    base_manifest = decode(members_raw["lean_input_manifest.json"])
    need(base_manifest["input_git_blob_sha1"] == base_map and base_manifest["input_count"] == counts["mathematical_inputs"],
         "Derived baseline input map differs from original source")
    package = decode(read_descriptor(native["packaging_execution"]))
    need(package["schema"] == "p196.native-evidence-packaging.execution-receipt.v1"
         and package["status"] == "PACKAGED_AND_CANONICALLY_VALIDATED"
         and package["source_and_git_guards_passed"] is True
         and package["native_invocations"] == package["original_endpoint_calls"]
             == package["index_writes"] == package["ref_writes"] == 0
         and package["historical_0103_or_delta_acceptance_transferred"] is False
         and package["single_full_current_run_claimed"] is True
         and package["outer_returncode"] is None
         and package["acceptance_requires_actual_outer_exit_zero"] is True,
         "Actual successful read-only current FULL packager receipt required")
    need(package["source"] == {"commit": expected["baseline_commit"],
                               "tree": expected["baseline_tree"]}
         and package["source"] == {"commit": b["candidate_commit"], "tree": b["candidate_tree"]}
         and equal_pin(package["baseline_archive"], native["baseline_archive"])
         and package["original_full_report"] == native["full"]["report"]
         and package["original_full_source_binding"] == native["full"]["source_binding"]
         and package["fresh_full_source"] == {
             "commit": expected["baseline_commit"], "tree": expected["baseline_tree"],
             "run_id": native["full"]["run_id"]}
         and package["ordered_original_delta_reports"] == []
         and package["extension_admission"] is None
         and input_review["admitted_extensions"] == []
         and package["full_admission"] == admitted_full["acceptance"]
         and package["retained_literal_audits"] == retained_acceptance
         and package["compiler_policy"] == expected["compiler_policy"],
         "Actual package is not the exact current FULL and separate retained-audit admission")
    need(package["full_admission"]["fresh_official_replays"] == counts["active_modules"]
         and package["full_admission"]["accepted_unchanged_replays"] == 0
         and retained_acceptance["new_native_executions"] == 0
         and retained_acceptance["inherited_replay_credit"] == 0,
         "All current modules require fresh official replay; retained audits add no replay credit")
    outer = decode(read_descriptor(native["packaging_outer_original"]))
    cleanup = decode(read_descriptor(native["packaging_process_custody"]))
    need(outer["schema"] == "p196.native-evidence-hosted.actual-outer-outcome.v1"
         and outer["returncode"] == outer["actual_child_returncode"] == 0
         and outer["direct_child_reaped"] is True and outer["owned_descendant_cleanup_complete"] is True
         and outer["interruption"] is None and outer["signal"] is None and outer["error"] is None
         and outer["native_request"] == pin_bytes(packaging_raw)
         and equal_pin(outer["owned_process_custody"], native["packaging_process_custody"])
         and cleanup["complete"] is True and cleanup["direct_child_reaped"] is True
         and cleanup["errors"] == [] and cleanup["cleanup_deadline_reached"] is False,
         "Genuine actual packager outer0 and owned-process cleanup required")
    phase = decode(read_descriptor(native["packaging_phase_original"]))
    phase_log = read_descriptor(native["packaging_phase_log"])
    argv = outer["argv"]
    need("--" in argv and phase["schema_version"] == 1 and phase["phase"] == "native-evidence-package"
         and phase["status"] == "passed" and phase["returncode"] == phase["runner_exit_code"] == 0
         and phase["argv_exact"] is True and phase["argv"] == argv[argv.index("--")+1:]
         and phase["argv"][-2:] == ["--request-sha256", pin_bytes(packaging_raw)["sha256"]]
         and phase["cwd"] == outer["cwd"] == b["repository"] and phase["timeout_seconds"] == 1800
         and phase["source"]["commit"] == b["candidate_commit"]
         and phase["source"]["tree"] == b["candidate_tree"]
         and phase.get("interruption_signal") is None
         and not phase.get("terminated_remaining_descendants")
         and not phase.get("evidence_finalization_errors"),
         "Original successful packaging phase differs")
    log = phase["log"]
    need(log["bytes"] == log["stream_bytes"] == len(phase_log)
         and log["sha256"] == log["stream_sha256"] == pin_bytes(phase_log)["sha256"]
         and log["file_fsync_succeeded"] is True and log["finalization"] == "completed",
         "Original packaging phase log is incomplete")
    projected_raw = read_descriptor(native["baseline_projection_result"])
    projected = decode(projected_raw)
    need(equal_pin(pin_bytes(projected_raw), package["baseline_projection_result"])
         and projected["schema"] == 2 and projected["status"] == "passed"
         and projected["mode"] == "full-evidence" and projected["errors"] == []
         and projected["extensions"] == [] and projected["input_git_blob_sha1"] == base_map
         and projected["coverage"]["active_modules"] == counts["active_modules"]
         and projected["coverage"]["mathematical_inputs"] == counts["mathematical_inputs"]
         and package["baseline_projection_later_input_acceptance"] is False,
         "Original baseline-only projection must not accept later inputs")
    current = {"docs/audit/" + name: pin for name, pin in request["canonical_records"].items()}
    need(set(package["current_records"]) == set(current)
         and all(equal_pin(package["current_records"][name], pin) for name, pin in current.items()),
         "Actual packaged current3 identities differ")
    approval = decode(read_descriptor(native["input_review"]))
    binding = {"candidate": request["candidate"], "canonical_records": request["canonical_records"],
               "native": {key: value for key, value in native.items() if key != "input_review"}}
    need(approval.get("schema") == "p196.final11.actual-native-input-review.v1"
         and approval.get("status") == "PASS" and approval.get("purpose") == "FINAL11_NATIVE_INPUTS"
         and approval.get("reviewer_task") == "/root" and approval.get("binding") == binding
         and approval.get("full_run_id") == b["full"]["run_id"]
         and approval.get("original_full_accepted") is True
         and approval.get("retained_literal_audits_accepted") is True
         and approval.get("all_current_modules_freshly_replayed") is True
         and approval.get("inherited_replay_credit") == 0
         and approval.get("actual_packager_outer_exit_code") == 0
         and approval.get("actual_packager_phase_exit_code") == 0
         and approval.get("actual_server_output_export_accepted") is True,
         "Exact genuine Root final native INPUT and successful server export required")
    need(isinstance(approval.get("evidence"), list) and 0 < len(approval["evidence"]) <= 32,
         "Independent actual INPUT evidence required")
    for item in approval["evidence"]:
        descriptor(item)
    result = {"baseline_archive": triple(archive_pin), "baseline_members": native["baseline_members"],
              "full": native["full"], "full_ci": b["full"]["ci"], "original_files": original_files,
              "package_source": package["source"], "package_isolated_result_tree": package["isolated_result_tree"],
              "source_counts": counts, "full_source_tree_sha256": full["source_tree_sha256"],
              "full_registry_sha256": full["registry_sha256"],
              "fresh_literal_audits": admitted_full["after"]["literal_type_audits"],
              "final_fresh_literal_audit_sources": final_fresh_audit_sources,
              "retained_literal_audits": retained_acceptance,
              "independent_input_review": native["input_review"],
              "current_record_identities": request["canonical_records"],
              "original_producer_phase_policy_and_literal_checks":
                  "Exact current consumer validators recheck complete fresh FULL originals and five fresh audits; retained R3 is independently joined to all fourteen current tuples and the same official runtime.",
              "single_full_current_run_claimed": True,
              "native_execution_by_Final11": False, "inherited_replay_credit": 0}
    write_json(OUT / "native-inputs.json", result, initial=True)
    return result

def validate_composition(raw, native, request, plan, state):
    value = decode(raw)
    expected = plan["native_evidence"]
    measured = require_fresh_native_scope(expected)
    need(value.get("schema") == 2 and value.get("status") == "passed"
         and value.get("mode") == "full-evidence" and value.get("errors") == []
         and value.get("extensions") == [],
         "Canonical complete current fresh FULL evidence did not pass")
    need(value["input_git_blob_sha1"] == state["mathematical_input_git_blob_sha1"]
         and value["identity"]["input_fingerprint_sha256"]
             == fingerprint(state["mathematical_input_git_blob_sha1"]),
         "Complete canonical input correspondence differs")
    base = value["baseline"]
    need(base["audited_commit"] == base["source_commit"] == expected["baseline_commit"]
         and base["mode"] == base["ci"]["mode"] == "full"
         and base["ci"] == native["full_ci"]
         and base["ci"]["conclusion"] == "success"
         and base["archive_sha256"] == native["baseline_archive"]["sha256"]
         and base["report_sha256"] == native["full"]["report"]["sha256"]
         and "postprocessing_recovery" not in base, "Canonical fresh FULL provenance differs")
    counts = {"active_modules": measured["active_modules"],
              "mathematical_inputs": measured["mathematical_inputs"],
              "registered_projects": measured["registered_projects"],
              "endpoint_entries": measured["registered_endpoints"],
              "unchanged_baseline_modules": measured["active_modules"],
              "new_modules": [], "extension_overlap_modules": [],
              "changed_registry_projects": [], "checked_extension_modules": 0,
              "extension_audited_projects": 0, "extension_audited_endpoint_entries": 0,
              "baseline_only_projects": measured["registered_projects"],
              "baseline_only_endpoint_entries": measured["registered_endpoints"]}
    need(value["coverage"] == counts
         and value["identity"]["source_tree_sha256"] == native["full_source_tree_sha256"]
         and value["identity"]["registry_sha256"] == native["full_registry_sha256"],
         "Exact current all-module/project/endpoint FULL coverage differs")
    installed = read_file(ROOT / "docs/audit/current_composition_validation.json",
                          request["canonical_records"]["current_composition_validation.json"])
    need(decode(installed) == value, "Canonical result differs from the packaged complete result")
    receipt = decode(read_file(ROOT / "docs/audit/lean_ci_verification.json"))
    manifest = decode(read_file(ROOT / "docs/audit/lean_input_manifest.json"))
    need(receipt["schema"] == manifest["schema"] == 4
         and receipt["status"] == manifest["status"] == "passed"
         and receipt["evidence_type"] == "fresh-full-baseline-exact-input-identity"
         and receipt["ci"]["mode"] == manifest["verification_mode"] == "full-evidence"
         and receipt["ci"]["single_full_ci_run_claimed"] is True
         and manifest["single_full_ci_run_claimed"] is True
         and manifest["single_verified_checkout_matches_all_current_inputs"] is True
         and manifest["later_extensions_required_for_extra_inputs"] is False
         and receipt["native_executed_by_packager"] is False
         and receipt["canonical_result_preserved_whole"] is True and receipt["derived_metadata"] is True
         and receipt["historical_0103_or_delta_acceptance_transferred"] is False,
         "Current metadata relabels an original or transfers historical verification")
    runs = receipt["ci"]["source_runs"]
    need(runs == [{"run_id": native["full"]["run_id"], "mode": "full",
                  "source_commit": expected["baseline_commit"],
                  "source_tree": expected["baseline_tree"],
                  "original_report": native["full"]["report"],
                  "independent_acceptance": native["full"]["independent_acceptance"],
                  "compiler_policy": expected["compiler_policy"],
                  "fresh_official_replays": measured["active_modules"],
                  "accepted_unchanged_replays": 0}],
         "Exactly one complete current fresh FULL source-run is required")
    for name in ("baseline", "extensions", "coverage", "limits"):
        need(receipt[name] == value[name], "Current canonical field differs: " + name)
    need(all(receipt["identity"][key] == item for key, item in value["identity"].items())
         and receipt["compiler_policy"] == expected["compiler_policy"]
         and receipt["audited_commit"] == native["package_source"]["commit"]
         and receipt["source_candidate_tree"] == native["package_source"]["tree"]
         and manifest["source_candidate"] == native["package_source"]
         and manifest["fresh_full_baseline"] == {
             "commit": expected["baseline_commit"], "tree": expected["baseline_tree"],
             "run_id": native["full"]["run_id"], "input_count": measured["mathematical_inputs"]},
         "Current derived identity/source scope differs")
    for record in (receipt, manifest):
        pointer = record["composition_validation"]
        need(pointer["path"] == "docs/audit/current_composition_validation.json"
             and equal_pin(pointer, request["canonical_records"]["current_composition_validation.json"]),
             "Current canonical composition reference differs")
    need(manifest["input_git_blob_sha1"] == value["input_git_blob_sha1"]
         and manifest["input_count"] == measured["mathematical_inputs"]
         and manifest["inputs_fingerprint_sha256"] == value["identity"]["input_fingerprint_sha256"]
         and receipt["baseline_projection_validation"]["external_custody_only"] is True
         and receipt["baseline_projection_validation"]["later_input_acceptance"] is False,
         "Current input map or baseline-only projection scope differs")
    return value

def require_maintenance_scope(plan, identity):
    maintenance = plan["maintenance"]
    count, ids = maintenance.get("test_count"), maintenance.get("ordered_test_ids")
    need(type(count) is int and count > 0
         and isinstance(ids, list) and len(ids) == count
         and all(isinstance(value, str) and value for value in ids)
         and len(set(ids)) == count, "Complete bound actual discovery count and unique ordered IDs required")
    observed = identity((json.dumps(ids, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())
    original = identity((json.dumps(ids, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode())
    need(maintenance.get("ordered_test_ids_identity") == observed,
         "Complete ordered discovery IDs differ from their bound identity")
    binding = maintenance.get("actual_discovery")
    need(isinstance(binding, dict) and set(binding) == {
        "schema", "source_cut", "tools_tree", "complete_tools_inventory", "producer_manifest",
        "records", "ordered_ids", "original_ordered_ids", "observed_count", "tests_executed_by_probe", "historical_outcome"},
        "Complete Root-adopted actual discovery binding required")
    required = maintenance["discovery_binding_requirements"]
    need(binding["schema"] == "p196.final11.bound-actual-discovery.v1"
         and binding["tools_tree"] == plan["python_tool_universe"]["tree"]
         and binding["tools_tree"] == required["tools_tree"]
         and binding["complete_tools_inventory"] == required["complete_tools_inventory"]
         and binding["producer_manifest"] == required["producer_manifest"]
         and binding["ordered_ids"] == observed and binding["original_ordered_ids"] == original
         and type(binding["observed_count"]) is int and binding["observed_count"] == count
         and type(binding["tests_executed_by_probe"]) is int and binding["tests_executed_by_probe"] == 0,
         "Actual discovery provenance or measured scope differs")
    source = binding["source_cut"]
    need(isinstance(source, dict) and set(source) == {"commit", "tree", "tools_tree"}
         and all(isinstance(source[key], str) and re.fullmatch(r"[0-9a-f]{40}", source[key])
                 for key in source)
         and source["tools_tree"] == binding["tools_tree"],
         "Immutable actual discovery source selection required")
    records = binding["records"]
    need(isinstance(records, dict) and set(records) == set(required["complete_DATA_records"]),
         "Every original discovery DATA body and Root adoption must be pinned")
    for value in records.values():
        need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
             and type(value["bytes"]) is int and value["bytes"] >= 0
             and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
             and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
             "Complete exact discovery DATA identity required")
    prior_matches = count == maintenance["historical_discovery_test_count"]
    historical = binding["historical_outcome"]
    need(isinstance(historical, dict) and type(historical.get("returncode")) is int
         and type(historical.get("unchanged_prior_predicate_passed")) is bool,
         "Exact historical discovery exit and predicate types required")
    need(historical == {
        "status": "passed" if prior_matches else "failed",
        "returncode": 0 if prior_matches else 1,
        "unchanged_prior_predicate_passed": prior_matches},
        "Historical discovery predicate and true original exit must be preserved")
    return {"count": count, "ids": ids, "identity": observed, "binding": binding}


DISCOVERY_CODE = r"""
import json, os, pathlib, sys, unittest
loader = unittest.TestLoader()
suite = loader.discover("tools", pattern="test_*.py")
flat = []
def walk(node):
    if isinstance(node, unittest.TestSuite):
        for child in node:
            walk(child)
    else:
        flat.append(node)
walk(suite)
ids = [test.id() for test in flat]
failed = [test.id() for test in flat if type(test).__name__ == "_FailedTest"]
skips = [test.id() for test in flat
         if getattr(test, "__unittest_skip__", False)
         or getattr(type(test), "__unittest_skip__", False)
         or getattr(getattr(test, getattr(test, "_testMethodName", ""), None), "__unittest_skip__", False)]
result = {"status": "passed" if len(ids) == len(set(ids)) == int(sys.argv[1])
          and not failed and not skips and not loader.errors else "failed",
          "python": str(pathlib.Path(sys.executable).resolve()), "version": list(sys.version_info[:3]),
          "dont_write_bytecode": sys.flags.dont_write_bytecode, "optimize": sys.flags.optimize,
          "cwd": os.getcwd(), "ids": ids, "collected_count": len(ids),
          "unique_count": len(set(ids)), "failed_imports": failed,
          "declared_skips": skips, "loader_errors": loader.errors,
          "tests_executed_by_probe": 0}
print(json.dumps(result, sort_keys=True))
raise SystemExit(0 if result["status"] == "passed" else 1)
"""
INTERPRETER_CODE = r"""
import json, os, pathlib, sys
print(json.dumps({"python": str(pathlib.Path(sys.executable).resolve()),
 "version": list(sys.version_info[:3]), "dont_write_bytecode": sys.flags.dont_write_bytecode,
 "optimize": sys.flags.optimize, "cwd": os.getcwd()}, sort_keys=True))
"""

def probes(request, plan):
    expected = require_maintenance_scope(plan, pin_bytes)
    target = request["python"]["path"]
    first = run_process([target, "-B", "-c", DISCOVERY_CODE, str(expected["count"])], "discovery-probe", 60)
    need(first["exit_code"] == 0, "Maintenance discovery failed")
    value = decode(read_file(Path(first["stdout"]), limit=MAX_LOG))
    need(value["status"] == "passed" and value["python"] == target and value["cwd"] == str(ROOT)
         and value["dont_write_bytecode"] == 1 and value["optimize"] == 0
         and value["collected_count"] == value["unique_count"] == expected["count"]
         and len(set(value["ids"])) == expected["count"] and not value["failed_imports"]
         and not value["declared_skips"] and not value["loader_errors"]
         and value["tests_executed_by_probe"] == 0, "Complete bound actual discovery contract failed")
    need(value["ids"] == expected["ids"]
         and pin_bytes(encoded(value["ids"])) == expected["identity"],
         "Runtime ordered discovery IDs differ from Root-adopted DATA")
    alias = shutil.which("python3", path=ENV["PATH"])
    need(alias and Path(alias).resolve(strict=True) == Path(target), "PATH python3 identity differs")
    second = run_process([alias, "-B", "-c", INTERPRETER_CODE], "path-python-probe", 60)
    need(second["exit_code"] == 0, "PATH interpreter probe failed")
    other = decode(read_file(Path(second["stdout"]), limit=MAX_LOG))
    need(other["python"] == target and other["version"] == value["version"]
         and other["cwd"] == str(ROOT) and other["dont_write_bytecode"] == 1
         and other["optimize"] == 0, "Canonical subprocess interpreter differs")
    result = {"discovery": value, "discovery_outer": first, "path_probe": other,
              "path_outer": second, "path_python3": alias,
              "path_python3_resolved": str(Path(alias).resolve(strict=True))}
    write_json(OUT / "interpreter-and-test-discovery.json", result, initial=True)
    return result

def expand_argv(spec, request):
    replacements = {"$" + "{PYTHON}": request["python"]["path"],
                    "$" + "{ROOT}": str(ROOT), "$" + "{EVIDENCE}": str(OUT),
                    "$" + "{MAINTENANCE}": request["maintenance_helper"]["path"]}
    result = []
    for original in spec["argv"]:
        value = original
        for key, replacement in replacements.items():
            value = value.replace(key, replacement)
        need(("$" + "{") not in value, "Unexpanded phase argument")
        result.append(value)
    return result

def phase_run(spec, request, native, plan, state, discovery, validation_remaining):
    argv = expand_argv(spec, request)
    need(argv[:2] == [request["python"]["path"], "-B"], "Canonical interpreter argv differs")
    outer = [request["timeout"]["path"], "--signal=TERM", "--kill-after=10s",
             str(spec["outer_timeout_seconds"]) + "s", request["python"]["path"], "-B",
             request["phase_runner"]["path"], "--evidence-dir", str(OUT / "phases"),
             "--timeout", str(spec["timeout_seconds"]), spec["id"], "--", *argv]
    result = run_process(outer, "gate-" + spec["id"], spec["outer_timeout_seconds"] + 10)
    need(result["exit_code"] == 0 and result["status"] == "finished", "Canonical outer process failed")
    validation_started = time.monotonic()
    need(validation_remaining > 0, "No remaining phase-validation budget")
    with bounded(validation_remaining, "Original phase evidence validation deadline"):
        receipt_path = OUT / "phases" / (spec["id"] + ".json")
        log_path = OUT / "phases" / (spec["id"] + ".log")
        receipt = decode(read_file(receipt_path))
        raw = read_file(log_path, limit=MAX_LOG)
        log_pin = pin_bytes(raw)
        need(receipt["schema_version"] == 1 and receipt["phase"] == spec["id"]
             and receipt["status"] == "passed" and receipt["runner_exit_code"] == receipt["returncode"] == 0
             and receipt["argv_exact"] is True and receipt["argv"] == argv
             and receipt["cwd"] == str(ROOT) and receipt["timeout_seconds"] == spec["timeout_seconds"]
             and receipt.get("interruption_signal") is None
             and not receipt.get("terminated_remaining_descendants", False)
             and not receipt.get("evidence_finalization_errors", []), "Original phase receipt is incomplete")
        need(receipt["source"]["status"] == "git-head-identity"
             and receipt["source"]["commit"] == request["candidate"]["commit"]
             and receipt["source"]["tree"] == request["candidate"]["tree"],
             "Actual phase source identity differs")
        log = receipt["log"]
        need(log["path"] == log_path.name and log["bytes"] == log["stream_bytes"] == log_pin["bytes"]
             and log["sha256"] == log["stream_sha256"] == log_pin["sha256"]
             and log["file_fsync_succeeded"] is True and log["finalization"] == "completed",
             "Complete original phase log is not authenticated")
        result = phase_semantics(spec, receipt, raw, result, native, request, plan, state, discovery)
        result["validation_elapsed_seconds"] = time.monotonic() - validation_started
        return result

def phase_semantics(spec, receipt, raw, outer, native, request, plan, state, discovery):
    result = {"order": spec["order"], "phase": spec["id"], "status": "passed",
              "runner_receipt": {"path": str(OUT / "phases" / (spec["id"] + ".json")),
                                 **triple(file_pin(OUT / "phases" / (spec["id"] + ".json")))},
              "raw_log": {"path": str(OUT / "phases" / (spec["id"] + ".log")), **pin_bytes(raw)},
              "outer": outer, "phase_timeout_seconds": spec["timeout_seconds"],
              "outer_timeout_seconds": spec["outer_timeout_seconds"]}
    if spec["report"] is not None:
        path = OUT / "reports" / spec["report"]
        report_raw = read_file(path)
        report = decode(report_raw)
        result["external_report"] = {"path": str(path), **pin_bytes(report_raw)}
        if spec["id"] == "source-registry-rules":
            need(report["status"] == "passed" and report["mode"] == "rules-only"
                 and report["errors"] == [] and report["phases"]["rules"]["status"] == "passed",
                 "Rules-only report did not pass")
            need(all(report["phases"][name]["status"] == "not-run"
                     and report["phases"][name]["reason"] == "rules-only mode"
                     for name in ("build", "kernel_replay", "axioms")),
                 "Rules-only phase made an unexpected native claim")
            need(report["source_commit"] == request["candidate"]["commit"]
                 and report["source_modules_sha256"] == state["source_modules_sha256"]
                 and report["registered_projects"] == plan["native_evidence"]["source_counts"]["registered_projects"]
                 and report["registered_endpoint_entries"] == plan["native_evidence"]["source_counts"]["registered_endpoints"],
                 "Rules-only exact source scope differs")
        elif spec["id"] == "physical-layout":
            need(report["schema_version"] == 1 and report["status"] == "passed"
                 and report["errors"] == []
                 and report["tracked_file_count"] == request["candidate"]["tracked_count"],
                 "Layout report did not pass for the whole candidate")
        elif spec["id"] == "references":
            need(report["errors"] == [] and report["unresolved_literal_paths"] == [],
                 "Canonical reference audit has unresolved results")
        elif spec["id"] == "catalog-payloads":
            need(report["status"] == "passed" and report["errors"] == [],
                 "Catalog payload identity audit did not pass")
    if spec["id"] == "maintenance-tests":
        directory = OUT / "maintenance"
        maintenance = decode(read_file(directory / "receipt.json"))
        need(maintenance["schema"] == "p196.final11.maintenance-and-reproduction.v1"
             and maintenance["status"] == "PASSED" and maintenance["shared_timeout_seconds"] == 600
             and maintenance["interruption"] is None and len(maintenance["commands"]) == 2,
             "Actual reproduction and complete maintenance outcomes required")
        expected_commands = [
            ("r30-help", [request["python"]["path"], "-B", "tools/parametric_verify_r30.py", "--help"]),
            ("maintenance-tests", [request["python"]["path"], "-B", "-m", "unittest", "discover",
                                   "-s", "tools", "-p", "test_*.py"])]
        for item, (name, argv) in zip(maintenance["commands"], expected_commands):
            need(item["name"] == name and item["argv"] == argv and item["cwd"] == str(ROOT)
                 and item["status"] == "PASSED" and item["returncode"] == 0
                 and item["direct_child_reaped"] is True and item["retained_streams_complete"] is True
                 and item["stdout_eof"] is True and item["stderr_eof"] is True and item["error"] is None,
                 "Required actual maintenance command failed or lost complete streams")
            for key in ("stdout", "stderr"):
                need(item[key]["path"] == str(directory / (name + "." + key)),
                     "Maintenance stream route differs")
                pinned(directory / (name + "." + key), item[key], 32 * 1024 * 1024 + 65536)
        text = read_file(directory / "maintenance-tests.stderr", limit=32 * 1024 * 1024).decode("utf-8")
        runs = re.findall(r"(?m)^Ran ([0-9]+) tests? in [0-9.]+s$", text)
        expected = require_maintenance_scope(plan, pin_bytes)
        need(runs == [str(expected["count"])] and text.rstrip().endswith("\nOK")
             and discovery["discovery"]["collected_count"] == expected["count"]
             and discovery["discovery"]["ids"] == expected["ids"],
             "Maintenance test count/status is incomplete or includes skips")
        result["test_summary"] = {"collected_count": expected["count"], "run_count": expected["count"],
                                  "ordered_ids_identity": expected["identity"],
                                  "skips": 0, "discovery_record": "interpreter-and-test-discovery.json"}
        result["reproduction_help"] = maintenance["commands"][0]
        result["maintenance_receipt"] = triple(file_pin(directory / "receipt.json"))
    elif spec["id"] == "native-composed-evidence":
        value = validate_composition(raw, native, request, plan, state)
        result["native_composition"] = {"status": value["status"], "mode": value["mode"],
                                       "baseline": value["baseline"], "extensions": value["extensions"],
                                       "coverage": value["coverage"], "identity": value["identity"],
                                       "limits": value["limits"], "single_full_current_run_claimed": True,
                                       "original_canonical_json": result["raw_log"]}
    elif spec["id"] == "lean-source-identity":
        expected_stdout = ("SOURCE IDENTITY MATCHES: "
            + str(plan["native_evidence"]["source_counts"]["mathematical_inputs"])
            + " mathematical inputs match the recorded verification manifest. This command did not run Lean.\n").encode()
        need(raw == expected_stdout,
             "Canonical Lean identity stdout differs")
    elif spec["id"] == "documentation-language":
        need(re.fullmatch(
            r"PASS: CJK check passed for [1-9][0-9]* tracked documentation and metadata files; declared frozen originals and English companions validated\.\n",
            raw.decode("utf-8")) is not None, "Language audit did not produce its complete success record")
    return result


def seed_authorization(activation):
    need(activation.get("schema") == "p196.final11.machine-runtime-binding.v1"
         and activation.get("status") == "MEASURED_NOT_INDEPENDENTLY_REVIEWED"
         and activation.get("independent_runtime_review_claimed") is False,
         "Explicit machine-runtime binding required")
    descriptor_value = activation["root_seed_authorization"]
    need(descriptor_value["sha256"] == SEED_AUTHORIZATION_SHA256,
         "Root-supplied immutable seed authorization pin differs")
    seed = decode(read_descriptor(descriptor_value))
    need(seed.get("schema") == "p196.final11.root-seed-authorization.v1"
         and seed.get("reviewer_task") == "/root"
         and seed.get("status") == "AUTHORIZED_FIXED_SEED_AND_RUNTIME_MEASUREMENT"
         and seed.get("purpose") == "FINAL11_BIND_AND_EXECUTE",
         "Genuine Root seed authorization required")
    return seed

def authority(activation, request_pin, request, review_pin, controller_pin, plan_pin, fresh=False):
    seed = seed_authorization(activation)
    a, b = seed["authority"], seed["binding"]
    fields = ["python", "git", "timeout", "expected_git_index", "expected_logical_refs"]
    need(b["controller"] == triple(controller_pin) and b["plan"] == triple(plan_pin)
         and b["source_review"] == triple(review_pin)
         and b["measured_request_fields"] == fields
         and b["invocation_timeout_seconds"] == 8600,
         "Root seed source and measured-field scope differ")
    need(b["static_request"] == {key: value for key, value in request.items() if key not in fields}
         and activation["measured_request_fields"] == {key: request[key] for key in fields}
         and activation["request"] == triple(request_pin),
         "Root static request or complete runtime measurements differ")
    binder = activation["runtime_binder"]
    need(equal_pin(binder, b["runtime_binder"]), "Approved runtime binder differs")
    descriptor(binder)
    need(type(a["executor"]) is int and a["executor"] > 0
         and a["executor"] == request["owner"] == OWNER
         and a["assembly_task"]["id"] == request["execution_task"]
             == "p196-final-physical-migration-union-assembly-20261225"
         and type(a["assembly_task"]["fence"]) is int
         and a["assembly_task"]["fence"] == request["fence"] == FENCE and FENCE > 0
         and a["transport_task"]["id"] == "p196-final-immutable-base-transport-closure-20261225"
         and type(a["transport_task"]["fence"]) is int and a["transport_task"]["fence"] > 0,
         "Actual executor and both exact current task fences must come from Root")
    need(seed["native_execution_authorized"] is False
         and seed["original_endpoint_acquisition_authorized"] is False
         and seed["canonical_mutation_authorized"] is False,
         "Seed scope authorizes only existing-source read-only gates")
    current = dt.datetime.now(dt.timezone.utc)
    issued, expires = stamp(seed["issued_at"]), stamp(seed["not_after"])
    measured = stamp(activation["measured_at"])
    need(issued <= measured <= current <= expires, "Root seed/measurement time window differs")
    if fresh:
        need((current - measured).total_seconds() <= 900
             and (expires - current).total_seconds() >= 8600,
             "Fresh same-process measurements and complete caller budget required")
    evidence = seed.get("authority_evidence")
    need(isinstance(evidence, list) and 2 <= len(evidence) <= 16,
         "Actual assembly and transport authority records required")
    for item in evidence:
        descriptor(item)


def control_bindings(request, special, source_review, activation):
    result = dict(special)
    def add(label, item):
        path = descriptor(item)
        need(label not in result, "Duplicate control binding role")
        result[label] = (path, triple(item))
    for key in ("python", "git", "timeout", "phase_runner", "maintenance_helper"):
        add(key, request[key])
    for key in NATIVE_EXTERNAL_ROLES:
        add("native-" + key, request["native"][key])
    for index, item in enumerate(source_review["evidence"]):
        add("source-review-evidence-" + str(index), item)
    seed = seed_authorization(activation)
    add("root-seed-authorization", activation["root_seed_authorization"])
    add("runtime-binder", activation["runtime_binder"])
    for index, item in enumerate(seed["authority_evidence"]):
        add("authority-evidence-" + str(index), item)
    approval = decode(read_descriptor(request["native"]["input_review"]))
    for index, item in enumerate(approval["evidence"]):
        add("native-review-evidence-" + str(index), item)
    originals = decode(read_descriptor(request["native"]["packaging_original_inputs"]))
    packaging_request = decode(read_descriptor(request["native"]["packaging_request"]))
    plan = decode(read_file(special["plan"][0], PLAN_PIN))
    roles = native_role_bindings(packaging_request, plan["native_evidence"])
    need(set(originals) == set(roles) and set(request["native"]["original_copies"]) == set(originals),
         "Original evidence inventory/copy role bound")
    total = 0
    for role, entry in sorted(originals.items()):
        relative(role)
        retained = entry["retained"]
        pin = request["native"]["original_copies"][role]
        need(equal_pin(pin, retained) and equal_pin(pin, entry["original"])
             and equal_pin(pin, roles[role]),
             "Original evidence fresh-copy pin differs")
        add("native-original-" + role, pin)
        total += pin["bytes"]
        need(total <= 512 * 1024 * 1024, "Native retained evidence bound")
    return result

def preflight(args):
    global ROOT, ENV, OWNER, FENCE, SEED_AUTHORIZATION_SHA256
    SEED_AUTHORIZATION_SHA256 = args.seed_authorization_sha256
    controller = absolute(Path(__file__).absolute())
    controller_pin = file_pin(controller)
    need(controller_pin["sha256"] == args.controller_sha256, "Current controller hash differs")
    plan_path, request_path = absolute(args.plan), absolute(args.request)
    plan_raw = read_file(plan_path, PLAN_PIN)
    plan = decode(plan_raw)
    require_maintenance_scope(plan, pin_bytes)
    request_raw = read_file(request_path)
    request_pin = pin_bytes(request_raw)
    need(request_pin["sha256"] == args.request_sha256, "Bound request hash differs")
    request = decode(request_raw)
    no_nulls(request)
    need(request.get("schema") == "p196.final11.current-root-request.v2"
         and request.get("action") == "CHECK_UNCHANGED_CANDIDATE_ELEVEN_GATES"
         and type(request.get("owner")) is int and request["owner"] > 0
         and type(request.get("fence")) is int and request["fence"] > 0
         and request.get("execution_task") == "p196-final-physical-migration-union-assembly-20261225",
         "New current Root request required")
    OWNER, FENCE = request["owner"], request["fence"]
    required = {"schema", "action", "owner", "fence", "execution_task", "operation_id", "candidate", "repository",
                "evidence_directory", "python", "git", "timeout", "phase_runner",
                "expected_git_index", "expected_logical_refs", "canonical_records", "native",
                "minimum_caller_remaining_seconds", "maintenance_helper"}
    need(set(request) == required, "Unexpected request fields")
    need(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", request["operation_id"]) is not None,
         "Simple unique operation ID required")
    candidate = request["candidate"]
    need(set(candidate) == {"commit", "tree", "tracked_count"}
         and all(re.fullmatch(r"[0-9a-f]{40}", candidate[key]) for key in ("commit", "tree"))
         and type(candidate["tracked_count"]) is int and 0 < candidate["tracked_count"] <= MAX_PATHS,
         "Exact immutable candidate identity required")
    need(request["minimum_caller_remaining_seconds"] >= 8600, "Caller budget is incomplete")
    ROOT = absolute(request["repository"], directory=True)
    need(ROOT != Path(ROOT.anchor) and ROOT.stat().st_uid == os.getuid(), "Owned checkout required")
    absolute(ROOT / ".git", directory=True)
    for path in (controller, plan_path, request_path):
        outside(path)
    for key in ("python", "git", "timeout", "phase_runner", "maintenance_helper"):
        descriptor(request[key])
    validate_json_pin(request["expected_git_index"])
    validate_json_pin(request["expected_logical_refs"])
    need(equal_pin(request["phase_runner"], plan["phase_runner"]), "Canonical phase runner changed")
    need(equal_pin(request["maintenance_helper"], plan["maintenance"]["helper"]), "Reviewed maintenance helper changed")
    need(Path(sys.executable).resolve() == Path(request["python"]["path"])
         and sys.flags.dont_write_bytecode == 1 and sys.flags.optimize == 0
         and sys.flags.isolated == 1, "Bound isolated, unoptimized, bytecode-free controller required")
    need(all(os.access(request[key]["path"], os.X_OK) for key in ("python", "git", "timeout")),
         "Bound runtime executable is not executable")
    output = Path(request["evidence_directory"])
    need(output.is_absolute() and output.name == request["operation_id"],
         "Fresh output must use the exact unique operation ID")
    parent = absolute(output.parent, directory=True)
    outside(output)
    need(parent.stat().st_uid == os.getuid() and stat.S_IMODE(parent.stat().st_mode) == 0o700
         and not output.exists() and not output.is_symlink(), "Fresh private output slot required")
    review_path, activation_path = absolute(args.source_review), absolute(args.activation)
    outside(review_path)
    outside(activation_path)
    review_raw, activation_raw = read_file(review_path), read_file(activation_path)
    review_pin, activation_pin = pin_bytes(review_raw), pin_bytes(activation_raw)
    need(review_pin["sha256"] == args.source_review_sha256
         and activation_pin["sha256"] == args.activation_sha256, "Approval/activation pin differs")
    review, activation = decode(review_raw), decode(activation_raw)
    subject = {"controller": triple(controller_pin), "plan": PLAN_PIN,
               "phase_runner": plan["phase_runner"], "canonical_gate_sources": plan["canonical_gate_sources"],
               "maintenance_helper": plan["maintenance"]["helper"]}
    need(review.get("schema") == "p196.final11.source-control-review.v1"
         and review.get("status") == "PASS" and review.get("purpose") == "SOURCE_CONTROL"
         and review.get("reviewer_task") == "/root" and review.get("binding") == subject
         and review.get("actual_complete_source_read") is True
         and review.get("actual_execution_accepted") is False,
         "Exact independent Root source review required")
    need(isinstance(review.get("evidence"), list) and 0 < len(review["evidence"]) <= 32,
         "Independent source evidence is incomplete")
    authority(activation, request_pin, request, review_pin, controller_pin, PLAN_PIN, fresh=True)
    ENV = dict(os.environ)
    for key in plan["environment"]["unset"]:
        ENV.pop(key, None)
    for key in list(ENV):
        if key.startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_")):
            ENV.pop(key)
    ENV.update(plan["environment"]["set"])
    ENV["PATH"] = str(Path(request["python"]["path"]).parent) + os.pathsep + ENV.get("PATH", os.defpath)
    ENV["P196_SEROTINE11_FIXTURE_ROOT"] = str(ROOT)
    for module in ("argparse", "contextlib", "datetime", "hashlib", "json", "os", "pathlib",
                   "re", "shutil", "signal", "stat", "subprocess", "sys", "tarfile", "time", "unittest", "selectors"):
        for folder in (ROOT, ROOT / "tools", controller.parent, Path(request["phase_runner"]["path"]).parent):
            for name in (module, module + ".py"):
                suspect = folder / name
                need(not suspect.exists() and not suspect.is_symlink(), "Standard-library shadow rejected")
    special = {
        "controller": (controller, triple(controller_pin)), "plan": (plan_path, PLAN_PIN),
        "request": (request_path, request_pin), "source-review": (review_path, review_pin),
        "activation": (activation_path, activation_pin)}
    controls = control_bindings(request, special, review, activation)
    runtime = {"pid": os.getpid(), "uid": os.getuid(), "gid": os.getgid(),
               "python": {"path": request["python"]["path"], **triple(file_pin(Path(request["python"]["path"])))},
               "repository": {"path": str(ROOT), "device": ROOT.stat().st_dev, "inode": ROOT.stat().st_ino},
               "evidence_parent": {"path": str(parent), "device": parent.stat().st_dev,
                                   "inode": parent.stat().st_ino, "mode": stat.S_IMODE(parent.stat().st_mode)},
               "operation_id": request["operation_id"], "executor": OWNER, "fence": FENCE,
               "safe_environment": {key: ENV[key] for key in plan["environment"]["set"]},
               "root_seed_authorization": activation["root_seed_authorization"],
               "machine_runtime_binding": activation_pin,
               "runtime_measurements_independently_reviewed": False,
               "fixture_root": ENV["P196_SEROTINE11_FIXTURE_ROOT"],
               "inherited_environment_dumped": False, "online_lease_refresh_claimed": False}
    return {"plan": plan, "request": request, "request_pin": request_pin,
            "controller_pin": triple(controller_pin), "review_pin": review_pin,
            "activation_pin": activation_pin, "review": review, "activation": activation,
            "controls": controls, "output": output, "runtime": runtime}


def main():
    global OUT
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("plan", "request", "controller-sha256", "request-sha256",
                 "source-review", "source-review-sha256", "activation", "activation-sha256",
                 "seed-authorization-sha256"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    for name in ("controller_sha256", "request_sha256", "source_review_sha256", "activation_sha256",
                 "seed_authorization_sha256"):
        need(re.fullmatch(r"[0-9a-f]{64}", getattr(args, name)), "Explicit original pin required")
    for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(signum, interrupted)
    started = time.monotonic()
    with bounded(300, "Complete preflight deadline"):
        context = preflight(args)
    preflight_elapsed = time.monotonic() - started
    request, plan = context["request"], context["plan"]
    context["output"].mkdir(mode=0o700)
    OUT = absolute(context["output"], directory=True)
    need(OUT.stat().st_uid == os.getuid() and stat.S_IMODE(OUT.stat().st_mode) == 0o700,
         "Fresh evidence directory is not private and owned")
    for folder in ("guards", "outer", "phases", "reports", "inputs"):
        (OUT / folder).mkdir(mode=0o700)
    for label in ("controller", "plan", "request", "source-review", "activation"):
        path, pin = context["controls"][label]
        suffix = ".py" if label == "controller" else ".json"
        write_new(OUT / "inputs" / (label + suffix), read_file(path, pin))
    write_json(OUT / "runtime-observation.json", context["runtime"], initial=True)
    receipt_path = OUT / "execution-receipt.json"
    receipt = {"schema": "p196.final11.current-root-execution-receipt.v2",
               "status": "RUNNING_NOT_ACCEPTED", "started_at": now(),
               "candidate": request["candidate"], "controller": context["controller_pin"],
               "plan": PLAN_PIN, "request": context["request_pin"],
               "source_review": context["review_pin"], "activation": context["activation_pin"],
               "operation_id": request["operation_id"], "executor": OWNER, "fence": FENCE,
               "phase_count_required": 11, "phases": [], "phase_attempts": [], "phase_budget_seconds": 6300,
               "outer_budget_seconds": 6630, "minimum_caller_remaining_seconds": 8600,
               "guards": {"before": None, "after": None, "complete_equal": False},
               "maintenance_collected_count": None, "maintenance_run_count": None,
               "maintenance_ordered_ids": None,
               "canonical_composition": None, "native_invocations_by_executor": 0,
               "original_endpoint_calls": 0, "canonical_writes_by_executor": 0,
               "ref_updates": 0, "rendering": 0, "publication": 0,
               "single_full_current_run_claimed": False,
               "outer_returncode": None, "independent_actual_result_acceptance": None,
               "acceptance_requires_original_outer_exit_zero": True,
               "acceptance_requires_independent_result_review": True}
    write_json(receipt_path, receipt, initial=True)
    before, caught, completed = None, None, False
    try:
        before = guard("before", request, plan, context["controls"])
        receipt["guards"]["before"] = {
            "path": str(OUT / "guards/before/state.json"),
            **triple(file_pin(OUT / "guards/before/state.json"))}
        write_json(receipt_path, receipt)
        need(preflight_elapsed < 300, "Preflight budget exhausted")
        with bounded(300 - preflight_elapsed, "Remaining native-input preflight deadline"):
            native = native_inputs(request, plan, before)
        receipt["admitted_fresh_full_input"] = {"run_id": native["full"]["run_id"],
            "source": native["package_source"], "source_counts": native["source_counts"],
            "inherited_replay_credit": 0, "Final11_native_execution": False}
        discovery = probes(request, plan)
        receipt["maintenance_collected_count"] = discovery["discovery"]["collected_count"]
        receipt["maintenance_ordered_ids"] = pin_bytes(encoded(discovery["discovery"]["ids"]))
        write_json(receipt_path, receipt)
        validation_seconds = 0.0
        for spec in plan["phases"]:
            authority(context["activation"], context["request_pin"], request,
                      context["review_pin"], context["controller_pin"], PLAN_PIN)
            need(time.monotonic() - started < 8020, "Controller work budget exhausted")
            check_started = time.monotonic()
            with bounded(max(0.001, 120 - validation_seconds), "Control source recheck deadline"):
                control_files({key: value for key, value in context["controls"].items()
                               if key in ("controller", "plan", "request", "source-review", "activation",
                                          "python", "git", "timeout", "phase_runner")})
            validation_seconds += time.monotonic() - check_started
            receipt["phase_attempts"].append({"order": spec["order"], "phase": spec["id"],
                "scheduled_argv": expand_argv(spec, request),
                "actual_process_start_and_exit": str(OUT / "outer" / ("gate-" + spec["id"] + ".outcome.json")),
                "scheduled_entry_is_not_an_execution_claim": True})
            write_json(receipt_path, receipt)
            phase = phase_run(spec, request, native, plan, before, discovery, 120 - validation_seconds)
            validation_seconds += phase["validation_elapsed_seconds"]
            need(validation_seconds <= 120, "Cumulative phase-result validation budget exhausted")
            receipt["phases"].append(phase)
            if spec["id"] == "maintenance-tests":
                receipt["maintenance_run_count"] = phase["test_summary"]["run_count"]
            if spec["id"] == "native-composed-evidence":
                receipt["canonical_composition"] = phase["native_composition"]
            write_json(receipt_path, receipt)
        need(len(receipt["phases"]) == 11 and receipt["canonical_composition"]["mode"] == "full-evidence",
             "All eleven original canonical phases are required")
        completed = True
    except BaseException as error:
        caught = error
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        try:
            after = guard("after", request, plan, context["controls"])
            receipt["guards"]["after"] = {
                "path": str(OUT / "guards/after/state.json"),
                **triple(file_pin(OUT / "guards/after/state.json"))}
            need(before is not None and after == before,
                 "Full tracked bytes/modes/index/refs/control census changed or is incomplete")
            receipt["guards"]["complete_equal"] = True
        except BaseException as guard_error:
            receipt["after_guard_failure"] = {"type": type(guard_error).__name__, "message": str(guard_error)}
            if caught is None:
                caught = guard_error
        try:
            with bounded(120, "Final receipt and complete evidence retention deadline"):
                authority(context["activation"], context["request_pin"], request,
                          context["review_pin"], context["controller_pin"], PLAN_PIN)
                control_files(context["controls"])
                for phase in receipt["phases"]:
                    for key in ("runner_receipt", "raw_log", "external_report"):
                        if key in phase:
                            item = phase[key]
                            pinned(Path(item["path"]), item)
                    for key in ("stdout", "stderr"):
                        pinned(Path(phase["outer"][key]), phase["outer"][key + "_identity"])
                if completed:
                    alias = shutil.which("python3", path=ENV["PATH"])
                    need(alias == discovery["path_python3"]
                         and str(Path(alias).resolve(strict=True)) == discovery["path_python3_resolved"],
                         "PATH interpreter changed during gates")
                inventory = []
                for folder, dirs, names in os.walk(OUT, followlinks=False):
                    for name in dirs:
                        absolute(Path(folder) / name, directory=True)
                    for name in sorted(names):
                        path = Path(folder) / name
                        if path == receipt_path:
                            continue
                        need(len(inventory) < 256, "Finite evidence inventory bound")
                        inventory.append({"path": path.relative_to(OUT).as_posix(), **file_pin(path)})
                write_json(OUT / "evidence-inventory.json", {
                    "schema": "p196.final11.complete-external-evidence-inventory.v1",
                    "files": sorted(inventory, key=lambda item: item["path"]),
                    "execution_receipt_excluded_to_avoid_self_reference": True,
                    "inventory_itself_excluded_to_avoid_self_reference": True}, initial=True)
                receipt["evidence_inventory"] = {
                    "path": str(OUT / "evidence-inventory.json"),
                    **triple(file_pin(OUT / "evidence-inventory.json"))}
        except BaseException as final_error:
            receipt["finalization_failure"] = {"type": type(final_error).__name__, "message": str(final_error)}
            if caught is None:
                caught = final_error
        receipt["status"] = ("PASSED_ELEVEN_CANONICAL_GATES_CURRENT_FULL_EVIDENCE_ONLY"
                             if completed and caught is None and receipt["guards"]["complete_equal"]
                             else "FAILED_NOT_ACCEPTED")
        receipt["single_full_current_run_claimed"] = (
            receipt["status"] == "PASSED_ELEVEN_CANONICAL_GATES_CURRENT_FULL_EVIDENCE_ONLY"
            and receipt["canonical_composition"]["single_full_current_run_claimed"] is True)
        receipt["finished_at"] = now()
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["all_originals_and_partial_outputs_retained"] = True
        receipt["automatic_retry"] = False
        receipt["automatic_rollback"] = False
        write_json(receipt_path, receipt)
    print(json.dumps({"status": receipt["status"], "execution_receipt": str(receipt_path),
                      **triple(file_pin(receipt_path)), "outer_returncode": None}, sort_keys=True))
    return 0 if receipt["status"] == "PASSED_ELEVEN_CANONICAL_GATES_CURRENT_FULL_EVIDENCE_ONLY" else 1

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except SystemExit:
        raise
    except BaseException as error:
        print(json.dumps({"status": "FAILED_NOT_ACCEPTED",
                          "type": type(error).__name__, "message": str(error),
                          "originals_retained_if_output_was_created": True,
                          "automatic_retry": False}, sort_keys=True), file=sys.stderr)
        raise SystemExit(1)
