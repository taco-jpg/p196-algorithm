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

PLAN_PIN = {"bytes":45712,"sha256":"9ffd433738fada31fb751e355091267ddf9164378d51751820aca0e513e6f244","git_blob":"41f030a460d2db1d966dbfb721a9d0c8fdb545ce"}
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
            need(len(tools) == len(found_tools) == 92 and found_tools == set(tools),
                 "Complete92 Python tool universe differs")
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
            need(len(mathmap) == 7913 and len(modules) == 7253, "Current native source census differs")
            canonical = request["canonical_records"]
            need(set(canonical) == {"lean_ci_verification.json", "lean_input_manifest.json",
                                    "current_composition_validation.json"},
                 "Exact composed canonical3 required")
            for name, expected in canonical.items():
                path = "docs/audit/" + name
                need(equal_pin(census[path], expected), "Canonical evidence file differs")
            manifest = decode(read_file(ROOT / "docs/audit/lean_input_manifest.json"))
            need(manifest["schema"] == 4 and manifest["verification_mode"] == "composed"
                 and manifest["input_count"] == 7913 and manifest["input_git_blob_sha1"] == mathmap
                 and manifest["single_full_ci_run_claimed"] is False,
                 "Canonical input manifest is not the exact composed7913 map")
            need([str(x) for x in manifest["verified_ci_runs"]]
                 == [str(request["native"]["full"]["run_id"]), str(request["native"]["extension"]["run_id"])]
                 and manifest["verified_source_commits"] == [
                     plan["native_evidence"]["baseline_commit"],
                     plan["native_evidence"]["extension"]["candidate"]["commit"]],
                 "Canonical manifest original scopes differ")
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

def native_role_bindings(packaging_request, expected):
    need(packaging_request.get("schema") == "p196.native-evidence-packaging.request.v1"
         and set(packaging_request) == {"schema", "binding", "source_review", "input_review"},
         "Complete reviewed packaging request required")
    b = packaging_request["binding"]
    need(b.get("action") == "PACKAGE_ADMITTED_FRESH_B1E_FULL_AND_BOUND_ORDERED_EXTENSION"
         and b.get("scope") == "FRESH_ISOLATED_CANDIDATE_ONLY"
         and triple(b["helper_source"]) == expected["packager_source_reference"],
         "Reviewed whole-current packager source differs")
    full, extension = b["full"], b["extension"]
    need(full["source_commit"] == expected["baseline_commit"]
         and full["source_tree"] == expected["baseline_tree"]
         and full["producer_manifest"] == expected["full_producer_manifest"]
         and full["producer_contract"] == expected["full_producer_contract"]
         and extension["source_commit"] == expected["extension"]["candidate"]["commit"]
         and extension["source_tree"] == expected["extension"]["candidate"]["tree"]
         and extension["producer_manifest"] == expected["extension"]["producer_manifest"]
         and triple(extension["producer_contract"]) == expected["extension"]["producer_contract"]
         and triple(extension["selection"]) == expected["extension"]["selection"]
         and triple(extension["target_manifest"]) == expected["extension"]["target_manifest"],
         "Fresh FULL and exact env-r3 extension selectors differ")
    for item, mode in ((full, "full"), (extension, "changed")):
        ci = item["ci"]
        need(type(item["run_id"]) is int and item["run_id"] > 0
             and item["attempt"] == ci["attempt"] == 1
             and ci["run_id"] == item["run_id"] and ci["mode"] == mode
             and ci["conclusion"] == ci["job_conclusion"] == "success",
             "Genuine successful first-attempt provider selectors required")
    need(full["run_id"] != extension["run_id"], "Distinct original verification runs required")
    required_full = set(expected["full_original_roles"])
    optional_full = expected["full_optional_original_role"]
    need(set(full["original_evidence"]) in (required_full, required_full | {optional_full}),
         "Complete57 required FULL originals and only the census-bound optional ledger required")
    ledger_role_count = int(optional_full in full["original_evidence"])
    eroles = extension["original_evidence"]
    fixed = set(expected["extension"]["artifact_roles"]) | {
        "controller/" + name for name in expected["extension"]["controller_roles"]
    } | {"provider-run", "provider-job", "original-zip", "member-manifest"}
    runtime = sorted(set(eroles) - fixed)
    need(1 <= len(runtime) <= 64 and runtime == [
        "runtime/runtime-command-" + str(i).zfill(3) + ".log" for i in range(1, len(runtime)+1)
    ] and set(eroles) == fixed | set(runtime),
         "Complete45 fixed extension originals and bounded original runtime logs required")
    result = {
        "source-review.json": triple(packaging_request["source_review"]),
        "input-review.json": triple(packaging_request["input_review"]),
        "authority.json": triple(b["authority"]["evidence"]),
        "helper.py": triple(b["helper_source"]),
        "full-original-report.json": triple(full["report"]),
        "full-original-source-binding.json": triple(full["source_binding"]),
        "full-independent-acceptance.json": triple(full["independent_acceptance"]),
        "extension-original-report.json": triple(extension["report"]),
    }
    for path, desc in b["consumers"].items():
        name = path.rsplit("/", 1)[-1]
        need(name not in result, "Duplicate original consumer role")
        result[name] = triple(desc)
    need(set(b["consumers"]) == {"tools/check_composed_evidence.py",
         "tools/check_lean_evidence.py", "tools/registry_fragments.py"},
         "Exact canonical packaging consumers required")
    for name in ("selection", "source_binding", "producer_contract",
                 "target_manifest", "independent_acceptance"):
        result["extension-" + name + ".json"] = triple(extension[name])
    for label, item in (("full", full), ("extension", extension)):
        for index, role in enumerate(sorted(item["original_evidence"])):
            result[label + "-original-" + str(index).zfill(2) + ".bin"] = triple(item["original_evidence"][role])
    need(len(result) == 118 + len(runtime) + ledger_role_count,
         "Complete original alias census differs")
    return result

def native_inputs(request, plan, state):
    native, expected = request["native"], plan["native_evidence"]
    required = {"baseline_archive", "baseline_members", "full", "extension", "original_copies"} | set(NATIVE_EXTERNAL_ROLES)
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
    for label in ("full", "extension"):
        item, summary = b[label], native[label]
        need(set(summary) == {"run_id", "report", "source_binding", "independent_acceptance"}
             and summary == {"run_id": item["run_id"], "report": triple(item["report"]),
                 "source_binding": triple(item["source_binding"]),
                 "independent_acceptance": triple(item["independent_acceptance"])},
             "Bound original run/report/acceptance summary differs")
        provider_run, provider_job = record(label, "provider-run"), record(label, "provider-job")
        ci = item["ci"]
        need(provider_run["id"] == ci["run_id"] and provider_run["run_attempt"] == 1
             and provider_run["head_sha"] == ci["controller_commit"]
             and provider_run["status"] == "completed" and provider_run["conclusion"] == "success"
             and provider_job["id"] == ci["job_id"] and provider_job["run_id"] == ci["run_id"]
             and provider_job["head_sha"] == ci["controller_commit"]
             and provider_job["status"] == "completed" and provider_job["conclusion"] == "success",
             "Complete original successful provider metadata differs")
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
    full = decode(members_raw["active_ci_report.json"])
    source_binding = original_json("full-original-source-binding.json")
    base_state = source_binding["source"]
    base_map = base_state["mathematical_inputs"]
    need(source_binding["candidate_commit"] == expected["baseline_commit"]
         and source_binding["candidate_tree"] == expected["baseline_tree"]
         and source_binding["runtime_contract"]["compiler_policy"] == expected["compiler_policy"]
         and len(base_map) == 7907 and len(base_state["native_inputs"]) == 7911
         and set(base_state["native_inputs"]) == set(base_map) | {
             ".gitattributes", "tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py"},
         "Exact FULL mathematical/native domains differ")
    changes = {row["path"]: row for row in expected["extension"]["mathematical_additions"]}
    need(not set(changes) & set(base_map) and len(changes) == 6
         and state["mathematical_input_git_blob_sha1"] == {
             **base_map, **{name: row["git_blob"] for name, row in changes.items()}},
         "Unchanged FULL plus exact six mathematical additions required")
    for name, row in base_state["native_inputs"].items():
        current = state["tracked"][name]
        need(current["mode"] == row["mode"] and current["git_blob"] == row["blob"]
             and current["sha256"] == row["sha256"] and current["bytes"] == row["bytes"],
             "Original FULL native input changed")
    for name, row in changes.items():
        need(equal_pin(row, state["tracked"][name]) and row["mode"] == state["tracked"][name]["mode"],
             "Exact selected new input differs")
    need(full.get("status") == "passed" and full.get("errors") == []
         and full["mode"] == "full" and full["source_commit"] == expected["baseline_commit"]
         and full["source_modules_sha256"] == base_state["source_modules_sha256"]
         and len(full["source_modules_sha256"]) == 7250
         and full["requested_build_modules"] == sorted(full["source_modules_sha256"])
         and full["registered_projects"] == 653 and full["registered_endpoint_entries"] == 13258,
         "Complete original fresh FULL report scope differs")
    after_full = record("full", "final-full-gate.json")
    need(after_full["status"] == "passed-final-integrated-full-verification"
         and after_full["candidate_commit"] == expected["baseline_commit"]
         and after_full["candidate_tree"] == expected["baseline_tree"]
         and after_full["fresh_official_kernel_replays"] == 7250
         and after_full["accepted_unchanged_replays"] == 0
         and after_full["compiler_policy"] == expected["compiler_policy"]
         and after_full["raw_report_modified"] is False, "Original fresh FULL final gate differs")
    for member in ("lean_ci_verification.json", "lean_input_manifest.json"):
        derived = decode(members_raw[member])
        derivation = derived["packaging_derivation"]
        need(derived["schema"] == 4 and derived["status"] == "passed"
             and derivation["classification"] == "DERIVED_PACKAGING_METADATA_FROM_ADMITTED_ORIGINALS"
             and derivation["original_program_receipt_claimed"] is False
             and derivation["original_report"] == native["full"]["report"]
             and derivation["original_source_binding"] == native["full"]["source_binding"]
             and derivation["compiler_policy"] == expected["compiler_policy"]
             and derivation["fresh_official_kernel_replays"] == 7250
             and derivation["accepted_unchanged_replays"] == 0
             and derivation["historical_0103_or_delta_acceptance_transferred"] is False,
             "Baseline derived metadata relabels an original or historical acceptance")
    base_manifest = decode(members_raw["lean_input_manifest.json"])
    need(base_manifest["input_git_blob_sha1"] == base_map and base_manifest["input_count"] == 7907,
         "Derived baseline input map differs from original source")
    later_raw = original("extension-original-report.json")
    need(read_file(ROOT / expected["extension_path"], native["extension"]["report"]) == later_raw,
         "Installed extension is not the unchanged complete original")
    later = decode(later_raw)
    before, after = record("extension", "delta-source-before.json"), record("extension", "delta-source-after.json")
    need(before["schema"] == after["schema"] == "p196.migrated-native-delta.check.v1"
         and before["action"] == "before" and after["action"] == "after"
         and before["status"] == "source-and-runtime-passed" and after["status"] == "changed-native-passed"
         and before["candidate"] == after["candidate"] == expected["extension"]["candidate"]
         and before["base"] == after["base"] == expected["extension"]["base"]
         and before["source"] == after["source"] and before["runtime"] == after["runtime"]
         and before["approval"] == after["approval"] and before["binding"] == after["binding"]
         and after["report"] == native["extension"]["report"] and after["phases"] == later["phases"]
         and after["full_union_acceptance"] is False and after["base_modules_accepted_by_this_run"] == 0
         and after["composition_required"] is True and after["independent_native_acceptance"] is None,
         "Original separately verified extension source/runtime boundary differs")
    need(later["status"] == "passed" and later["errors"] == [] and later["mode"] == "changed"
         and later["source_commit"] == expected["extension"]["candidate"]["commit"]
         and later["base"] == expected["baseline_commit"]
         and later["source_modules_sha256"] == state["source_modules_sha256"]
         and later["requested_build_modules"] == expected["extension"]["modules"]
         and later["requested_audit_projects"] == expected["extension"]["projects"]
         and later["registered_projects"] == 656 and later["registered_endpoint_entries"] == 13267
         and after["source"]["input_git_blob_sha1"] == state["mathematical_input_git_blob_sha1"],
         "Original extension report or complete current mathematical source differs")
    full_runtime = record("full", "runtime/runtime-preparation.json")
    later_runtime = record("extension", "runtime/runtime-preparation.json")
    def runtime_key(value):
        need(value["status"] == "tools-prepared" and value["compiler_policy"] == expected["compiler_policy"]
             and value["lean"]["compiler_policy"] == expected["compiler_policy"], "Compiler policy differs")
        return {"lean": {k: value["lean"]["native"][k] for k in ("bytes", "sha256")},
                "checker": {k: value["checker_native"][k] for k in ("bytes", "sha256")},
                "lean_commit": value["lean_commit"], "checker_commit": value["checker_commit"],
                "toolchain": value["toolchain"], "version": value["lean"]["version"]}
    need(runtime_key(full_runtime) == runtime_key(later_runtime), "Official original runtimes differ")
    commands = later_runtime["commands"]
    need(1 <= len(commands) <= 64, "Runtime command bound")
    for index, command in enumerate(commands, 1):
        role = "runtime/runtime-command-" + str(index).zfill(3) + ".log"
        body = evidence("extension", role)
        need(command["log"] == role.split("/")[-1] and command["status"] == "passed"
             and command["returncode"] == 0 and command["log_bytes"] == len(body)
             and command["log_sha256"] == pin_bytes(body)["sha256"], "Original runtime command log differs")
    package = decode(read_descriptor(native["packaging_execution"]))
    need(package["schema"] == "p196.native-evidence-packaging.execution-receipt.v1"
         and package["status"] == "PACKAGED_AND_CANONICALLY_VALIDATED"
         and package["source_and_git_guards_passed"] is True
         and package["native_invocations"] == package["original_endpoint_calls"]
             == package["index_writes"] == package["ref_writes"] == 0
         and package["historical_0103_or_delta_acceptance_transferred"] is False
         and package["single_full_current_run_claimed"] is False and package["outer_returncode"] is None
         and package["acceptance_requires_actual_outer_exit_zero"] is True,
         "Actual successful read-only packager receipt required")
    need(package["source"] == {"commit": b["candidate_commit"], "tree": b["candidate_tree"]}
         and equal_pin(package["baseline_archive"], native["baseline_archive"])
         and package["original_full_report"] == native["full"]["report"]
         and package["original_full_source_binding"] == native["full"]["source_binding"]
         and package["ordered_original_delta_reports"] == [native["extension"]["report"]]
         and package["full_admission"] == input_review["admitted_full"]
         and [package["extension_admission"]] == input_review["admitted_extensions"],
         "Actual package is not bound to the genuine original admissions")
    need(package["full_admission"]["fresh_official_replays"] == 7250
         and package["full_admission"]["accepted_unchanged_replays"] == 0
         and package["extension_admission"]["fresh_official_replays"] == 3
         and package["extension_admission"]["accepted_unchanged_replays"] == 0
         and package["extension_admission"]["literal_full_type_audits"] == 3
         and package["extension_admission"]["audited_endpoints"] == 9,
         "Actual fresh replay/literal audit scope differs")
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
         and projected["coverage"]["active_modules"] == 7250
         and projected["coverage"]["mathematical_inputs"] == 7907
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
         and approval.get("extension_run_id") == b["extension"]["run_id"]
         and approval.get("original_full_accepted") is True and approval.get("original_extension_accepted") is True
         and approval.get("actual_packager_outer_exit_code") == 0
         and approval.get("actual_packager_phase_exit_code") == 0
         and approval.get("actual_server_output_export_accepted") is True,
         "Exact genuine Root final native INPUT and successful server export required")
    need(isinstance(approval.get("evidence"), list) and 0 < len(approval["evidence"]) <= 32,
         "Independent actual INPUT evidence required")
    for item in approval["evidence"]:
        descriptor(item)
    result = {"baseline_archive": triple(archive_pin), "baseline_members": native["baseline_members"],
              "full": native["full"], "extension": native["extension"], "original_files": original_files,
              "package_source": package["source"], "package_isolated_result_tree": package["isolated_result_tree"],
              "selected_new_modules": expected["extension"]["modules"],
              "selected_new_projects": expected["extension"]["projects"],
              "independent_input_review": native["input_review"], "current_record_identities": request["canonical_records"],
              "original_producer_phase_policy_and_literal_checks": "Rechecked by the exact independently reviewed packager and admitted by genuine Root INPUT; all original bytes are separately bound here.",
              "single_full_current_run_claimed": False}
    write_json(OUT / "native-inputs.json", result, initial=True)
    return result

def validate_composition(raw, native, request, plan, state):
    value = decode(raw)
    expected = plan["native_evidence"]
    later = decode(read_file(Path(native["original_files"]["extension-original-report.json"]["path"])))
    need(value.get("schema") == 2 and value.get("status") == "passed"
         and value.get("mode") == "composed" and value.get("errors") == [],
         "Canonical whole-current composition did not pass")
    need(value["input_git_blob_sha1"] == state["mathematical_input_git_blob_sha1"]
         and value["identity"]["input_fingerprint_sha256"]
             == fingerprint(state["mathematical_input_git_blob_sha1"]),
         "Complete canonical input correspondence differs")
    base = value["baseline"]
    need(base["audited_commit"] == base["source_commit"] == expected["baseline_commit"]
         and base["mode"] == base["ci"]["mode"] == "full"
         and base["ci"]["run_id"] == native["full"]["run_id"]
         and base["ci"]["conclusion"] == "success"
         and base["archive_sha256"] == native["baseline_archive"]["sha256"]
         and base["report_sha256"] == native["full"]["report"]["sha256"]
         and "postprocessing_recovery" not in base, "Canonical fresh FULL provenance differs")
    cohort = {
        "source_commit": expected["extension"]["candidate"]["commit"], "base": expected["baseline_commit"],
        "mode": "changed", "report_path": expected["extension_path"],
        "report_sha256": native["extension"]["report"]["sha256"],
        "selected_modules": 3, "audited_projects": 3, "endpoint_entries": 9,
        "accepted_unchanged_replay_keys": 0, "fresh_replays": 3,
        "new_modules": expected["extension"]["modules"], "overlap_modules": [],
        "new_or_changed_contracts": expected["extension"]["projects"],
        "source_tree_sha256": later["source_tree_sha256"], "registry_sha256": later["registry_sha256"],
        "base_context": {"kind": "exact-previous-source",
                         "source_commit": expected["baseline_commit"], "base_commit": expected["baseline_commit"]}}
    need(value["extensions"] == [cohort] and value.get("extension") == cohort,
         "Exactly one separately accepted current three-module cohort required")
    counts = {"active_modules": 7253, "mathematical_inputs": 7913,
              "registered_projects": 656, "endpoint_entries": 13267,
              "unchanged_baseline_modules": 7250, "new_modules": expected["extension"]["modules"],
              "extension_overlap_modules": [], "changed_registry_projects": expected["extension"]["projects"],
              "checked_extension_modules": 3, "extension_audited_projects": 3,
              "extension_audited_endpoint_entries": 9, "baseline_only_projects": 653,
              "baseline_only_endpoint_entries": 13258}
    need(value["coverage"] == counts
         and value["identity"]["source_tree_sha256"] == later["source_tree_sha256"]
         and value["identity"]["registry_sha256"] == later["registry_sha256"],
         "Exact full7250 plus new3 composed coverage differs")
    installed = read_file(ROOT / "docs/audit/current_composition_validation.json",
                          request["canonical_records"]["current_composition_validation.json"])
    need(decode(installed) == value, "Canonical composition differs from packaged complete result")
    receipt = decode(read_file(ROOT / "docs/audit/lean_ci_verification.json"))
    manifest = decode(read_file(ROOT / "docs/audit/lean_input_manifest.json"))
    need(receipt["schema"] == manifest["schema"] == 4
         and receipt["status"] == manifest["status"] == "passed"
         and receipt["evidence_type"] == "fresh-full-baseline-plus-ordered-exact-source-bound-changed-gates"
         and receipt["ci"]["mode"] == manifest["verification_mode"] == "composed"
         and receipt["ci"]["single_full_ci_run_claimed"] is False
         and manifest["single_full_ci_run_claimed"] is False
         and receipt["native_executed_by_packager"] is False
         and receipt["canonical_result_preserved_whole"] is True and receipt["derived_metadata"] is True
         and receipt["historical_0103_or_delta_acceptance_transferred"] is False,
         "Current metadata relabels an original or historical verification")
    runs = receipt["ci"]["source_runs"]
    need(len(runs) == 2 and [x["run_id"] for x in runs]
         == [native["full"]["run_id"], native["extension"]["run_id"]]
         and [x["mode"] for x in runs] == ["full", "changed"]
         and [x["source_commit"] for x in runs]
         == [expected["baseline_commit"], expected["extension"]["candidate"]["commit"]]
         and [x["source_tree"] for x in runs]
         == [expected["baseline_tree"], expected["extension"]["candidate"]["tree"]]
         and runs[1]["base"] == expected["baseline_commit"],
         "Current original source-run provenance differs")
    for item, original, fresh in zip(runs, (native["full"], native["extension"]), (7250, 3)):
        need(item["original_report"] == original["report"]
             and item["independent_acceptance"] == original["independent_acceptance"]
             and item["compiler_policy"] == expected["compiler_policy"]
             and item["fresh_official_replays"] == fresh and item["accepted_unchanged_replays"] == 0,
             "Current original acceptance or compiler-policy correspondence differs")
    for name in ("baseline", "extensions", "coverage", "limits"):
        need(receipt[name] == value[name], "Current canonical field differs: " + name)
    need(all(receipt["identity"][key] == item for key, item in value["identity"].items())
         and receipt["compiler_policy"] == expected["compiler_policy"]
         and receipt["audited_commit"] == native["package_source"]["commit"]
         and receipt["source_candidate_tree"] == native["package_source"]["tree"]
         and manifest["source_candidate"] == native["package_source"],
         "Current derived identity/source scope differs")
    for record in (receipt, manifest):
        pointer = record["composition_validation"]
        need(pointer["path"] == "docs/audit/current_composition_validation.json"
             and equal_pin(pointer, request["canonical_records"]["current_composition_validation.json"]),
             "Current canonical composition reference differs")
    need(manifest["input_git_blob_sha1"] == value["input_git_blob_sha1"] and manifest["input_count"] == 7913
         and manifest["inputs_fingerprint_sha256"] == value["identity"]["input_fingerprint_sha256"]
         and receipt["baseline_projection_validation"]["external_custody_only"] is True
         and receipt["baseline_projection_validation"]["later_input_acceptance"] is False,
         "Current input map or baseline-only projection scope differs")
    return value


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
result = {"status": "passed" if len(ids) == len(set(ids)) == 968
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

def probes(request):
    target = request["python"]["path"]
    first = run_process([target, "-B", "-c", DISCOVERY_CODE], "discovery-probe", 60)
    need(first["exit_code"] == 0, "Maintenance discovery failed")
    value = decode(read_file(Path(first["stdout"]), limit=MAX_LOG))
    need(value["status"] == "passed" and value["python"] == target and value["cwd"] == str(ROOT)
         and value["dont_write_bytecode"] == 1 and value["optimize"] == 0
         and value["collected_count"] == value["unique_count"] == 968
         and len(set(value["ids"])) == 968 and not value["failed_imports"]
         and not value["declared_skips"] and not value["loader_errors"]
         and value["tests_executed_by_probe"] == 0, "Complete968 discovery contract failed")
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
                 and report["registered_projects"] == 656
                 and report["registered_endpoint_entries"] == 13267,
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
        need(runs == ["968"] and text.rstrip().endswith("\nOK")
             and discovery["discovery"]["collected_count"] == 968
             and len(discovery["discovery"]["ids"]) == 968,
             "Maintenance test count/status is incomplete or includes skips")
        result["test_summary"] = {"collected_count": 968, "run_count": 968,
                                  "skips": 0, "discovery_record": "interpreter-and-test-discovery.json"}
        result["reproduction_help"] = maintenance["commands"][0]
        result["maintenance_receipt"] = triple(file_pin(directory / "receipt.json"))
    elif spec["id"] == "native-composed-evidence":
        value = validate_composition(raw, native, request, plan, state)
        result["native_composition"] = {"status": value["status"], "mode": value["mode"],
                                       "baseline": value["baseline"], "extensions": value["extensions"],
                                       "coverage": value["coverage"], "identity": value["identity"],
                                       "limits": value["limits"], "single_full_current_run_claimed": False,
                                       "original_canonical_json": result["raw_log"]}
    elif spec["id"] == "lean-source-identity":
        need(raw == b"SOURCE IDENTITY MATCHES: 7913 mathematical inputs match the recorded verification manifest. This command did not run Lean.\n",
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
        discovery = probes(request)
        receipt["maintenance_collected_count"] = discovery["discovery"]["collected_count"]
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
        need(len(receipt["phases"]) == 11 and receipt["canonical_composition"]["mode"] == "composed",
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
        receipt["status"] = ("PASSED_ELEVEN_CANONICAL_GATES_COMPOSED_EVIDENCE_ONLY"
                             if completed and caught is None and receipt["guards"]["complete_equal"]
                             else "FAILED_NOT_ACCEPTED")
        receipt["finished_at"] = now()
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["all_originals_and_partial_outputs_retained"] = True
        receipt["automatic_retry"] = False
        receipt["automatic_rollback"] = False
        write_json(receipt_path, receipt)
    print(json.dumps({"status": receipt["status"], "execution_receipt": str(receipt_path),
                      **triple(file_pin(receipt_path)), "outer_returncode": None}, sort_keys=True))
    return 0 if receipt["status"] == "PASSED_ELEVEN_CANONICAL_GATES_COMPOSED_EVIDENCE_ONLY" else 1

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
