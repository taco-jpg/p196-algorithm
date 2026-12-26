#!/usr/bin/env python3
"""Run only the pinned retirement and reconciliation regression files."""
from __future__ import annotations

import argparse
import ast
import configparser
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import stat
import subprocess
import sys
import time
import traceback
import unittest

sys.dont_write_bytecode = True
SCHEMA = "p196.retirement-pause.focused-tests.v1"
BRANCH = "refs/heads/maintenance/aaec-retirement-reconciliation-preflight-tests-01"
MANIFEST = "controls/retirement-pause-tests/source-manifest.json"
PATTERNS = {
    "retirement": "test_retire_consolidated_branches.py",
    "reconciliation": "test_reconcile_consolidated_branches.py",
}
COUNTS = {"retirement": 31, "reconciliation": 21}
SUITE_SECONDS = 90
TERM_SECONDS = 5
KILL_SECONDS = 5
PROVIDER_KEYS = ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID",
                 "GITHUB_RUN_ATTEMPT", "GITHUB_JOB", "GITHUB_REF")


def require(value, message):
    if not value:
        raise RuntimeError(message)


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def stable(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid,
            value.st_gid, value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def read_regular(path):
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode), "Expected a regular input")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    try:
        require(stable(os.fstat(fd)) == stable(before), "Input changed on open")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(before.st_size + 1)
        require(len(raw) == before.st_size, "Input size changed")
        require(stable(os.fstat(fd)) == stable(before) == stable(path.lstat()),
                "Input changed while reading")
    finally:
        os.close(fd)
    return raw, {
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "mode": format(stat.S_IMODE(before.st_mode), "04o"),
    }


def write_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())


def safe_member(root, name):
    relative = PurePosixPath(name)
    require(relative.as_posix() == name and not relative.is_absolute()
            and all(part not in ("", ".", "..") for part in relative.parts),
            "Unsafe source path")
    parent = root
    require(stat.S_ISDIR(parent.lstat().st_mode), "Controller root is not a directory")
    for part in relative.parts[:-1]:
        parent = parent / part
        require(stat.S_ISDIR(parent.lstat().st_mode), "Source parent is not a regular directory")
    return parent / relative.name


def source_snapshot(root, manifest):
    result = {}
    for item in manifest["files"]:
        path = safe_member(root, item["path"])
        _, identity = read_regular(path)
        require(identity == {key: item[key] for key in ("bytes", "sha256", "git_blob", "mode")},
                "Pinned source bytes or mode differ: " + item["path"])
        result[item["path"]] = identity
    return result


def validate_sources(root):
    require(root.is_absolute() and root == root.resolve(), "Controller root must be real and absolute")
    require(root == Path(__file__).resolve().parents[2], "Unexpected controller root")
    raw, manifest_identity = read_regular(root / MANIFEST)
    manifest = decode(raw)
    require(manifest["schema"] == SCHEMA + ".source-manifest", "Unexpected source manifest")
    require(manifest["expected_counts"] == COUNTS, "Unexpected test counts")
    paths = [item["path"] for item in manifest["files"]]
    require(len(paths) == len(set(paths)) == 9, "Unexpected source universe")
    require(set(path.name for path in (root / "fixture/tools").iterdir()) ==
            {Path(name).name for name in paths if name.startswith("fixture/tools/")},
            "Unexpected fixture files")
    snapshot = source_snapshot(root, manifest)
    trees = {}
    for name in paths:
        raw, _ = read_regular(safe_member(root, name))
        trees[name] = ast.parse(raw.decode("utf-8"), filename=name)
    production = trees["fixture/tools/retire_consolidated_branches.py"]
    values = [node.value for node in ast.walk(production)
              if isinstance(node, ast.Assign)
              and any(isinstance(target, ast.Name) and target.id == "RETIREMENT_APPLY_PAUSED"
                      for target in node.targets)]
    require(len(values) == 1 and isinstance(values[0], ast.Constant)
            and values[0].value is True, "Production pause must remain literal True")
    local_modules = {Path(name).stem for name in paths if name.startswith("fixture/tools/")}
    for name, tree in trees.items():
        for node in ast.walk(tree):
            modules = ([alias.name.split(".")[0] for alias in node.names]
                       if isinstance(node, ast.Import) else
                       [node.module.split(".")[0]] if isinstance(node, ast.ImportFrom) and node.module else [])
            require(all(module in sys.stdlib_module_names or module in local_modules for module in modules),
                    "Unbound Python import in " + name)
    for suite, pattern in PATTERNS.items():
        tree = trees["fixture/tools/" + pattern]
        ids = sorted(pattern[:-3] + "." + node.name + "." + method.name
                     for node in tree.body if isinstance(node, ast.ClassDef)
                     for method in node.body if isinstance(method, (ast.FunctionDef, ast.AsyncFunctionDef))
                     and method.name.startswith("test_"))
        require(ids == manifest["expected_test_ids"][suite]
                and len(ids) == COUNTS[suite] and len(set(ids)) == len(ids),
                "Static test identity universe differs")
    return manifest, manifest_identity, snapshot


def audit_guard(suite, fixture, evidence):
    events, blocked, temporary_roots = [], [], set()
    allowed_git = {"init", "config", "add", "commit", "rev-parse", "checkout", "rm",
                   "rev-list", "diff", "ls-files", "write-tree", "commit-tree",
                   "show", "cat-file", "status", "remote", "push", "ls-remote"}

    def owned(path):
        path = Path(path)
        require(path.is_absolute() and path == path.resolve(), "Non-real fixture path")
        return next((root for root in temporary_roots
                     if path == root or path.is_relative_to(root)), None)

    def reject(event):
        blocked.append({"event": event})
        raise RuntimeError("Unexpected external operation in isolated tests: " + event)

    def checked_hook(event, args):
        if event == "tempfile.mkdtemp":
            path = Path(os.fsdecode(args[0]))
            if (path.parent == Path("/tmp")
                    and path.name.startswith(("p196-reconcile-test-", "p196-publish-test-"))):
                require(not path.exists() and not path.is_symlink(), "Temporary fixture already exists")
                temporary_roots.add(path)
            return
        if event.startswith("socket.") or event in ("os.system", "os.posix_spawn", "os.posix_spawnp") \
                or event.startswith(("os.exec", "os.spawn")):
            reject(event)
        if event != "subprocess.Popen":
            return
        executable, argv, cwd, env = args
        argv = list(argv) if isinstance(argv, (list, tuple)) else []
        record = {"event": event, "executable": os.fsdecode(executable),
                  "argv": [os.fsdecode(value) for value in argv],
                  "cwd": None if cwd is None else os.fsdecode(cwd)}
        require(len(events) < 4096, "Fixture subprocess ledger limit exceeded")
        events.append(record)
        if suite != "reconciliation" or not argv or (env is not None and dict(env) != dict(os.environ)):
            reject(event)
        executable_name = Path(os.fsdecode(executable)).name
        if executable_name == "jq":
            if len(argv) != 3 or argv[0] != "jq" or argv[1] != "-r" or cwd is not None:
                reject(event)
            return
        if executable_name != "git" or argv[0] != "git" or cwd is None:
            reject(event)
        current = Path(os.fsdecode(cwd))
        owner = owned(current)
        if owner is None:
            reject(event)
        require(owner.lstat().st_uid == os.getuid() and stat.S_ISDIR(owner.lstat().st_mode),
                "Fixture owner changed")
        parts = argv[1:]
        while parts and parts[0] == "-c":
            require(len(parts) >= 3 and "=" in parts[1], "Invalid fixture Git option")
            key, value = parts[1].split("=", 1)
            require(key in {"user.name", "user.email", "core.hooksPath"}, "Unapproved Git option")
            if key == "core.hooksPath":
                require(owned(Path(value)) == owner, "Hooks must remain inside the owned fixture")
            parts = parts[2:]
        require(parts and parts[0] in allowed_git, "Unapproved fixture Git command")
        require(not any(value in {"--delete", "-d", "-D", "--global", "--system"}
                        or value.startswith(("--force", "+", ":")) for value in parts),
                "Destructive or externally scoped Git option refused")
        for value in parts:
            if value.startswith("/"):
                require(owned(Path(value)) == owner, "Git path escaped the fixture")
        if parts[0] == "remote":
            require(parts[:3] == ["remote", "add", "origin"] and len(parts) == 4
                    and owned(Path(parts[3])) == owner, "Only a fixture-local remote is allowed")
        if parts[0] in {"push", "ls-remote"}:
            config = configparser.ConfigParser(interpolation=None)
            config.read(current / ".git/config")
            target = config.get('remote "origin"', "url", fallback="")
            require(target.startswith("/") and owned(Path(target)) == owner,
                    "Remote must be an owned local fixture")
            require("origin" in parts and os.environ.get("GIT_ALLOW_PROTOCOL") == "file",
                    "External Git transport refused")
        record["fixture_root"] = str(owner)

    def hook(event, args):
        try:
            checked_hook(event, args)
        except Exception as exc:
            if not blocked or blocked[-1].get("event") != event:
                blocked.append({"event": event, "type": type(exc).__name__})
            raise

    sys.addaudithook(hook)
    return events, blocked, temporary_roots


def flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item


def run_child(root, evidence, suite):
    manifest, _, before = validate_sources(root)
    events, blocked, temporary_roots = audit_guard(suite, root / "fixture", evidence)
    loader = unittest.TestLoader()
    tests = loader.discover(str(root / "fixture/tools"), pattern=PATTERNS[suite],
                            top_level_dir=str(root / "fixture/tools"))
    cases = list(flatten(tests))
    ids = [case.id() for case in cases]
    require(not loader.errors, "Unittest discovery imported a failed module")
    require(len(ids) == COUNTS[suite] and len(set(ids)) == len(ids)
            and sorted(ids) == manifest["expected_test_ids"][suite],
            "Actual unittest discovery differs from the pinned suite")
    require(not any(type(case).__name__ == "_FailedTest" for case in cases), "Failed discovery placeholder")
    write_json(evidence / "discovery.json", {"schema": SCHEMA + ".discovery",
               "suite": suite, "ids": ids, "count": len(ids), "loader_errors": loader.errors})
    started = []

    class Result(unittest.TextTestResult):
        def startTest(self, test):
            started.append(test.id())
            super().startTest(test)

    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=2, buffer=False,
                                    resultclass=Result).run(tests)
    retirement = sys.modules.get("retire_consolidated_branches")
    pause_restored = retirement is not None and retirement.RETIREMENT_APPLY_PAUSED is True
    after = source_snapshot(root, manifest)
    accepted = (result.wasSuccessful() and result.testsRun == COUNTS[suite]
                and sorted(started) == sorted(ids) and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses
                and not blocked and pause_restored and before == after)
    value = {"schema": SCHEMA + ".result", "suite": suite,
             "status": "PASSED_FOCUSED_SUITE" if accepted else "FAILED_FOCUSED_SUITE",
             "discovered_ids": ids, "started_ids": started, "tests_run": result.testsRun,
             "failures": [{"id": test.id(), "traceback": trace} for test, trace in result.failures],
             "errors": [{"id": test.id(), "traceback": trace} for test, trace in result.errors],
             "skipped": [{"id": test.id(), "reason": reason} for test, reason in result.skipped],
             "expected_failures": [{"id": test.id(), "traceback": trace}
                                   for test, trace in result.expectedFailures],
             "unexpected_successes": [test.id() for test in result.unexpectedSuccesses],
             "pause_restored_true": pause_restored, "source_before": before, "source_after": after,
             "allowed_fixture_subprocesses": events, "blocked_external_operations": blocked,
             "temporary_fixture_roots": sorted(map(str, temporary_roots)),
             "external_or_canonical_repository_mutation": False,
             "private_local_git_fixture_operations_permitted": suite == "reconciliation",
             "native_acceptance": False}
    write_json(evidence / "test-result.json", value)
    return 0 if accepted else 1


def stop_child(child):
    if child.poll() is not None:
        return
    try:
        os.killpg(child.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        child.wait(timeout=TERM_SECONDS)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait(timeout=KILL_SECONDS)


def run_parent(root, evidence):
    require(os.environ.get("GITHUB_ACTIONS") == "true", "Actual GitHub Actions is required")
    require(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm", "Repository differs")
    require(os.environ.get("GITHUB_REF") == BRANCH, "Explicit test branch differs")
    require(evidence.is_absolute() and evidence == evidence.resolve()
            and not evidence.is_relative_to(root), "Evidence must be real and outside the checkout")
    require(stat.S_IMODE(evidence.lstat().st_mode) == 0o700
            and evidence.lstat().st_uid == os.getuid(), "Evidence directory ownership differs")
    run = evidence / "run"
    run.mkdir(mode=0o700)
    manifest, manifest_identity, before = validate_sources(root)
    git_bin, jq_bin = shutil.which("git"), shutil.which("jq")
    require(git_bin and jq_bin, "The original reconciliation tests require Git and jq")
    require(Path(git_bin).resolve() == Path("/usr/bin/git").resolve()
            and Path(jq_bin).resolve() == Path("/usr/bin/jq").resolve(),
            "Unexpected Git or jq executable")
    executable_pins = {}
    for name, path in (("python", sys.executable), ("git", git_bin), ("jq", jq_bin)):
        resolved = Path(path).resolve()
        _, pin = read_regular(resolved)
        executable_pins[name] = {"path": str(resolved), **pin}
    write_json(run / "preflight.json", {"schema": SCHEMA + ".preflight",
               "status": "HASH_AND_AST_PREFLIGHT_PASSED_TESTS_NOT_YET_RUN",
               "manifest": manifest_identity, "sources": before,
               "expected_counts": COUNTS, "python_version": sys.version,
               "executables": executable_pins,
               "provider": {name: os.environ[name] for name in PROVIDER_KEYS}})
    home, temporary = run / "home", run / "tmp"
    home.mkdir(mode=0o700)
    temporary.mkdir(mode=0o700)
    environment = {
        "PATH": str(Path(sys.executable).resolve().parent) + ":/usr/bin:/bin",
        "HOME": str(home), "TMPDIR": str(temporary), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
        "PYTHONDONTWRITEBYTECODE": "1", "PYTHONOPTIMIZE": "0",
        "GIT_ALLOW_PROTOCOL": "file", "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null",
        "GIT_ATTR_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0",
        "GIT_ASKPASS": "/bin/false", "GIT_SSH_COMMAND": "/bin/false",
        "GIT_OPTIONAL_LOCKS": "0",
    }
    outcomes = []

    def interrupted(signum, frame):
        raise InterruptedError("Runner received signal " + str(signum))

    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    for suite in ("retirement", "reconciliation"):
        target = run / suite
        target.mkdir(mode=0o700)
        argv = [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--child",
                "--suite", suite, "--root", str(root), "--evidence", str(target)]
        write_json(target / "command.json", {"argv": argv, "cwd": str(root / "fixture"),
                   "environment": environment, "timeout_seconds": SUITE_SECONDS,
                   "term_seconds": TERM_SECONDS, "kill_seconds": KILL_SECONDS,
                   "invocation_count": 1, "automatic_retry": False})
        stdout_path, stderr_path = target / "stdout.raw", target / "stderr.raw"
        child, timed_out, error = None, False, None
        started = time.monotonic()
        with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
            os.chmod(stdout_path, 0o600)
            os.chmod(stderr_path, 0o600)
            try:
                child = subprocess.Popen(argv, cwd=root / "fixture", env=environment,
                                         stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                                         start_new_session=True)
                try:
                    child.wait(timeout=SUITE_SECONDS)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    stop_child(child)
            except BaseException as exc:
                error = {"type": type(exc).__name__, "message": str(exc)}
                if child is not None:
                    stop_child(child)
            finally:
                stdout.flush()
                stderr.flush()
                os.fsync(stdout.fileno())
                os.fsync(stderr.fileno())
        result_path = target / "test-result.json"
        result, result_identity, after = None, None, None
        try:
            if result_path.exists():
                result_raw, result_identity = read_regular(result_path)
                result = decode(result_raw)
            after = source_snapshot(root, manifest)
        except Exception as exc:
            error = error or {"type": type(exc).__name__, "message": str(exc)}
        _, stdout_identity = read_regular(stdout_path)
        _, stderr_identity = read_regular(stderr_path)
        actual_returncode = None if child is None else child.returncode
        accepted = (error is None and not timed_out and actual_returncode == 0
                    and isinstance(result, dict) and result.get("status") == "PASSED_FOCUSED_SUITE"
                    and result.get("tests_run") == COUNTS[suite] and before == after)
        outcome = {"schema": SCHEMA + ".outer-outcome", "suite": suite,
                   "status": "PASSED" if accepted else "FAILED",
                   "actual_child_returncode": actual_returncode, "timed_out": timed_out,
                   "error": error, "elapsed_seconds": time.monotonic() - started,
                   "stdout": stdout_identity, "stderr": stderr_identity,
                   "streams_complete_after_child_exit": child is not None and child.returncode is not None,
                   "source_after": after, "result": result_identity}
        write_json(target / "outcome.json", outcome)
        outcomes.append(outcome)
        if error is not None or before != after:
            break
    accepted = len(outcomes) == 2 and all(item["status"] == "PASSED" for item in outcomes)
    write_json(run / "result.json", {
        "schema": SCHEMA + ".overall-result",
        "status": "PASSED_EXACT_31_AND21_FOCUSED_TESTS" if accepted else "FAILED_OR_INCOMPLETE_FOCUSED_TESTS",
        "suite_outcomes": outcomes, "whole_repository_suite_claimed": False,
        "native_acceptance": False, "requested_runner_exit_code": 0 if accepted else 1,
        "source_before": before, "source_after": outcomes[-1]["source_after"]})
    return 0 if accepted else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--child", action="store_true")
    parser.add_argument("--suite", choices=tuple(PATTERNS))
    args = parser.parse_args()
    require(sys.flags.isolated == 1 and sys.flags.optimize == 0 and sys.dont_write_bytecode,
            "Use the actual interpreter with -I -B and optimization disabled")
    if args.child:
        require(args.suite is not None, "Child suite is required")
        return run_child(args.root, args.evidence, args.suite)
    require(args.suite is None, "Only the parent chooses both fixed suites")
    return run_parent(args.root, args.evidence)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception:
        traceback.print_exc()
        raise SystemExit(1)
