#!/usr/bin/env python3
"""Run unchanged canonical metadata gates and bind exact prior test evidence."""
from __future__ import annotations

import argparse
import ast
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import stat
import subprocess
import sys
import time
import traceback
import unittest

sys.dont_write_bytecode = True
CONTROL_DIRECTORY = Path(__file__).resolve().parent
sys.path.insert(0, str(CONTROL_DIRECTORY))
import run_tests as common

SCHEMA = "p196.retirement-reconciliation.canonical-metadata.v1"
MANIFEST_NAME = "maintenance-manifest.json"
BRANCH = "refs/heads/maintenance/aaec-retirement-reconciliation-preflight-tests-01"
STAGES = (
    ("catalog_write", "tools/research_catalog.py", ("--write",)),
    ("catalog_check", "tools/research_catalog.py", ("--check",)),
    ("references", "tools/check_references.py", ("--check",)),
    ("checkpoints", "tools/audit_checkpoints.py", ("--check",)),
    ("preservation", "tools/audit_preservation.py", ("--check",)),
    ("language", "tools/check_documentation_language.py", ("--check",)),
    ("changed_verifier", "tools/verify.py", ("--changed",)),
)
STAGE_SECONDS = 480
WHOLE_SECONDS = 2400
TERM_SECONDS = 5
KILL_SECONDS = 5


def require(value, message):
    common.require(value, message)


def identity(path):
    return common.read_regular(path)[1]


def write_json(path, value):
    common.write_json(path, value)


def clean_environment(home, temporary):
    return {
        "PATH": str(Path(sys.executable).resolve().parent) + ":/usr/bin:/bin",
        "HOME": str(home), "TMPDIR": str(temporary), "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONOPTIMIZE": "0",
        "GIT_ALLOW_PROTOCOL": "file", "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null",
        "GIT_ATTR_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0",
        "GIT_ASKPASS": "/bin/false", "GIT_SSH_COMMAND": "/bin/false",
        "GIT_OPTIONAL_LOCKS": "0", "GIT_PAGER": "cat", "PAGER": "cat",
        "LEAN_NUM_THREADS": "1",
    }


def load_manifest():
    raw, pin = common.read_regular(CONTROL_DIRECTORY / MANIFEST_NAME)
    manifest = common.decode(raw)
    require(manifest["schema"] == SCHEMA + ".manifest", "Unexpected maintenance manifest")
    for row in manifest["control_files"]:
        actual = identity(CONTROL_DIRECTORY / row["name"])
        require(actual == {k: row[k] for k in ("bytes", "sha256", "git_blob", "mode")},
                "Controller source identity changed: " + row["name"])
    return manifest, pin


def protected_snapshot(root, manifest):
    result = {}
    for row in manifest["protected_files"]:
        actual = identity(common.safe_member(root, row["path"]))
        require(all(actual[key] == row[key] for key in row if key != "path"),
                "Protected input identity changed: " + row["path"])
        result[row["path"]] = actual
    return result


def git_read(root, args, environment):
    require(Path(shutil.which("git") or "").resolve() == Path("/usr/bin/git").resolve(),
            "Unexpected Git executable")
    require(args and args[0] in {"rev-parse", "rev-list", "diff", "ls-tree", "ls-files", "show", "status"},
            "Only fixed read-only Git operations are permitted")
    completed = subprocess.run(["/usr/bin/git", "-C", str(root), *args], env=environment,
        stdin=subprocess.DEVNULL, capture_output=True, timeout=90, check=False)
    require(completed.returncode == 0,
            "Read-only Git failed: " + args[0] + " (exit " + str(completed.returncode) + ")")
    return completed.stdout


def preflight(root, manifest, environment):
    require(root.is_absolute() and root == root.resolve(), "Source checkout must be real and absolute")
    require(root != CONTROL_DIRECTORY.parents[1] and not root.is_relative_to(CONTROL_DIRECTORY.parents[1]),
            "Source checkout must be separate from the isolated controller")
    selected = manifest["candidate"]
    head = git_read(root, ["rev-parse", "HEAD"], environment).decode().strip()
    tree = git_read(root, ["rev-parse", "HEAD^{tree}"], environment).decode().strip()
    parents = git_read(root, ["rev-list", "--parents", "-n", "1", "HEAD"], environment).decode().split()
    require(head == selected["commit"] and tree == selected["tree"], "Candidate commit/tree differs")
    require(parents == [selected["commit"], selected["parent"]], "Candidate must have its exact sole parent")
    parent_tree = git_read(root, ["rev-parse", selected["parent"] + "^{tree}"], environment).decode().strip()
    require(parent_tree == selected["parent_tree"], "Parent tree differs")
    require(not git_read(root, ["status", "--porcelain=v1", "-z", "--untracked-files=all"], environment),
            "Source checkout must start clean")
    delta = [item for item in git_read(root, ["diff", "--name-status", "--no-renames", "-z",
             selected["parent"], selected["commit"], "--"], environment).decode().split("\0") if item]
    expected = []
    for row in sorted(manifest["source_delta"], key=lambda item: item["path"]):
        expected.extend(["M", row["path"]])
    require(delta == expected, "Candidate is not the reviewed two-file modification")
    lean = git_read(root, ["rev-parse", "HEAD:lean"], environment).decode().strip()
    parent_lean = git_read(root, ["rev-parse", selected["parent"] + ":lean"], environment).decode().strip()
    require(lean == parent_lean == manifest["unchanged_lean_tree"], "Lean/registry/toolchain tree changed")
    baseline_raw, baseline_pin = common.read_regular(root / "docs/audit/original-tree.tsv")
    baseline_paths = {line.split("\t", 1)[0] for line in baseline_raw.decode("utf-8").splitlines()[1:]}
    require(all(row["path"] not in baseline_paths for row in manifest["source_delta"]),
            "A changed tool unexpectedly belongs to the immutable original baseline")
    files = sorted(path.name for path in (root / "tools").glob("test_*.py"))
    require(files == manifest["full_suite"]["files"], "Full discovery file universe differs")
    ids = []
    for name in files:
        raw, _ = common.read_regular(root / "tools" / name)
        module = ast.parse(raw.decode("utf-8"), filename=name)
        for node in module.body:
            if isinstance(node, ast.ClassDef):
                for method in node.body:
                    if isinstance(method, (ast.FunctionDef, ast.AsyncFunctionDef)) and method.name.startswith("test_"):
                        ids.append(name[:-3] + "." + node.name + "." + method.name)
    require(sorted(ids) == manifest["full_suite"]["expected_test_ids"] and len(set(ids)) == len(ids),
            "Pinned full-suite identities differ")
    return {"head": head, "tree": tree, "parents": parents[1:], "parent_tree": parent_tree,
            "source_delta": manifest["source_delta"], "unchanged_lean_tree": lean,
            "preservation_baseline": baseline_pin, "changed_sources_in_original_baseline": [],
            "full_test_files": files, "static_test_count": len(ids),
            "protected_sources": protected_snapshot(root, manifest)}


def bind_prior_test_evidence(root, manifest, binding, environment):
    """Authenticate historical test results without importing or running tests."""
    selected = manifest["reused_tests"]
    records, pins = {}, {}
    require(len(selected["records"]) == 4, "Exactly four historical test records are required")
    for row in selected["records"]:
        require(row["key"] not in records, "Duplicate historical test record")
        raw, pin = common.read_regular(common.safe_member(CONTROL_DIRECTORY, row["path"]))
        require(pin == {key: row[key] for key in ("bytes", "sha256", "git_blob", "mode")},
                "Historical test record bytes differ: " + row["key"])
        records[row["key"]] = common.decode(raw)
        pins[row["key"]] = pin
    require(set(records) == {"focused", "full_suite", "preflight", "overall"},
            "Historical test record set differs")
    focused, full = records["focused"], records["full_suite"]
    prior, overall = records["preflight"], records["overall"]
    provider = prior["provider"]
    require(provider["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm"
            and provider["GITHUB_RUN_ID"] == str(selected["original_run"])
            and provider["GITHUB_RUN_ATTEMPT"] == str(selected["original_attempt"])
            and provider["GITHUB_SHA"] == selected["original_ci_head"],
            "Historical provider binding differs")
    prior_binding = prior["binding"]
    old_source = selected["original_source"]
    require(prior_binding["head"] == old_source["commit"]
            and prior_binding["tree"] == old_source["tree"]
            and prior_binding["parents"] == [old_source["parent"]]
            and prior_binding["parent_tree"] == old_source["parent_tree"],
            "Historical source binding differs")
    for key in ("protected_sources", "unchanged_lean_tree", "full_test_files", "static_test_count"):
        require(prior_binding[key] == binding[key], "Test-relevant input changed: " + key)
    for revision in (old_source["commit"], manifest["candidate"]["commit"]):
        tools_tree = git_read(root, ["rev-parse", revision + ":tools"], environment).decode().strip()
        require(tools_tree == selected["unchanged_tools_tree"], "Complete tested tools tree differs")
    delta = [item for item in git_read(root, ["diff", "--name-status", "--no-renames", "-z",
             old_source["commit"], manifest["candidate"]["commit"], "--"], environment).decode().split("\0") if item]
    expected = []
    for row in sorted(selected["historical_context_delta"], key=lambda item: item["path"]):
        require(row["path"].startswith("docs/"), "Historical context delta escaped documentation")
        expected.extend(["M", row["path"]])
        require(identity(common.safe_member(root, row["path"]))["git_blob"] == row["after_git_blob"],
                "Current documentation identity differs: " + row["path"])
    require(delta == expected, "Historical test context changed outside the reviewed seven files")
    expected_ids = manifest["full_suite"]["expected_test_ids"]
    require(full["status"] == "PASSED_FULL_MAINTENANCE_SUITE"
            and full["tests_run"] == len(expected_ids) == 642
            and sorted(full["discovered_ids"]) == expected_ids
            and sorted(full["started_ids"]) == expected_ids
            and len(set(full["discovered_ids"])) == len(full["discovered_ids"])
            and len(set(full["started_ids"])) == len(full["started_ids"]),
            "Historical full-suite execution differs")
    for key in ("failures", "errors", "skipped", "expected_failures", "unexpected_successes"):
        require(full[key] == [], "Historical full suite did not pass every test: " + key)
    require(full["native_mathematical_acceptance"] is False, "Historical tests grant no native acceptance")
    guard = full["guard"]
    require(guard["status"] == "allowed-fixture-boundary-complete"
            and guard["test_file_count"] == 33
            and guard["blocked_operations"] == []
            and guard["network_operations"] == []
            and guard["changed_bound_sources"] == [], "Historical fixture guard did not complete")
    for name, pin in guard["bound_files"].items():
        current = binding["protected_sources"][name]
        require(all(pin[key] == current[key] for key in ("bytes", "sha256")),
                "Historically guarded source changed: " + name)
    require(focused["status"] == "PASSED_EXACT_31_AND21_FOCUSED_TESTS"
            and focused["requested_runner_exit_code"] == 0
            and focused["native_acceptance"] is False
            and focused["source_before"] == focused["source_after"],
            "Historical focused tests did not complete unchanged")
    require([row["suite"] for row in focused["suite_outcomes"]] == ["retirement", "reconciliation"],
            "Historical focused suite ordering differs")
    for row in focused["suite_outcomes"]:
        require(row["status"] == "PASSED" and row["actual_child_returncode"] == 0
                and row["error"] is None and row["timed_out"] is False
                and row["source_after"] == focused["source_after"],
                "Historical focused suite failed or changed its source")
    for name, pin in focused["source_after"].items():
        if name.startswith("fixture/"):
            require(binding["protected_sources"][name[len("fixture/"):]] == pin,
                    "Historical focused fixture differs from current source: " + name)
        else:
            require(name == "controls/retirement-pause-tests/run_tests.py"
                    and identity(CONTROL_DIRECTORY / "run_tests.py") == pin,
                    "Historical focused controller differs")
    require(overall["status"] == "PASSED_FULL_SUITE_AND_CANONICAL_MAINTENANCE_GATES"
            and overall["candidate"] == old_source
            and overall["native_mathematical_acceptance"] is False
            and overall["automatic_publication"] is False,
            "Historical maintenance result differs")
    old_full = [row for row in overall["stage_outcomes"] if row["stage"] == "full_suite"]
    require(len(old_full) == 1 and old_full[0]["status"] == "PASSED"
            and old_full[0]["actual_child_returncode"] == 0
            and old_full[0]["timed_out"] is False and old_full[0]["error"] is None
            and old_full[0]["protected_source_after"] == binding["protected_sources"],
            "Historical full-suite child outcome differs")
    return {"schema": SCHEMA + ".test-reuse-binding",
            "status": "EXACT_PRIOR_TEST_RESULTS_BOUND_NO_TESTS_INVOKED",
            "original_run": selected["original_run"], "original_attempt": selected["original_attempt"],
            "original_ci_head": selected["original_ci_head"], "original_source": old_source,
            "current_source": manifest["candidate"], "record_identities": pins,
            "unchanged_tools_tree": selected["unchanged_tools_tree"],
            "historical_context_delta": selected["historical_context_delta"],
            "historical_focused_tests_passed": 52, "historical_full_suite_tests_passed": 642,
            "tests_invoked_by_this_run": 0, "native_mathematical_acceptance": False,
            "qualification": "These are exact prior test results on the recorded old source. Only the seven canonical metadata stages run on the current source; current generated bytes are never taken from the old run."}


def metadata_guard(root):
    events, blocked = [], []

    def hook(event, args):
        if event.startswith("socket.") or event in {"os.system", "os.posix_spawn", "os.posix_spawnp"} \
                or event.startswith(("os.exec", "os.spawn")):
            blocked.append({"event": event})
            raise RuntimeError("Unexpected metadata external operation: " + event)
        if event != "subprocess.Popen":
            return
        executable, argv, cwd, env = args
        values = [os.fsdecode(item) for item in argv] if isinstance(argv, (list, tuple)) else []
        record = {"event": event, "executable": os.fsdecode(executable), "argv": values,
                  "cwd": None if cwd is None else os.fsdecode(cwd), "admitted": False}
        events.append(record)
        try:
            require(len(events) <= 20000, "Metadata subprocess ledger limit exceeded")
            require(env is None, "Metadata subprocess must inherit the isolated environment")
            require(Path(os.fsdecode(executable)).name == "git" and values and values[0] in {"git", "/usr/bin/git"},
                    "Non-Git process is forbidden in canonical metadata gates")
            require(Path(shutil.which(values[0]) or "").resolve() == Path("/usr/bin/git").resolve(),
                    "Metadata Git executable differs")
            current = Path.cwd() if cwd is None else Path(os.fsdecode(cwd))
            require(current.resolve() == root, "Metadata subprocess cwd escaped the checkout")
            rest = values[1:]
            if rest[:1] == ["-C"]:
                require(len(rest) >= 3 and Path(rest[1]).resolve() == root, "Git -C escaped the checkout")
                rest = rest[2:]
            require(rest and rest[0] in {"rev-parse", "diff", "ls-files", "ls-tree", "show", "cat-file"},
                    "Metadata subprocess is not read-only Git")
            require(not any(part in {"--output", "--ext-diff", "--textconv", "--exec-path", "--config-env"}
                            or part.startswith(("--output=", "--ext-diff=", "--textconv=", "--config-env="))
                            for part in rest), "Unapproved Git execution/output option")
            if rest[0] == "cat-file":
                require(rest == ["cat-file", "--batch"], "Only canonical read-only batch object access is allowed")
            if rest[0] == "show":
                require(len(rest) == 2 and re.fullmatch(r"[0-9a-f]{40}:[^\r\n\0]+", rest[1]),
                        "Historical lookup requires one exact commit and path")
            record["admitted"] = True
        except Exception as error:
            blocked.append({**record, "error_type": type(error).__name__, "message": str(error)})
            raise

    sys.addaudithook(hook)
    return {"events": events, "blocked_operations": blocked,
            "scope": "Fail-closed Python process boundary for unchanged canonical metadata scripts; only read-only Git is admitted."}


def execute_full_suite(root, evidence, manifest):
    import full_suite_guard
    full_suite_guard.install(root, evidence)
    loader = unittest.TestLoader()
    tests = loader.discover(str(root / "tools"), pattern="test_*.py", top_level_dir=str(root / "tools"))
    ids = [test.id() for test in common.flatten(tests)]
    require(not loader.errors, "Full unittest discovery imported a failed module")
    require(sorted(ids) == manifest["full_suite"]["expected_test_ids"] and len(set(ids)) == len(ids),
            "Actual full discovery differs from all pinned tests")
    write_json(evidence / "discovery.json", {"schema": SCHEMA + ".full-discovery",
               "pattern": "test_*.py", "source_files": manifest["full_suite"]["files"],
               "ids": ids, "count": len(ids), "loader_errors": loader.errors, "filtered_tests": False})
    started = []

    class Result(unittest.TextTestResult):
        def startTest(self, test):
            started.append(test.id())
            super().startTest(test)

    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=2, buffer=False,
                                    resultclass=Result).run(tests)
    guard = full_suite_guard.finalize()
    accepted = (result.wasSuccessful() and result.testsRun == len(ids)
                and sorted(started) == sorted(ids) and not result.skipped
                and not result.expectedFailures and not result.unexpectedSuccesses
                and not guard["blocked_operations"]
                and guard.get("status") == "allowed-fixture-boundary-complete"
                and guard.get("changed_bound_sources") == [])
    payload = {"schema": SCHEMA + ".full-suite-result",
               "status": "PASSED_FULL_MAINTENANCE_SUITE" if accepted else "FAILED_FULL_MAINTENANCE_SUITE",
               "discovered_ids": ids, "started_ids": started, "tests_run": result.testsRun,
               "failures": [{"id": test.id(), "traceback": trace} for test, trace in result.failures],
               "errors": [{"id": test.id(), "traceback": trace} for test, trace in result.errors],
               "skipped": [{"id": test.id(), "reason": reason} for test, reason in result.skipped],
               "expected_failures": [{"id": test.id(), "traceback": trace} for test, trace in result.expectedFailures],
               "unexpected_successes": [test.id() for test in result.unexpectedSuccesses],
               "guard": guard, "native_mathematical_acceptance": False,
               "synthetic_fixture_compilation_is_not_Lean_verification": True}
    write_json(evidence / "full-suite-result.json", payload)
    return (0 if accepted else 1), {"full_suite_status": payload["status"], "tests_run": result.testsRun}, guard


def child(root, evidence, stage):
    manifest, _ = load_manifest()
    before = protected_snapshot(root, manifest)
    os.chdir(root)
    sys.path.insert(0, str(root / "tools"))
    record = {"schema": SCHEMA + ".stage-result", "stage": stage, "status": "FAILED",
              "canonical_exit_code": None, "error": None, "protected_source_before": before}
    guard, exit_code = None, 1
    try:
        if stage == "full_suite":
            exit_code, details, guard = execute_full_suite(root, evidence, manifest)
            record.update(details)
        else:
            guard = metadata_guard(root)
            selected = next(row for row in STAGES if row[0] == stage)
            arguments = list(selected[2])
            if stage == "changed_verifier":
                arguments.append(manifest["candidate"]["parent"])
            sys.argv = [selected[1], *arguments]
            record["unchanged_script_argv"] = list(sys.argv)
            try:
                namespace = runpy.run_path(str(root / selected[1]), run_name="__main__")
                exit_code = 0
            except SystemExit as ended:
                exit_code = ended.code if isinstance(ended.code, int) else (0 if ended.code is None else 1)
                if ended.code is not None and not isinstance(ended.code, int):
                    print(ended.code, file=sys.stderr)
                namespace = None
            record["canonical_exit_code"] = exit_code
            if namespace is not None and stage in {"catalog_write", "catalog_check"}:
                record["research_catalog_OUTPUTS"] = list(namespace["OUTPUTS"])
                require(len(record["research_catalog_OUTPUTS"]) == len(set(record["research_catalog_OUTPUTS"])),
                        "Canonical catalog outputs must be unique")
            if stage == "changed_verifier":
                require(namespace is not None, "Changed verifier must return its actual namespace, not SystemExit(0)")
                observed = namespace["REPORT"]
                require(observed["status"] == "passed" and observed["mode"] == "changed"
                        and observed["requested_build_modules"] == []
                        and observed["requested_audit_projects"] == []
                        and observed["phases"]["kernel_replay"]["module_count"] == 0
                        and observed["phases"]["kernel_replay"]["requested_replay_count"] == 0
                        and observed["phases"]["axioms"]["endpoint_entries_checked"] == 0,
                        "Unchanged verifier did not complete the exact zero-target changed-only path")
                write_json(evidence / "observed-verifier-state.json", {
                    "schema": SCHEMA + ".observed-verifier-state",
                    "qualification": "Actual in-process REPORT from unchanged verify.py; no --report-json or native proof credit.",
                    "report": observed})
                record["zero_native_targets_confirmed"] = True
        require(guard is not None and not guard["blocked_operations"], "A forbidden subprocess was attempted")
        if stage == "changed_verifier":
            require(record.get("zero_native_targets_confirmed") is True, "Actual zero-target verifier confirmation is required")
        after = protected_snapshot(root, manifest)
        require(before == after, "Protected source bytes changed")
        record["protected_source_after"] = after
        record["status"] = "PASSED" if exit_code == 0 else "FAILED"
    except BaseException as error:
        if isinstance(error, KeyboardInterrupt):
            raise
        record["error"] = {"type": type(error).__name__, "message": str(error)}
        traceback.print_exc()
        exit_code = 1
    finally:
        if stage == "full_suite" and guard is None and "full_suite_guard" in sys.modules:
            try:
                guard = sys.modules["full_suite_guard"].finalize()
            except Exception as error:
                record["guard_finalize_error"] = {"type": type(error).__name__, "message": str(error)}
        record["guard"] = guard
        record["actual_wrapper_exit_code"] = exit_code
        record["native_mathematical_acceptance"] = False
        write_json(evidence / "stage-result.json", record)
    return exit_code


def stop(child_process):
    if child_process.poll() is not None:
        return
    try:
        os.killpg(child_process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        child_process.wait(timeout=TERM_SECONDS)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child_process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child_process.wait(timeout=KILL_SECONDS)


def parent(root, evidence):
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
            and os.environ.get("GITHUB_REF") == BRANCH, "Exact isolated Actions context is required")
    require(evidence.is_absolute() and evidence == evidence.resolve()
            and not evidence.is_relative_to(root), "Evidence must be outside the checkout")
    require(evidence.lstat().st_uid == os.getuid()
            and stat.S_IMODE(evidence.lstat().st_mode) == 0o700, "Evidence ownership or mode differs")
    manifest, manifest_pin = load_manifest()
    run = evidence / "maintenance"
    run.mkdir(mode=0o700)
    home, temporary = run / "home", run / "tmp"
    home.mkdir(mode=0o700)
    temporary.mkdir(mode=0o700)
    environment = clean_environment(home, temporary)
    binding = preflight(root, manifest, environment)
    reused_tests = bind_prior_test_evidence(root, manifest, binding, environment)
    write_json(run / "test-reuse-binding.json", reused_tests)
    reused_tests_pin = identity(run / "test-reuse-binding.json")
    executable_pins = {}
    for name in ("git", "jq", "cc", "bash"):
        located = shutil.which(name, path=environment["PATH"])
        require(located is not None, "Required maintenance fixture executable is absent: " + name)
        resolved = Path(located).resolve()
        require(resolved.is_relative_to(Path("/usr/bin")) or resolved.is_relative_to(Path("/bin")),
                "Unexpected fixture executable location: " + name)
        executable_pins[name] = {"path": str(resolved), **identity(resolved)}
    executable_pins["python"] = {"path": str(Path(sys.executable).resolve()), **identity(Path(sys.executable).resolve())}
    require(all(shutil.which(name, path=environment["PATH"]) is None
                for name in ("lean", "lake", "lean4checker")),
            "Real Lean tools must be absent from the isolated base PATH")
    write_json(run / "preflight.json", {"schema": SCHEMA + ".preflight", "binding": binding,
               "manifest": manifest_pin, "executables": executable_pins, "stages": [row[0] for row in STAGES],
               "previously_passed_full_test_count": len(manifest["full_suite"]["expected_test_ids"]),
               "tests_invoked_by_this_run": 0, "test_reuse_binding": reused_tests_pin,
               "whole_seconds": WHOLE_SECONDS, "stage_seconds": STAGE_SECONDS,
               "provider": {key: os.environ[key] for key in common.PROVIDER_KEYS},
               "native_mathematical_acceptance": False})
    started_all = time.monotonic()
    outcomes, outputs = [], None
    for stage, script, flags in STAGES:
        directory = run / stage
        directory.mkdir(mode=0o700)
        stage_tmp = directory / "tmp"
        stage_tmp.mkdir(mode=0o700)
        stage_environment = {**environment, "TMPDIR": str(stage_tmp)}
        if stage == "full_suite":
            del stage_environment["GIT_SSH_COMMAND"]
            isolated_git_config = directory / "empty.gitconfig"
            descriptor = os.open(isolated_git_config, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            os.close(descriptor)
            stage_environment["GIT_CONFIG_GLOBAL"] = str(isolated_git_config)
        available = WHOLE_SECONDS - (time.monotonic() - started_all)
        require(available > 0, "Whole maintenance timeout expired before the next stage")
        limit = min(STAGE_SECONDS, available)
        argv = [sys.executable, "-I", "-B", str(Path(__file__).resolve()),
                "--root", str(root), "--evidence", str(directory), "--child", "--stage", stage]
        logical = ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"] \
            if stage == "full_suite" else ["python3", "-B", script, *flags,
                *([manifest["candidate"]["parent"]] if stage == "changed_verifier" else [])]
        write_json(directory / "command.json", {"actual_argv": argv, "unchanged_gate_equivalent": logical,
                   "cwd": str(root), "environment": stage_environment, "timeout_seconds": limit,
                   "invocation_count": 1, "automatic_retry": False})
        child_process, timed_out, error = None, False, None
        stage_start = time.monotonic()
        stdout_path, stderr_path = directory / "stdout.raw", directory / "stderr.raw"
        with stdout_path.open("xb") as stdout, stderr_path.open("xb") as stderr:
            os.chmod(stdout_path, 0o600)
            os.chmod(stderr_path, 0o600)
            try:
                child_process = subprocess.Popen(argv, cwd=root, env=stage_environment,
                    stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr, start_new_session=True)
                try:
                    child_process.wait(timeout=limit)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    stop(child_process)
            except BaseException as raised:
                error = {"type": type(raised).__name__, "message": str(raised)}
                if child_process is not None:
                    stop(child_process)
            finally:
                stdout.flush()
                stderr.flush()
                os.fsync(stdout.fileno())
                os.fsync(stderr.fileno())
        result, result_pin = None, None
        if (directory / "stage-result.json").is_file():
            raw, result_pin = common.read_regular(directory / "stage-result.json")
            result = common.decode(raw)
        after = protected_snapshot(root, manifest)
        passed = (error is None and not timed_out and child_process is not None
                  and child_process.returncode == 0 and isinstance(result, dict)
                  and result.get("status") == "PASSED" and after == binding["protected_sources"])
        outcome = {"schema": SCHEMA + ".outer-stage-outcome", "stage": stage,
                   "status": "PASSED" if passed else "FAILED",
                   "actual_child_returncode": None if child_process is None else child_process.returncode,
                   "timed_out": timed_out, "error": error, "elapsed_seconds": time.monotonic() - stage_start,
                   "stdout": identity(stdout_path), "stderr": identity(stderr_path),
                   "stage_result": result_pin, "protected_source_after": after}
        write_json(directory / "outcome.json", outcome)
        outcomes.append(outcome)
        if stage == "catalog_write" and passed:
            outputs = result["research_catalog_OUTPUTS"]
        if stage == "catalog_check" and passed:
            require(result["research_catalog_OUTPUTS"] == outputs, "Canonical output inventory changed")
        if not passed:
            break
    changed = [name for name in git_read(root, ["diff", "--name-only", "--no-renames", "-z", "HEAD", "--"],
                                         environment).decode().split("\0") if name]
    untracked = [name for name in git_read(root, ["ls-files", "--others", "--exclude-standard", "-z"],
                                           environment).decode().split("\0") if name]
    allowed_output_change = outputs is not None and set(changed) <= set(outputs) and not untracked
    generated = []
    if outputs is not None:
        generated_root = run / "generated"
        generated_root.mkdir(mode=0o700)
        for name in outputs:
            raw, pin = common.read_regular(common.safe_member(root, name))
            destination = generated_root / name  # The existing source read validated this relative path.
            destination.parent.mkdir(parents=True, exist_ok=True)
            fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            with os.fdopen(fd, "wb") as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
            generated.append({"repository_path": name, "evidence_path": "generated/" + name,
                              "working_tree_identity": pin, "changed_from_candidate": name in changed})
        write_json(run / "generated-index.json", {
            "schema": SCHEMA + ".generated-index", "source_of_path_list": "research_catalog.OUTPUTS",
            "files": generated, "working_tree_changed_paths": changed, "untracked_paths": untracked,
            "allowed_output_change": allowed_output_change})
    accepted = len(outcomes) == len(STAGES) and all(item["status"] == "PASSED" for item in outcomes) \
        and allowed_output_change
    write_json(run / "result.json", {
        "schema": SCHEMA + ".overall-result",
        "status": "PASSED_CANONICAL_METADATA_WITH_BOUND_PRIOR_TESTS" if accepted else "FAILED_OR_INCOMPLETE_METADATA",
        "candidate": manifest["candidate"], "stage_outcomes": outcomes,
        "tests_invoked_by_this_run": 0, "test_reuse_binding": reused_tests_pin,
        "catalog_output_paths_from_live_generator": outputs, "generated_files": generated,
        "working_tree_changed_paths": changed, "untracked_paths": untracked,
        "allowed_output_change": allowed_output_change,
        "preservation_baseline_accounting_modified": False,
        "proof_inputs_or_controls_unchanged": allowed_output_change,
        "native_mathematical_acceptance": False, "automatic_publication": False,
        "qualification": "Actual canonical metadata outcomes on this exact working tree, with separately authenticated historical tests and zero test invocations here. Generated bytes require retention and a root-owned publication review."})
    return 0 if accepted else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--child", action="store_true")
    parser.add_argument("--stage", choices=[row[0] for row in STAGES])
    args = parser.parse_args()
    require(sys.flags.isolated == 1 and sys.flags.optimize == 0 and sys.dont_write_bytecode,
            "Use isolated Python with bytecode disabled and assertions enabled")
    if args.child:
        require(args.stage is not None, "Child stage is required")
        return child(args.root, args.evidence, args.stage)
    require(args.stage is None, "Only the parent chooses all required stages")
    return parent(args.root, args.evidence)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception:
        traceback.print_exc()
        raise SystemExit(1)
