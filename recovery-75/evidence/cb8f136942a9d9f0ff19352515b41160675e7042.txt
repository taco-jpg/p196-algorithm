#!/usr/bin/env python3
"""Bounded real Python/Git tests for exact historical-origin maintenance."""
from pathlib import Path
import argparse
import base64
import hashlib
import importlib.util
import io
import json
import os
import resource
import signal
import stat
import subprocess
import sys
import time
import traceback
import unittest

CONTRACT_PIN = {"bytes":5379,"sha256":"e9ae77611655a74fd66c2c10ed89bac320c45e4621f7531b586b158d644ad0c6","git_blob":"565eb4ce472fc0e5811ad69c9e69986f7f0a6dce"}
PACKAGE = Path(__file__).resolve().parent
_STARTING_CHILD = False
_PENDING_SIGNAL = None

def need(value, label):
    if not value:
        raise ValueError(label)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def strict(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON field")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

def atomic(path, value):
    path = Path(path)
    raw = encoded(value)
    need(len(raw) <= 16777216, "Bounded complete JSON report")
    temporary = path.with_name(path.name + ".pending")
    with temporary.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    temporary.replace(path)

def safe_name(value):
    need(type(value) is str and value and not value.startswith("/")
         and "\\" not in value and all(part not in ("", ".", "..", ".git")
                                       for part in value.split("/"))
         and not any(ord(c) < 32 or ord(c) == 127 for c in value),
         "Ordinary exact source path")
    return value

def file_pin(path, maximum=67108864):
    path = Path(path).absolute()
    need(not any(p.is_symlink() for p in [path, *path.parents]), "No file or ancestor symlink")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_size <= maximum,
         "Bounded ordinary file")
    stamp = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        need(stamp(os.fstat(fd)) == stamp(before), "File unchanged before open")
        sha = hashlib.sha256()
        blob = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
        size = 0
        while True:
            block = os.read(fd, 1048576)
            if not block:
                break
            size += len(block)
            need(size <= maximum, "File grew beyond its bound")
            sha.update(block)
            blob.update(block)
        need(size == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), "Stable whole file")
        return {"bytes": size, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest()}
    finally:
        os.close(fd)

def controls(manifest_sha, root_sha):
    raw = (PACKAGE / "control_manifest.json").read_bytes()
    need(len(raw) <= 1048576 and hashlib.sha256(raw).hexdigest() == manifest_sha,
         "Whole externally selected control manifest")
    document = strict(raw)
    names = {"run_tests.py", "export_diagnostics.py", "contract.json", "root_binding.json"}
    need(type(document) is dict and set(document) == {"schema", "files"}
         and document["schema"] == "p196.historical-origins.controls.v1"
         and set(document["files"]) == names, "Complete selected control domain")
    actual = {name: file_pin(PACKAGE / name) for name in sorted(names)}
    need(actual == document["files"] and actual["contract.json"] == CONTRACT_PIN,
         "All exact control bytes")
    root_raw = (PACKAGE / "root_binding.json").read_bytes()
    need(hashlib.sha256(root_raw).hexdigest() == root_sha, "Exact external Root binding")
    return actual, strict((PACKAGE / "contract.json").read_bytes()), strict(root_raw)

def git_environment():
    environment = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    environment.update(GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1",
                       GIT_OPTIONAL_LOCKS="0", GIT_ALLOW_PROTOCOL="",
                       GIT_PROTOCOL_FROM_USER="0", GIT_TERMINAL_PROMPT="0",
                       GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                       GIT_CONFIG_SYSTEM=os.devnull)
    return environment

def git(root, arguments, seconds=15):
    result = subprocess.run(
        ["git", "--no-replace-objects", "--no-lazy-fetch", "--no-optional-locks",
         "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null",
         *arguments], cwd=root, env=git_environment(),
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=seconds, check=True)
    need(len(result.stdout) <= 16777216 and len(result.stderr) <= 16777216,
         "Bounded complete Git observation")
    return result.stdout

def snapshot(root, binding, contract):
    commit = git(root, ["rev-parse", "--verify", "HEAD^{commit}"]).decode().strip()
    tree = git(root, ["rev-parse", "--verify", "HEAD^{tree}"]).decode().strip()
    tools = git(root, ["rev-parse", "--verify", "HEAD:tools"]).decode().strip()
    need((commit, tree, tools) == (binding["source"]["commit"], binding["source"]["tree"],
                                 binding["source"]["tools_tree"]), "Exact selected source commit/root/tools")
    raw = git(root, ["ls-tree", "-r", "-l", "-z", "--full-tree", "HEAD", "--", "tools"], 30)
    rows = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        metadata, encoded_path = record.split(b"\t", 1)
        mode, kind, blob, size = metadata.decode("ascii").split()
        name = safe_name(encoded_path.decode("utf-8"))
        need(name.startswith("tools/") and name not in rows and kind == "blob"
             and mode in contract["allowed_source_modes"] and size.isdigit(),
             "Exact complete ordinary tools leaf")
        path = root / name
        identity = file_pin(path)
        actual_mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
        need(identity["git_blob"] == blob and identity["bytes"] == int(size)
             and actual_mode == mode, "Actual tools blob/size/executable-mode parity")
        rows[name] = {"mode": mode, "identity": identity}
    observed = set()
    for directory, directories, names in os.walk(root / "tools", followlinks=False):
        for name in directories:
            need(not (Path(directory) / name).is_symlink(), "No tools directory symlink")
        for name in names:
            path = Path(directory) / name
            need(not path.is_symlink() and path.is_file(), "Ordinary tools filesystem leaf")
            observed.add(path.relative_to(root).as_posix())
    need(observed == set(rows), "Whole tracked and filesystem tools domains agree")
    need(sum(row["identity"]["bytes"] for row in rows.values()) <= 536870912,
         "Bounded complete tools source bytes")
    for name, expected in contract["source_pins"].items():
        need(name in rows and rows[name] == {"mode": "100644", "identity": expected},
             "Exact operative origin source/test pin")
    status = git(root, ["status", "--porcelain=v1", "--untracked-files=all", "-z"])
    return {"commit": commit, "tree": tree, "tools_tree": tools, "files": rows,
            "file_count": len(rows), "whole_source_bytes": sum(x["identity"]["bytes"] for x in rows.values()),
            "native_tree_record": pin(raw), "working_status_base64": base64.b64encode(status).decode("ascii")}

def child(args):
    contract_raw = Path(args.contract).read_bytes()
    need(pin(contract_raw) == CONTRACT_PIN, "Exact child contract")
    contract = strict(contract_raw)
    root = Path(args.repo).resolve(strict=True)
    test_path = root / "tools/test_historical_origins.py"
    need(file_pin(test_path) == contract["source_pins"]["tools/test_historical_origins.py"],
         "Exact child test source")
    sys.path.insert(0, str(root / "tools"))
    name = contract["test_module"]
    spec = importlib.util.spec_from_file_location(name, test_path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    cls = getattr(module, contract["test_class"])
    need(issubclass(cls, unittest.TestCase), "Selected real unittest class")
    methods = sorted(n for n in dir(cls) if n.startswith("test"))
    need(methods == contract["methods"] and len(methods) == 36,
         "Complete exact36 case domain")
    class Result(unittest.TextTestResult):
        def __init__(self, *arguments, **keywords):
            super().__init__(*arguments, **keywords)
            self.rows = []
            self.by_id = {}
        def startTest(self, test):
            super().startTest(test)
            need(test._testMethodName in methods and test.id() not in self.by_id,
                 "Each selected method starts once")
            row = {"id": test.id(), "method": test._testMethodName, "status": "RUNNING",
                   "subtests": [], "started": time.monotonic()}
            self.rows.append(row)
            self.by_id[test.id()] = row
            print("HISTORICAL_ORIGIN_CASE " + json.dumps(
                {"method": row["method"], "event": "started"}, sort_keys=True), flush=True)
        def addSuccess(self, test):
            super().addSuccess(test)
            self.by_id[test.id()]["status"] = "PASSED"
        def addFailure(self, test, error):
            super().addFailure(test, error)
            self.by_id[test.id()].update(status="FAILURE", detail=self._exc_info_to_string(error, test))
        def addError(self, test, error):
            super().addError(test, error)
            self.by_id[test.id()].update(status="ERROR", detail=self._exc_info_to_string(error, test))
        def addSkip(self, test, reason):
            super().addSkip(test, reason)
            self.by_id[test.id()].update(status="SKIPPED", detail=reason)
        def addExpectedFailure(self, test, error):
            super().addExpectedFailure(test, error)
            self.by_id[test.id()].update(status="EXPECTED_FAILURE", detail=self._exc_info_to_string(error, test))
        def addUnexpectedSuccess(self, test):
            super().addUnexpectedSuccess(test)
            self.by_id[test.id()]["status"] = "UNEXPECTED_SUCCESS"
        def addSubTest(self, test, subtest, error):
            super().addSubTest(test, subtest, error)
            row = self.by_id[test.id()]
            entry = {"id": str(subtest), "status": "PASSED"}
            if error is not None:
                entry.update(status="FAILURE" if issubclass(error[0], test.failureException) else "ERROR",
                             detail=self._exc_info_to_string(error, test))
                row["status"] = entry["status"]
            row["subtests"].append(entry)
        def stopTest(self, test):
            row = self.by_id[test.id()]
            row["elapsed_seconds"] = time.monotonic() - row.pop("started")
            print("HISTORICAL_ORIGIN_CASE " + json.dumps(
                {"method": row["method"], "event": "finished", "status": row["status"]},
                sort_keys=True), flush=True)
            super().stopTest(test)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(cls)
    need(suite.countTestCases() == 36, "No loader omissions or extra tests")
    started = time.monotonic()
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=2, resultclass=Result,
                                    failfast=False, buffer=False).run(suite)
    imported = {}
    for module_name, loaded in tuple(sys.modules.items()):
        location = getattr(loaded, "__file__", None)
        if not location:
            continue
        path = Path(location).resolve()
        if path.is_relative_to(root):
            relative = path.relative_to(root).as_posix()
            need(relative.startswith("tools/") and path.suffix == ".py",
                 "Imported repository modules stay in exact tools source")
            imported[module_name] = {"path": relative, "identity": file_pin(path)}
    passed = (result.testsRun == 36 and len(result.rows) == 36
              and [row["method"] for row in result.rows] == methods
              and all(row["status"] == "PASSED" for row in result.rows)
              and result.wasSuccessful() and not result.skipped
              and not result.expectedFailures and not result.unexpectedSuccesses
              and not result.failures and not result.errors)
    git_version = subprocess.run(["git", "--version"], stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, check=True, timeout=15).stdout.decode().strip()
    report = {"schema": "p196.historical-origins.owned-cases.v1",
              "status": "PASSED" if passed else "FAILED", "methods": methods,
              "expected": 36, "tests_run": result.testsRun, "rows": result.rows,
              "failures": len(result.failures), "errors": len(result.errors),
              "skipped": len(result.skipped), "expected_failures": len(result.expectedFailures),
              "unexpected_successes": len(result.unexpectedSuccesses),
              "elapsed_seconds": time.monotonic() - started,
              "peak_rss_KiB": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
              "cpu_affinity": sorted(os.sched_getaffinity(0)),
              "python_version": sys.version, "git_version": git_version,
              "imported_repository_modules": imported,
              "contract": CONTRACT_PIN, "original_endpoint_requests": 0,
              "math_source_executed": False, "native_acceptance": None}
    atomic(Path(args.out), report)
    need(passed, "Every real case must pass without skips or expected failures")
    return 0

def child_environment(home, temporary):
    environment = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(home),
                   "TMPDIR": str(temporary), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                   "GIT_ALLOW_PROTOCOL": "", "GIT_PROTOCOL_FROM_USER": "0",
                   "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1",
                   "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull}
    return environment

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_CPU, (540, 540))
    os.umask(0o077)

def group_exists(pid):
    try:
        os.killpg(pid, 0)
        return True
    except ProcessLookupError:
        return False

def stop_group(process):
    if process is None:
        return
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=30)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError("Owned test process did not terminate") from error

def run_cases(root, evidence, workspace, contract):
    global _STARTING_CHILD
    process = None
    argv = [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--child",
            "--repo", str(root), "--out", str(evidence / "cases.json"),
            "--contract", str(PACKAGE / "contract.json")]
    started = time.monotonic()
    with (evidence / "cases.stdout").open("xb") as stdout, (evidence / "cases.stderr").open("xb") as stderr:
        try:
            _STARTING_CHILD = True
            try:
                process = subprocess.Popen(argv, cwd=workspace,
                    env=child_environment(workspace / "home", workspace / "tmp"),
                    stdout=stdout, stderr=stderr, stdin=subprocess.DEVNULL,
                    start_new_session=True, preexec_fn=child_limits)
            finally:
                _STARTING_CHILD = False
            if _PENDING_SIGNAL is not None:
                raise InterruptedError("Owned test startup interrupted: " + str(_PENDING_SIGNAL))
            while process.poll() is None:
                need(time.monotonic() - started < contract["limits"]["case_wall_seconds"],
                     "Whole selected test phase wall bound")
                need(stdout.tell() <= 16777216 and stderr.tell() <= 16777216,
                     "Complete test streams fit their exact bound")
                time.sleep(0.1)
            need(stdout.tell() <= 16777216 and stderr.tell() <= 16777216,
                 "Complete test stream bounds after exit")
            need(not group_exists(process.pid), "No surviving owned test process group")
            returncode = process.returncode
        finally:
            old_term = signal.signal(signal.SIGTERM, signal.SIG_IGN)
            old_alarm = signal.signal(signal.SIGALRM, signal.SIG_IGN)
            try:
                stop_group(process)
            finally:
                signal.signal(signal.SIGTERM, old_term)
                signal.signal(signal.SIGALRM, old_alarm)
    return {"argv": argv, "returncode": returncode, "elapsed_seconds": time.monotonic() - started,
            "stdout": file_pin(evidence / "cases.stdout", 16777216),
            "stderr": file_pin(evidence / "cases.stderr", 16777216)}

def parent(args):
    started = time.monotonic()
    source = Path(args.repo).resolve(strict=True)
    evidence = Path(args.evidence).absolute()
    temporary_root = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    need(evidence.is_relative_to(temporary_root) and not evidence.is_relative_to(source)
         and not any(p.is_symlink() for p in [evidence, *evidence.parents]),
         "External ordinary evidence directory")
    evidence.mkdir(mode=0o700, parents=False, exist_ok=False)
    report = {"schema": "p196.historical-origins.real-tests.v1",
              "status": "FAILED_OR_INCOMPLETE", "source": None, "provider": {},
              "expected_tests": 36, "phase": None, "cases": None, "errors": [],
              "source_unchanged": False, "controls_unchanged": False,
              "case_domain_complete": False, "original_endpoint_requests": 0,
              "math_source_executed": False, "native_acceptance": None,
              "full39_acceptance": None}
    before = binding = contract = control_before = None
    old_alarm = signal.getsignal(signal.SIGALRM)
    old_term = signal.getsignal(signal.SIGTERM)
    def interrupted(signum, frame):
        global _PENDING_SIGNAL
        if _STARTING_CHILD:
            _PENDING_SIGNAL = signum
            return
        raise TimeoutError("Owned driver interruption: " + str(signum))
    signal.signal(signal.SIGALRM, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    signal.alarm(1020)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
        resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
        resource.setrlimit(resource.RLIMIT_CPU, (1020, 1020))
        available = os.sched_getaffinity(0)
        need(bool(available), "Actual nonempty CPU affinity")
        os.sched_setaffinity(0, {min(available)})
        control_before, contract, binding = controls(args.manifest_sha256, args.root_sha256)
        atomic(evidence / "controls-before.json", control_before)
        fields = {"schema", "issuer", "selection_status", "repository", "source",
                  "source_actual", "source_review", "source_package", "contract",
                  "ci_base", "ci_actual", "native_providers", "expected_ci_head",
                  "expected_ci_parents", "expected_source_parents", "expected_run_number",
                  "expected_attempt", "workflow_name", "private_restore", "remote_ref_writes",
                  "original_Actions_endpoint_requests", "native_acceptance", "full39_acceptance"}
        need(type(binding) is dict and set(binding) == fields
             and binding["schema"] == "p196.historical-origins.Root-binding.v1"
             and binding["issuer"] == "Root"
             and binding["selection_status"] == "ROOT_SELECTED_HISTORICAL_ORIGIN_CASES"
             and binding["repository"] == "taco-jpg/p196-algorithm",
             "Genuine externally pinned exact Root selection")
        need(binding["source_package"] == contract["source_package"]
             and binding["contract"] == CONTRACT_PIN, "Exact selected source package and contract")
        need(type(binding["source"]) is dict
             and set(binding["source"]) == {"commit", "tree", "tools_tree", "files"}
             and binding["source"]["commit"] == contract["source_target_commit"]
             and binding["source"]["tree"] == contract["source_target_tree"]
             and binding["source"]["tools_tree"] == contract["source_target_tools_tree"]
             and type(binding["source"]["files"]) is int
             and binding["source"]["files"] == contract["source_target_files"],
             "Exact adopted maintenance source")
        need(binding["private_restore"] is False and binding["remote_ref_writes"] is False
             and binding["original_Actions_endpoint_requests"] == 0
             and type(binding["original_Actions_endpoint_requests"]) is int
             and binding["native_acceptance"] is None and binding["full39_acceptance"] is None,
             "Read-only fixture scope without other acceptance")
        need(os.environ.get("GITHUB_ACTIONS") == "true"
             and source.is_relative_to(Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)),
             "Actual Actions checkout")
        provider = {name: os.environ.get(name) for name in
                    ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID",
                     "GITHUB_RUN_NUMBER", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW",
                     "GITHUB_EVENT_NAME", "GITHUB_JOB")}
        report["provider"] = provider
        need(provider["GITHUB_REPOSITORY"] == binding["repository"]
             and provider["GITHUB_REF"] == "refs/heads/organization/synthetic-migration-fixtures-01"
             and provider["GITHUB_EVENT_NAME"] == "push" and provider["GITHUB_JOB"] == "origins"
             and provider["GITHUB_WORKFLOW"] == binding["workflow_name"],
             "Exact existing-branch provider context")
        need(type(binding["expected_run_number"]) is int and binding["expected_run_number"] > 0
             and type(binding["expected_attempt"]) is int and binding["expected_attempt"] == 1
             and provider["GITHUB_RUN_NUMBER"] == str(binding["expected_run_number"])
             and provider["GITHUB_RUN_ATTEMPT"] == "1"
             and type(provider["GITHUB_RUN_ID"]) is str and provider["GITHUB_RUN_ID"].isdigit(),
             "Exact fresh run and attempt")
        control_repo = PACKAGE.parents[1]
        raw_commit = git(control_repo, ["cat-file", "commit", "HEAD"])
        commit_sha = hashlib.sha1(b"commit " + str(len(raw_commit)).encode() + b"\0" + raw_commit).hexdigest()
        parents = [line[7:].decode("ascii") for line in raw_commit.split(b"\n\n", 1)[0].splitlines()
                   if line.startswith(b"parent ")]
        need(commit_sha == provider["GITHUB_SHA"]
             and parents == binding["expected_ci_parents"]
             and parents == [binding["expected_ci_head"], binding["source"]["commit"]]
             and binding["expected_ci_head"] == binding["ci_base"]["commit"],
             "Actual CI commit retains the exact selected predecessor")
        source_commit_raw = git(source, ["cat-file", "commit", "HEAD"])
        source_sha = hashlib.sha1(b"commit " + str(len(source_commit_raw)).encode() + b"\0" + source_commit_raw).hexdigest()
        source_parents = [line[7:].decode("ascii") for line in source_commit_raw.split(b"\n\n", 1)[0].splitlines()
                          if line.startswith(b"parent ")]
        need(source_sha == binding["source"]["commit"]
             and source_parents == binding["expected_source_parents"]
             and source_parents == [contract["source_before"]["commit"]],
             "Actual source commit and exact parent")
        report["source"] = binding["source"]
        report["root_binding"] = file_pin(PACKAGE / "root_binding.json")
        report["source_actual"] = binding["source_actual"]
        before = snapshot(source, binding, contract)
        atomic(evidence / "source-before.json", before)
        workspace = temporary_root / "p196-historical-origin-tests-runtime"
        need(not workspace.exists() and not workspace.is_symlink(), "Exclusive owned test workspace")
        workspace.mkdir(mode=0o700)
        (workspace / "home").mkdir(mode=0o700)
        (workspace / "tmp").mkdir(mode=0o700)
        atomic(evidence / "result.json", report)
        report["phase"] = run_cases(source, evidence, workspace, contract)
        case_raw = (evidence / "cases.json").read_bytes()
        need(len(case_raw) <= 16777216, "Complete bounded real case report")
        cases = strict(case_raw)
        report["cases"] = pin(case_raw)
        need(cases["schema"] == "p196.historical-origins.owned-cases.v1"
             and cases["status"] == "PASSED" and cases["expected"] == 36
             and type(cases["tests_run"]) is int and cases["tests_run"] == 36
             and cases["methods"] == contract["methods"] and len(cases["rows"]) == 36
             and [row["method"] for row in cases["rows"]] == contract["methods"]
             and all(row["status"] == "PASSED" for row in cases["rows"])
             and all(type(cases[key]) is int and cases[key] == 0 for key in
                     ("failures", "errors", "skipped", "expected_failures", "unexpected_successes"))
             and report["phase"]["returncode"] == 0 and cases["contract"] == CONTRACT_PIN
             and len(cases["cpu_affinity"]) == 1,
             "All exact36 real cases pass without omissions or weakened outcomes")
        for item in cases["imported_repository_modules"].values():
            need(item["path"] in before["files"]
                 and item["identity"] == before["files"][item["path"]]["identity"],
                 "Every imported repository module belongs to the measured source")
        report["case_domain_complete"] = True
    except BaseException as error:
        report["errors"].append({"type": type(error).__name__, "message": str(error)})
        (evidence / "driver-error.txt").write_text(traceback.format_exc(), encoding="utf-8")
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
        try:
            if before is not None:
                after = snapshot(source, binding, contract)
                atomic(evidence / "source-after.json", after)
                report["source_unchanged"] = after == before
                need(report["source_unchanged"], "Complete source and working tree remain unchanged")
            if control_before is not None:
                control_after, after_contract, after_binding = controls(args.manifest_sha256, args.root_sha256)
                atomic(evidence / "controls-after.json", control_after)
                report["controls_unchanged"] = (control_after == control_before
                                                and after_contract == contract and after_binding == binding)
                need(report["controls_unchanged"], "Complete selected controls remain unchanged")
        except BaseException as error:
            report["errors"].append({"phase": "after", "type": type(error).__name__, "message": str(error)})
            with (evidence / "driver-error.txt").open("a", encoding="utf-8") as stream:
                stream.write(traceback.format_exc())
        report["elapsed_seconds"] = time.monotonic() - started
        report["peak_rss_KiB"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if (not report["errors"] and report["case_domain_complete"] and report["source_unchanged"]
                and report["controls_unchanged"] and report["elapsed_seconds"] <= 1020):
            report["status"] = "PASSED"
        atomic(evidence / "result.json", report)
        print("P196_HISTORICAL_ORIGIN_TEST_RESULT " + json.dumps(
            {"schema": report["schema"], "status": report["status"],
             "result": file_pin(evidence / "result.json"), "source": report["source"],
             "cases": report["cases"], "native_acceptance": None, "full39_acceptance": None},
            sort_keys=True), flush=True)
        signal.signal(signal.SIGALRM, old_alarm)
        signal.signal(signal.SIGTERM, old_term)
    return 0 if report["status"] == "PASSED" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", required=True)
    parser.add_argument("--evidence")
    parser.add_argument("--manifest-sha256")
    parser.add_argument("--root-sha256")
    parser.add_argument("--child", action="store_true")
    parser.add_argument("--out")
    parser.add_argument("--contract")
    args = parser.parse_args()
    if args.child:
        need(args.out and args.contract and not any(
            (args.evidence, args.manifest_sha256, args.root_sha256)), "Exact child invocation")
        return child(args)
    need(args.evidence and args.manifest_sha256 and args.root_sha256
         and not args.out and not args.contract, "Exact parent invocation")
    return parent(args)

if __name__ == "__main__":
    raise SystemExit(main())
