#!/usr/bin/env python3
"""Run only the four pinned forward-census adapter inputs in a fresh test tree.

The checkout is a read-only control carrier. All fixture writes occur in an
owned RUNNER_TEMP tree. This driver performs no network or artifact requests.
"""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time
import traceback

BRANCH = "maintenance/subject-migration-checkpoint-transport-20261225"
REPOSITORY = "taco-jpg/p196-algorithm"
BUNDLE_PATH = "source_bundle.json"
CONTROL_PATHS = (
    ".github/workflows/adapter-tests.yml",
    "README.md",
    "scripts/run_adapter_tests.py",
    BUNDLE_PATH,
)
SOURCE_PATHS = (
    "research/prefixes/forward-invariant-census/src/install_generated_certificate.py",
    "research/prefixes/forward-invariant-census/src/compare_forward_sources.py",
    "tools/physical_migration.py",
    "tools/test_forward_census_adapters.py",
)
EXPECTED_BUNDLE = {"git_blob":"bf93a09897fe5443aa526eb183e8ad83c0f98b05","bytes":75530,"sha256":"f7b49f9d0688318a8bae4862ccd78c8c5c7e7749e2642204ea2d39f975c9d025"}
EXPECTED_FILES = {"research/prefixes/forward-invariant-census/src/install_generated_certificate.py":{"bytes":17836,"sha256":"cd36807adefa8d9ca091bebba4492813f450ee682f9976b474761fb80573066a","git_blob":"5bfddd27970b94d42ed62722b58ec6b208bb20bf"},"research/prefixes/forward-invariant-census/src/compare_forward_sources.py":{"bytes":3336,"sha256":"cc76bbac5a784091456681908f5b1982257ef8f906fc904806001401d258e50e","git_blob":"838f7cb47c900b8a8d884a42a9f24b30d6304e61"},"tools/physical_migration.py":{"bytes":18001,"sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece","git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"},"tools/test_forward_census_adapters.py":{"bytes":31943,"sha256":"f055293db0dc5b4d56cc16dcec540118e3d04711ba64c05f2b019f0a8d431753","git_blob":"394bb684309bfa2b01fb9fb4f9e238c9a86a6df3"}}
EXPECTED_TESTS = 18
CHILD_SECONDS = 180
WORK_SECONDS = 270
COMMAND_SECONDS = 5
CLEANUP_SECONDS = 5
MAX_STREAM = 4 * 1024 * 1024
MAX_RESULT = 128 * 1024
MAX_BUNDLE = 512 * 1024
MAX_WIRE = 16 * 1024 * 1024
RAW_CHUNK = 6144
FILE_MARKER = "P196_ADAPTER_TEST_FILE_V1 "
RESULT_MARKER = "P196_ADAPTER_TEST_RESULT_V1 "
OWNER_SCHEMA = "p196.isolated-forward-census-adapter-tests.owner.v1"
RESULT_SCHEMA = "p196.isolated-forward-census-adapter-tests.result.v1"
ALLOWED_EVIDENCE = {"owner.json", "stdout.txt", "stderr.txt", "result.json"}


class DriverError(Exception):
    pass


class Interrupted(BaseException):
    pass


def require(condition, message):
    if not condition:
        raise DriverError(message)


def deadline(signum, frame):
    raise Interrupted("Driver interrupted by signal " + str(signum))


def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        ).hexdigest(),
    }


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def strict_json(data):
    return json.loads(
        data.decode("utf-8", "strict"),
        object_pairs_hook=unique_object,
        parse_constant=lambda value: (_ for _ in ()).throw(DriverError("Nonfinite JSON number")),
    )


def canonical_absolute(value, label):
    require(isinstance(value, str) and value and "\0" not in value and "\\" not in value,
            "Invalid " + label)
    path = Path(value)
    require(path.is_absolute() and str(path) == value and ".." not in path.parts,
            "Noncanonical " + label)
    return path


def real_directory(path, label):
    current = Path(path.anchor)
    for part in path.parts[1:]:
        current = current / part
        st = current.lstat()
        require(stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode),
                "Non-directory or symlink in " + label)
    require(path.resolve() == path, "Resolved " + label + " differs")
    return path


def stable_read(path, limit, mode=None):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1,
                "Input is not a singly linked regular file")
        require(before.st_size <= limit, "Input exceeds its byte limit")
        if mode is not None:
            require(stat.S_IMODE(before.st_mode) == mode, "Input mode differs")
        chunks = []
        remaining = limit + 1
        while remaining:
            chunk = os.read(fd, min(65536, remaining))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        data = b"".join(chunks)
        after = os.fstat(fd)
        named = path.lstat()
        fields = ("st_dev", "st_ino", "st_size", "st_mode", "st_nlink", "st_mtime_ns", "st_ctime_ns")
        require(len(data) <= limit and len(data) == before.st_size,
                "Input length changed or exceeds its limit")
        require(all(getattr(before, field) == getattr(after, field) == getattr(named, field)
                    for field in fields), "Input changed during read")
        return data
    finally:
        os.close(fd)


def write_new(path, data, mode=0o600):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        os.fchmod(fd, mode)
        view = memoryview(data)
        while view:
            written = os.write(fd, view)
            require(written > 0, "Short output write")
            view = view[written:]
        os.fsync(fd)
    finally:
        os.close(fd)


def owned_directory(path):
    path.mkdir(mode=0o700)
    require(stat.S_IMODE(path.lstat().st_mode) == 0o700,
            "Owned directory mode differs")
    real_directory(path, "owned directory")


def source_parent(root, relative):
    pure = PurePosixPath(relative)
    require(str(pure) == relative and not pure.is_absolute() and ".." not in pure.parts
            and "\\" not in relative and "\0" not in relative, "Unsafe source path")
    current = root
    for part in pure.parts[:-1]:
        current = current / part
        if not current.exists():
            current.mkdir(mode=0o700)
        require(stat.S_ISDIR(current.lstat().st_mode)
                and not current.is_symlink(), "Unsafe source directory")
    return root.joinpath(*pure.parts)


def minimal_environment(temporary, git_template):
    # Do not forward HOME, CODEX_HOME, GitHub credentials, proxy configuration,
    # inherited Git overrides, PYTHONPATH, or action runtime credentials.
    return {
        "PATH": str(Path(sys.executable).resolve().parent) + ":/usr/bin:/bin",
        "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8",
        "TMPDIR": str(temporary),
        "PYTHONDONTWRITEBYTECODE": "1",
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_TERMINAL_PROMPT": "0",
        "GIT_ASKPASS": "/bin/false",
        "SSH_ASKPASS": "/bin/false",
        "GIT_TEMPLATE_DIR": str(git_template),
        "GIT_ALLOW_PROTOCOL": "",
        "GIT_PROTOCOL_FROM_USER": "0",
        "GIT_OPTIONAL_LOCKS": "0",
        "GIT_CONFIG_COUNT": "4",
        "GIT_CONFIG_KEY_0": "core.hooksPath",
        "GIT_CONFIG_VALUE_0": "/dev/null",
        "GIT_CONFIG_KEY_1": "commit.gpgsign",
        "GIT_CONFIG_VALUE_1": "false",
        "GIT_CONFIG_KEY_2": "tag.gpgSign",
        "GIT_CONFIG_VALUE_2": "false",
        "GIT_CONFIG_KEY_3": "protocol.allow",
        "GIT_CONFIG_VALUE_3": "never",
    }


def local_git(root, arguments, environment):
    git = shutil.which("git", path="/usr/bin:/bin")
    require(git is not None, "Local Git is unavailable")
    completed = subprocess.run(
        [git, "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null"] + arguments,
        cwd=root, env=environment, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=COMMAND_SECONDS,
        check=False,
    )
    require(completed.returncode == 0, "Read-only checkout Git check failed")
    require(len(completed.stdout) <= 1024 * 1024 and len(completed.stderr) <= 65536,
            "Checkout Git output exceeds its bound")
    return completed.stdout


def checkout_snapshot(root, expected_head, environment):
    real_directory(root, "control checkout")
    require(local_git(root, ["rev-parse", "--show-toplevel"], environment).decode("utf-8").strip()
            == str(root), "Unexpected checkout root")
    head = local_git(root, ["rev-parse", "--verify", "HEAD"], environment).decode("ascii").strip()
    require(head == expected_head, "Checkout HEAD differs from GITHUB_SHA")
    tree = local_git(root, ["rev-parse", "HEAD^{tree}"], environment).decode("ascii").strip()
    require(re.fullmatch(r"[0-9a-f]{40}", tree) is not None, "Invalid checkout tree")
    require(local_git(root, ["status", "--porcelain=v1", "--untracked-files=all"], environment) == b"",
            "Control checkout is not clean")
    indexed = {}
    for row in local_git(root, ["ls-files", "--stage", "-z"], environment).split(b"\0"):
        if not row:
            continue
        header, raw_name = row.split(b"\t", 1)
        mode, blob, stage = header.decode("ascii").split(" ")
        name = raw_name.decode("utf-8", "strict")
        require(name not in indexed and mode == "100644" and stage == "0"
                and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unsupported control index entry")
        indexed[name] = blob
    require(set(indexed) == set(CONTROL_PATHS),
            "Control tree is not the exact four-file test carrier")
    entries = {}
    for name in CONTROL_PATHS:
        current = root
        for part in PurePosixPath(name).parts[:-1]:
            current = current / part
            real_directory(current, "control input parent")
        data = stable_read(root / name, MAX_BUNDLE, 0o644)
        observed = identity(data)
        require(observed["git_blob"] == indexed[name], "Control input differs from its Git index")
        entries[name] = {"mode": "100644", **observed}
    return {"head": head, "tree": tree, "files": entries, "clean": True}


def validate_bundle(root):
    data = stable_read(root / BUNDLE_PATH, MAX_BUNDLE, 0o644)
    require(identity(data) == EXPECTED_BUNDLE, "Exact source bundle identity differs")
    bundle = strict_json(data)
    require(set(bundle) == {"schema", "expected_test_count", "files"},
            "Unexpected source-bundle fields")
    require(bundle["schema"] == "p196.forward-census-adapter-test-source-bundle.v1",
            "Source-bundle schema differs")
    require(type(bundle["expected_test_count"]) is int
            and bundle["expected_test_count"] == EXPECTED_TESTS and EXPECTED_TESTS > 0,
            "Expected test count is not the finalized positive count")
    require(isinstance(bundle["files"], list) and len(bundle["files"]) == 4,
            "Source bundle must contain exactly four files")
    sources = {}
    for name, row in zip(SOURCE_PATHS, bundle["files"]):
        require(isinstance(row, dict)
                and set(row) == {"path", "mode", "bytes", "sha256", "git_blob", "complete_utf8"},
                "Unexpected source-bundle record fields")
        require(row["path"] == name and row["mode"] == "100644",
                "Source path, order or mode differs")
        require(type(row["bytes"]) is int and row["bytes"] >= 1
                and isinstance(row["complete_utf8"], str), "Invalid source body")
        content = row["complete_utf8"].encode("utf-8", "strict")
        expected = EXPECTED_FILES[name]
        require({key: row[key] for key in ("bytes", "sha256", "git_blob")} == expected
                and identity(content) == expected, "Source body identity differs")
        sources[name] = content
    return sources


def source_snapshot(root):
    found = set()
    for current, directories, files in os.walk(root, followlinks=False):
        for name in directories:
            require(not (Path(current) / name).is_symlink(), "Symlink in isolated source tree")
        for name in files:
            path = Path(current) / name
            relative = path.relative_to(root).as_posix()
            require(relative in SOURCE_PATHS and relative not in found,
                    "Unexpected isolated source file")
            found.add(relative)
    require(found == set(SOURCE_PATHS), "Isolated source inventory differs")
    result = {}
    for name in SOURCE_PATHS:
        data = stable_read(root / name, MAX_BUNDLE, 0o644)
        require(identity(data) == EXPECTED_FILES[name], "Isolated source changed")
        result[name] = {"mode": "100644", **identity(data)}
    return result


def child_limits():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_STREAM, MAX_STREAM))


def group_exists(process):
    try:
        os.killpg(process.pid, 0)
        return True
    except ProcessLookupError:
        return False


def clean_group(process):
    result = {"term_sent": False, "kill_sent": False, "group_gone": False}
    if group_exists(process):
        os.killpg(process.pid, signal.SIGTERM)
        result["term_sent"] = True
        until = time.monotonic() + CLEANUP_SECONDS
        while group_exists(process) and time.monotonic() < until:
            process.poll()
            time.sleep(0.05)
        if group_exists(process):
            os.killpg(process.pid, signal.SIGKILL)
            result["kill_sent"] = True
    try:
        process.wait(timeout=CLEANUP_SECONDS)
    except subprocess.TimeoutExpired:
        raise DriverError("Test process did not terminate after cleanup")
    until = time.monotonic() + CLEANUP_SECONDS
    while group_exists(process) and time.monotonic() < until:
        time.sleep(0.05)
    result["group_gone"] = not group_exists(process)
    require(result["group_gone"], "Test process group remains after cleanup")
    return result


def run_tests(source, evidence, environment, report):
    command = [
        sys.executable, "-I", "-B", "-m", "unittest", "discover",
        "-s", "tools", "-p", "test_forward_census_adapters.py", "-v",
    ]
    report["command"] = command
    report["cwd"] = str(source)
    report["child_timeout_seconds"] = CHILD_SECONDS
    started = time.monotonic()
    process = None
    out_fd = os.open(evidence / "stdout.txt", os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW)
    err_fd = os.open(evidence / "stderr.txt", os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW)
    try:
        process = subprocess.Popen(
            command, cwd=source, env=environment, stdin=subprocess.DEVNULL,
            stdout=out_fd, stderr=err_fd, start_new_session=True,
            preexec_fn=child_limits,
        )
        report["child_pid"] = process.pid
        report["source_tests_executed"] = True
        while process.poll() is None:
            if time.monotonic() - started > CHILD_SECONDS:
                report["timed_out"] = True
                raise DriverError("Adapter test child exceeded 180 seconds")
            time.sleep(0.05)
        report["returncode"] = process.returncode
        # A surviving descendant is a failure even if the test leader exited 0.
        if group_exists(process):
            report["surviving_group_after_leader_exit"] = True
            raise DriverError("Test leader exited with a surviving process group")
    finally:
        cleanup_error = None
        try:
            if process is not None:
                report["cleanup"] = clean_group(process)
                report["returncode"] = process.returncode
        except BaseException as error:
            cleanup_error = error
            report["cleanup_error"] = {"type": type(error).__name__, "message": str(error)[:8192]}
        finally:
            os.fsync(out_fd)
            os.fsync(err_fd)
            os.close(out_fd)
            os.close(err_fd)
            report["elapsed_seconds"] = time.monotonic() - started
        if cleanup_error is not None:
            raise cleanup_error


def observed_count(stderr, returncode):
    text = stderr.decode("utf-8", "strict")
    matches = list(re.finditer(r"(?m)^Ran ([0-9]+) tests? in ([0-9]+(?:\.[0-9]+)?)s$", text))
    require(len(matches) == 1, "Unittest did not emit one complete test-count summary")
    count = int(matches[0].group(1))
    suffix = text[matches[0].end():].strip()
    require(returncode == 0 and suffix == "OK", "Unittest did not finish with unqualified OK")
    require(count == EXPECTED_TESTS and count > 0, "Actual executed test count differs")
    require(re.search(r"(?m)\.\.\. skipped(?: |$)", text) is None,
            "Skipped tests are not accepted")
    return count


def evidence_frames(files):
    lines = []
    files_metadata = []
    for file_index, (name, data) in enumerate(files):
        observed = identity(data)
        count = max(1, (len(data) + RAW_CHUNK - 1) // RAW_CHUNK)
        files_metadata.append({"path": name, "filesystem_mode": "0600", **observed, "parts": count})
        for part in range(count):
            chunk = data[part * RAW_CHUNK:(part + 1) * RAW_CHUNK]
            frame = {
                "schema": "p196.adapter-test-file-frame.v1",
                "file_index": file_index,
                "file_count": len(files),
                "path": name,
                "filesystem_mode": "0600",
                **observed,
                "encoding": "base64",
                "part_index": part,
                "part_count": count,
                "byte_offset": part * RAW_CHUNK,
                "chunk_bytes": len(chunk),
                "data": base64.b64encode(chunk).decode("ascii"),
            }
            line = FILE_MARKER + json.dumps(frame, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
            require(len(line.encode("ascii")) <= 12000, "Evidence frame exceeds line bound")
            lines.append(line)
    require(sum(len(line) + 1 for line in lines) <= MAX_WIRE, "Evidence frames exceed wire bound")
    return lines, files_metadata


def main():
    os.umask(0o077)
    start = time.monotonic()
    evidence = source = workspace = environment = None
    before = sources_before = None
    report = {
        "schema": RESULT_SCHEMA,
        "status": "FAILED",
        "expected_test_count": EXPECTED_TESTS,
        "actual_test_count": None,
        "bundle": EXPECTED_BUNDLE,
        "returncode": None,
        "timed_out": False,
        "errors": [],
        "source_tests_executed": False,
        "native_execution": False,
        "canonical_application": False,
        "original_artifact_requests": 0,
        "driver_network_requests": 0,
        "repository_writes": False,
        "fixture_scope": "Fresh owned RUNNER_TEMP tree; local Git fixtures only",
    }
    signal.signal(signal.SIGALRM, deadline)
    signal.signal(signal.SIGTERM, deadline)
    signal.signal(signal.SIGINT, deadline)
    signal.alarm(WORK_SECONDS)
    try:
        require(len(sys.argv) == 1, "This driver accepts no selectors or arguments")
        require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only push execution is permitted")
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Repository differs")
        require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Trigger ref differs")
        head = os.environ.get("GITHUB_SHA", "")
        run_id = os.environ.get("GITHUB_RUN_ID", "")
        attempt = os.environ.get("GITHUB_RUN_ATTEMPT", "")
        require(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "Invalid GITHUB_SHA")
        require(re.fullmatch(r"[1-9][0-9]*", run_id) is not None
                and re.fullmatch(r"[1-9][0-9]*", attempt) is not None, "Invalid execution IDs")
        runner_temp = real_directory(canonical_absolute(os.environ.get("RUNNER_TEMP"), "RUNNER_TEMP"),
                                     "RUNNER_TEMP")
        workspace = real_directory(canonical_absolute(os.environ.get("GITHUB_WORKSPACE"), "GITHUB_WORKSPACE"),
                                   "GITHUB_WORKSPACE")
        expected_evidence = runner_temp / ("forward-census-adapter-evidence-" + run_id + "-" + attempt)
        require(os.environ.get("P196_TEST_EVIDENCE") == str(expected_evidence),
                "Evidence path differs from the exact runtime-owned location")
        work = runner_temp / ("forward-census-adapter-work-" + run_id + "-" + attempt)
        require(not work.is_relative_to(workspace) and not workspace.is_relative_to(work)
                and not expected_evidence.is_relative_to(workspace),
                "Work or evidence overlaps the control checkout")
        owned_directory(expected_evidence)
        evidence = expected_evidence
        owner = {
            "schema": OWNER_SCHEMA, "repository": REPOSITORY, "event": "push",
            "ref": "refs/heads/" + BRANCH, "head": head,
            "run_id": run_id, "run_attempt": attempt,
            "evidence": str(evidence), "work": str(work),
        }
        write_new(evidence / "owner.json", json_bytes(owner))
        write_new(evidence / "stdout.txt", b"")
        write_new(evidence / "stderr.txt", b"")
        report["execution"] = owner
        report["python_version"] = sys.version
        require(sys.version_info[:2] == (3, 12), "The isolated suite requires the reviewed Python 3.12 target")
        owned_directory(work)
        temporary = work / "tmp"
        template = work / "empty-git-template"
        source = work / "source"
        for directory in (temporary, template, source):
            owned_directory(directory)
        environment = minimal_environment(temporary, template)
        before = checkout_snapshot(workspace, head, environment)
        report["checkout_before"] = before
        sources = validate_bundle(workspace)
        for name in SOURCE_PATHS:
            write_new(source_parent(source, name), sources[name], 0o644)
        sources_before = source_snapshot(source)
        report["sources_before"] = sources_before
        run_tests(source, evidence, environment, report)
    except BaseException as error:
        report["errors"].append({
            "type": type(error).__name__,
            "message": str(error)[:8192],
            "traceback": traceback.format_exc()[-32768:],
        })
    finally:
        signal.alarm(0)
        for label, action in (
            ("checkout_after", lambda: checkout_snapshot(workspace, report["execution"]["head"], environment)),
            ("sources_after", lambda: source_snapshot(source)),
        ):
            if (label == "checkout_after" and before is None) or (label == "sources_after" and sources_before is None):
                continue
            try:
                value = action()
                report[label] = value
                require(value == (before if label == "checkout_after" else sources_before),
                        label + " differs from the exact preimage")
            except BaseException as error:
                report["errors"].append({"type": type(error).__name__, "message": label + ": " + str(error)[:8192]})
        report["elapsed_seconds"] = time.monotonic() - start

    if evidence is None:
        terminal = {
            "schema": "p196.adapter-test-terminal.v1",
            "status": "FAILED_BEFORE_OWNED_EVIDENCE",
            "exit_code": 1,
            "complete_frames": False,
            "errors": report["errors"],
        }
        print(RESULT_MARKER + json.dumps(terminal, sort_keys=True, separators=(",", ":"), ensure_ascii=True), flush=True)
        return 1
    try:
        stdout = stable_read(evidence / "stdout.txt", MAX_STREAM, 0o600)
        stderr = stable_read(evidence / "stderr.txt", MAX_STREAM, 0o600)
        report["stdout"] = identity(stdout)
        report["stderr"] = identity(stderr)
        if len(stdout) == MAX_STREAM or len(stderr) == MAX_STREAM:
            report["errors"].append({"type": "OutputLimit", "message": "A child stream reached its file-size limit"})
        try:
            report["actual_test_count"] = observed_count(stderr, report["returncode"])
        except BaseException as error:
            report["errors"].append({"type": type(error).__name__, "message": str(error)[:8192]})
        if not report["errors"]:
            report["status"] = "PASSED_ISOLATED_ADAPTER_TESTS"
        result = json_bytes(report)
        require(len(result) <= MAX_RESULT, "Result JSON exceeds its bound")
        lines, files_metadata = evidence_frames([
            ("stdout.txt", stdout), ("stderr.txt", stderr), ("result.json", result),
        ])
        write_new(evidence / "result.json", result)
        require(stable_read(evidence / "result.json", MAX_RESULT, 0o600) == result,
                "Result readback differs")
        for line in lines:
            print(line, flush=True)
        exit_code = 0 if report["status"] == "PASSED_ISOLATED_ADAPTER_TESTS" else 1
        terminal = {
            "schema": "p196.adapter-test-terminal.v1",
            "status": report["status"],
            "exit_code": exit_code,
            "actual_test_count": report["actual_test_count"],
            "expected_test_count": EXPECTED_TESTS,
            "complete_frames": True,
            "files": files_metadata,
            "bundle": EXPECTED_BUNDLE,
            "execution": report["execution"],
            "native_execution": False,
            "canonical_application": False,
        }
        print(RESULT_MARKER + json.dumps(terminal, sort_keys=True, separators=(",", ":"), ensure_ascii=True), flush=True)
        return exit_code
    except BaseException as error:
        terminal = {
            "schema": "p196.adapter-test-terminal.v1",
            "status": "FAILED_EVIDENCE_FINALIZATION",
            "exit_code": 1,
            "complete_frames": False,
            "error_type": type(error).__name__,
            "error": str(error)[:8192],
        }
        print(RESULT_MARKER + json.dumps(terminal, sort_keys=True, separators=(",", ":"), ensure_ascii=True), flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
