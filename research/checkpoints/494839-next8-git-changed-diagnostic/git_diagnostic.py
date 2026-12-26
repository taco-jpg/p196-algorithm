#!/usr/bin/env python3
"""Capture a NEW default-Git diagnostic on the exact original Next8 checkout.

No original stderr is reconstructed. No verifier, proof tool, cache, fixture,
parser, artifact download, Git configuration write, or operational ref is used.
"""
from __future__ import annotations
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import time
import traceback

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/494839-next8-git-changed-diagnostic"
WORKFLOW = ".github/workflows/ci-w20-next8-git-changed-diagnostic.yml"
SOURCE = "f1672fb9dffc930eb4d101c0a3d14687264724b1"
BASE = "feec303ae60bb0cd8115dd29ff167464c802e3e5"
EVIDENCE = "w20-next8-git-changed-diagnostic"
SCHEMA = "p196-next8-default-git-diagnostic-v1"
MEMORY = 6442450944
WALL_SECONDS = 120
MAX_STREAM_BYTES = 8 * 1024 * 1024
MAX_TOTAL_OUTPUT_BYTES = 16 * 1024 * 1024
MAX_INLINE_BYTES = 8192
MAX_RECEIPT_BYTES = 512 * 1024
COMMANDS = (
    ("git_version", ("--version",)),
    ("checkout_head", ("rev-parse", "--verify", "HEAD")),
    ("packed_window_config", ("config", "--get", "core.packedGitWindowSize")),
    ("packed_limit_config", ("config", "--get", "core.packedGitLimit")),
    ("delta_cache_config", ("config", "--get", "core.deltaBaseCacheLimit")),
    ("base_commit", ("rev-parse", "--verify", "-q", BASE + "^{commit}")),
    ("changed_paths", ("diff", "--name-only", "--no-renames", "-z", BASE, "--")),
    ("untracked_paths", ("ls-files", "--others", "--exclude-standard", "-z")),
)
CURRENT_CHILD = None


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def pin(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def regular(path, limit):
    require(path.is_absolute() and not path.is_symlink(), "Non-regular confined input")
    mode = path.stat().st_mode
    require(stat.S_ISREG(mode) and path.stat().st_size <= limit, "Input type or size differs")
    data = path.read_bytes()
    require(len(data) <= limit, "Input grew beyond its bound")
    return data


def write_new(path, data):
    with path.open("xb") as stream:
        stream.write(data)
    return dict(pin(data), path=path.name)


def stop_group(child, signum):
    if child is not None:
        try:
            os.killpg(child.pid, signum)
        except ProcessLookupError:
            pass


def interrupted(signum, frame):
    raise InterruptedError("Diagnostic interrupted by signal " + str(signum))


def output_record(path, observed, eof, omitted):
    raw = regular(path, MAX_STREAM_BYTES)
    return {
        **pin(raw), "path": path.name, "observed_bytes": observed,
        "complete": bool(eof and not omitted and len(raw) == observed),
        "inline_encoding": "base64",
        "inline_complete_content": base64.b64encode(raw).decode("ascii") if len(raw) <= MAX_INLINE_BYTES else None,
        "full_captured_bytes_in_local_output_file": True,
    }


def run_git(number, label, arguments, workspace, directory, deadline, total):
    global CURRENT_CHILD
    require((label, tuple(arguments)) in COMMANDS, "Command is outside the fixed read-only plan")
    require(time.monotonic() < deadline, "Whole diagnostic wall limit already reached")
    argv = ["git", "-C", str(workspace), *arguments]
    paths = {name: directory / ("%02d_%s.%s.bin" % (number, label, name))
             for name in ("stdout", "stderr")}
    handles = {name: path.open("xb") for name, path in paths.items()}
    selector = selectors.DefaultSelector()
    observed = {"stdout": 0, "stderr": 0}
    eof = {"stdout": False, "stderr": False}
    omitted = {"stdout": False, "stderr": False}
    started = time.monotonic()
    command_deadline = min(deadline, started + WALL_SECONDS)
    child = None
    stop_at = None
    reason = None
    error = None
    returncode = None
    try:
        child = subprocess.Popen(argv, cwd=str(workspace), stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, start_new_session=True)
        CURRENT_CHILD = child
        selector.register(child.stdout, selectors.EVENT_READ, "stdout")
        selector.register(child.stderr, selectors.EVENT_READ, "stderr")
        while selector.get_map():
            now = time.monotonic()
            if stop_at is None and now >= command_deadline:
                reason, stop_at = "WALL_TIMEOUT", now
                stop_group(child, signal.SIGTERM)
            if stop_at is not None and now - stop_at >= 1:
                stop_group(child, signal.SIGKILL)
            if stop_at is not None and now - stop_at >= 3:
                break
            for key, mask in selector.select(0.05):
                name = key.data
                block = os.read(key.fileobj.fileno(), 65536)
                if not block:
                    eof[name] = True
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                observed[name] += len(block)
                available = min(MAX_STREAM_BYTES - handles[name].tell(),
                                MAX_TOTAL_OUTPUT_BYTES - total["bytes"])
                kept = min(len(block), max(0, available))
                if kept:
                    handles[name].write(block[:kept])
                    total["bytes"] += kept
                if kept != len(block):
                    omitted[name] = True
                    if stop_at is None:
                        reason, stop_at = "OUTPUT_LIMIT", time.monotonic()
                        stop_group(child, signal.SIGTERM)
        if stop_at is None:
            try:
                returncode = child.wait(timeout=max(0.001, command_deadline - time.monotonic()))
            except subprocess.TimeoutExpired:
                reason = "WALL_TIMEOUT"
                stop_group(child, signal.SIGTERM)
                try:
                    returncode = child.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    stop_group(child, signal.SIGKILL)
                    try:
                        returncode = child.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        returncode = child.poll()
        else:
            try:
                returncode = child.wait(timeout=2)
            except subprocess.TimeoutExpired:
                reason = reason or "CHILD_DID_NOT_EXIT"
                stop_group(child, signal.SIGKILL)
                returncode = child.poll()
    except BaseException as caught:
        error = repr(caught)
        reason = reason or ("INTERRUPTED" if isinstance(caught, InterruptedError) else "CAPTURE_ERROR")
        stop_group(child, signal.SIGKILL)
        if child is not None:
            try:
                returncode = child.wait(timeout=2)
            except BaseException:
                pass
    finally:
        for key in list(selector.get_map().values()):
            try:
                selector.unregister(key.fileobj)
                key.fileobj.close()
            except BaseException:
                pass
        selector.close()
        for handle in handles.values():
            handle.close()
        CURRENT_CHILD = None
    streams = {name: output_record(paths[name], observed[name], eof[name], omitted[name])
               for name in ("stdout", "stderr")}
    result = {
        "sequence": number, "label": label, "argv": argv, "cwd": str(workspace),
        "returncode": returncode, "signal": -returncode if returncode is not None and returncode < 0 else None,
        "spawned": child is not None, "elapsed_seconds": time.monotonic() - started,
        "termination_reason": reason, "error": error,
        "timed_out": reason == "WALL_TIMEOUT", "output_limit_exceeded": reason == "OUTPUT_LIMIT",
        "complete_stream_capture": all(value["complete"] for value in streams.values()),
        "stdout": streams["stdout"], "stderr": streams["stderr"],
        "environment_overrides": {}, "git_config_writes": 0,
    }
    write_new(directory / ("%02d_%s.command.json" % (number, label)), json_bytes(result))
    return result



def fixed_inputs(configuration):
    require(set(configuration) == {
        "schema", "ready", "repository", "branch", "workflow", "checkout_source",
        "base_commit", "controller", "verifier", "limits", "commands",
        "original_failure", "scope",
    }, "Configuration key set differs")
    require(configuration["schema"] == "p196-next8-default-git-diagnostic-inputs-v1", "Input schema differs")
    require(configuration["ready"] is True, "Diagnostic is inert; ready must be true")
    require(configuration["repository"] == REPOSITORY and configuration["branch"] == BRANCH
            and configuration["workflow"] == WORKFLOW, "Repository or diagnostic workflow differs")
    require(configuration["checkout_source"] == SOURCE and configuration["base_commit"] == BASE,
            "Original checkout or comparison base differs")
    require(configuration["commands"] == [{"label": name, "arguments": list(arguments)}
            for name, arguments in COMMANDS], "Fixed command plan differs")
    require(configuration["limits"] == {
        "process_virtual_memory_limit_bytes": MEMORY,
        "whole_diagnostic_wall_limit_seconds": WALL_SECONDS,
        "per_command_wall_limit_seconds": WALL_SECONDS,
        "maximum_stream_bytes": MAX_STREAM_BYTES,
        "maximum_total_output_bytes": MAX_TOTAL_OUTPUT_BYTES,
        "maximum_inline_stream_bytes": MAX_INLINE_BYTES,
        "maximum_receipt_bytes": MAX_RECEIPT_BYTES,
    }, "Limits differ")
    require(configuration["verifier"] == {
        "path": "tools/verify.py",
        "git_blob": "10fbd2b28ebef21370adac7f9a18f0a91632b5d3",
        "bytes": 26746,
        "sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    }, "Original verifier identity differs")
    require(configuration["original_failure"] == {
        "source_commit": SOURCE, "run_id": 51866883132, "job_id": 160354591115,
        "stderr_git_blob": "0201364a4e79bfdca46dfb1564eb357dd2a79e04",
        "stderr_bytes": 58, "cause": "UNESTABLISHED",
        "original_git_returncodes_available": False,
        "original_git_stderr_available": False,
    }, "Original failure provenance differs")
    require(configuration["scope"] == {
        "new_clean_checkout_diagnostic_only": True,
        "original_stderr_reconstruction": False,
        "pack_configuration_changes": False,
        "git_environment_overrides": False,
        "bounded_pack_retry": False,
        "verifier_invocation": False,
        "original_artifact_acquisition": False,
        "cache_native_parser_fixture_commands": 0,
        "ref_or_repository_writes": 0,
    }, "Read-only diagnostic scope differs")


def main():
    started = time.monotonic()
    deadline = started + WALL_SECONDS
    directory = None
    receipt = {
        "schema": SCHEMA, "status": "PRECONDITION_FAILED",
        "new_clean_checkout_diagnostic_only": True,
        "original_failure_cause": "UNESTABLISHED",
        "original_git_stderr_recovered": False,
        "original_git_returncodes_recovered": False,
        "original_failure_source_commit": SOURCE,
        "original_failure_run_id": 51866883132,
        "original_failure_job_id": 160354591115,
        "comparison_base_commit": BASE, "commands": [],
        "planned_command_count": len(COMMANDS), "executed_command_count": 0,
        "command_environment_overrides": {}, "controller_git_config_writes": 0,
        "verifier_invocations": 0, "native_commands": 0, "cache_commands": 0,
        "parser_commands": 0, "fixture_commands": 0,
        "original_artifact_requests": 0, "ref_mutations": 0,
        "repository_file_writes": 0, "automatic_retries": 0,
        "resource_limit_applied": False,
        "process_virtual_memory_limit_bytes": MEMORY,
        "whole_diagnostic_wall_limit_seconds": WALL_SECONDS,
        "maximum_stream_bytes": MAX_STREAM_BYTES,
        "maximum_total_output_bytes": MAX_TOTAL_OUTPUT_BYTES,
        "maximum_receipt_bytes": MAX_RECEIPT_BYTES,
        "capture_success_does_not_imply_original_failure_reproduced": True,
        "artifact_upload_status": "WORKFLOW_ALWAYS_STEP_REQUIRED_NOT_OBSERVED",
    }
    failure = None
    exitcode = 1
    try:
        runner_temp = Path(os.environ["RUNNER_TEMP"])
        require(runner_temp.is_absolute() and runner_temp.is_dir()
                and runner_temp.resolve() == runner_temp, "Runner temporary root differs")
        package = runner_temp / EVIDENCE
        require(package.is_dir() and not package.is_symlink(), "Diagnostic package is absent")
        source_path = package / "source" / "git_diagnostic.py"
        require(Path(__file__).resolve() == source_path.resolve(), "Controller location differs")
        require(source_path.parent.resolve() == package.resolve() / "source", "Source directory escapes")
        directory = package / "results"
        directory.mkdir(mode=0o700)
        receipt["results_directory"] = str(directory)
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
        require(resource.getrlimit(resource.RLIMIT_AS) == (MEMORY, MEMORY), "6 GiB limit differs")
        receipt["resource_limit_applied"] = True
        receipt["observed_rlimit_as"] = list(resource.getrlimit(resource.RLIMIT_AS))
        source_raw = regular(source_path, 128 * 1024)
        input_raw = regular(package / "source" / "INPUTS.json", 128 * 1024)
        receipt["controller"] = pin(source_raw)
        receipt["inputs"] = pin(input_raw)
        require(hashlib.sha256(input_raw).hexdigest() == os.environ["DIAGNOSTIC_INPUTS_SHA256"],
                "Embedded input digest differs")
        configuration = json.loads(input_raw)
        fixed_inputs(configuration)
        require(configuration["controller"] == pin(source_raw), "Controller byte identity differs")
        identity_keys = (
            "GITHUB_REPOSITORY", "GITHUB_EVENT_NAME", "GITHUB_REF", "GITHUB_SHA",
            "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID",
            "GITHUB_RUN_ATTEMPT", "GITHUB_JOB",
        )
        identity = {name: os.environ.get(name) for name in identity_keys}
        receipt["workflow_identity_from_runner_environment"] = identity
        require(identity["GITHUB_REPOSITORY"] == REPOSITORY
                and identity["GITHUB_EVENT_NAME"] == "push"
                and identity["GITHUB_REF"] == "refs/heads/" + BRANCH,
                "Repository, event, or diagnostic branch differs")
        require(identity["GITHUB_RUN_ATTEMPT"] == "1", "Diagnostic reruns are forbidden")
        require(identity["GITHUB_RUN_ID"] is not None and identity["GITHUB_RUN_ID"].isdigit(),
                "Run identity is absent")
        require(identity["GITHUB_WORKFLOW_REF"] == REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
                "Workflow definition reference differs")
        require(re.fullmatch(r"[0-9a-f]{40}", identity["GITHUB_SHA"] or "") is not None,
                "Workflow source commit is absent")
        require(identity["GITHUB_WORKFLOW_SHA"] == identity["GITHUB_SHA"],
                "Push workflow definition commit differs")
        receipt["workflow_definition_commit"] = identity["GITHUB_WORKFLOW_SHA"]
        receipt["workflow_definition_identity_recorded_separately"] = True
        workspace = Path(os.environ["GITHUB_WORKSPACE"])
        require(workspace.is_absolute() and workspace.is_dir()
                and workspace.resolve() == workspace, "Checkout root differs")
        require(not package.resolve().is_relative_to(workspace), "Evidence would modify the checkout")
        receipt["checkout_directory"] = str(workspace)
        git_path = shutil.which("git")
        require(git_path is not None, "Git executable is absent")
        receipt["git_executable_from_unchanged_path"] = git_path
        receipt["git_executable_resolved_path"] = str(Path(git_path).resolve())
        verifier_raw = regular(workspace / "tools" / "verify.py", 512 * 1024)
        verifier_pin = {key: value for key, value in configuration["verifier"].items() if key != "path"}
        require(pin(verifier_raw) == verifier_pin, "Original checkout verifier bytes differ")
        receipt["original_verifier_read_only_identity"] = pin(verifier_raw)
        receipt["verifier_read_only_check_passed"] = True
        total = {"bytes": 0}
        for number, (label, arguments) in enumerate(COMMANDS, 1):
            result = run_git(number, label, arguments, workspace, directory, deadline, total)
            receipt["commands"].append(result)
            receipt["executed_command_count"] = len(receipt["commands"])
            if result["termination_reason"] is not None or not result["complete_stream_capture"]:
                raise RuntimeError("Incomplete bounded capture for " + label)
            if label == "git_version":
                require(result["returncode"] == 0, "Git version command failed")
            if label == "checkout_head":
                observed_head = regular(directory / result["stdout"]["path"], MAX_STREAM_BYTES).decode("ascii").strip()
                receipt["observed_checkout_head"] = observed_head
                require(result["returncode"] == 0 and observed_head == SOURCE, "Checkout is not the exact original source")
                receipt["checkout_identity_verified"] = True
            if label == "base_commit":
                observed_base = regular(directory / result["stdout"]["path"], MAX_STREAM_BYTES).decode("ascii", errors="replace").strip()
                receipt["base_commit_resolved"] = result["returncode"] == 0 and observed_base == BASE
                require(result["returncode"] != 0 or observed_base == BASE, "Base resolver returned another commit")
        require(len(receipt["commands"]) == len(COMMANDS), "Fixed command plan is incomplete")
        receipt["observed_git_outcomes"] = {
            row["label"]: row["returncode"] for row in receipt["commands"]
        }
        receipt["observed_changed_set_commands_succeeded"] = all(
            row["returncode"] == 0 for row in receipt["commands"]
            if row["label"] in ("base_commit", "changed_paths", "untracked_paths")
        )
        receipt["status"] = "PASS_NEW_DEFAULT_GIT_CAPTURE"
        receipt["captured_output_bytes"] = total["bytes"]
        exitcode = 0
    except BaseException as caught:
        failure = repr(caught)
        receipt["status"] = "FAIL_CLOSED_NEW_DIAGNOSTIC"
        receipt["error"] = failure
        receipt["error_type"] = type(caught).__name__
        if directory is not None:
            detail = traceback.format_exc().encode("utf-8")
            if len(detail) <= 64 * 1024:
                receipt["controller_error_log"] = write_new(directory / "CONTROLLER_ERROR.log", detail)
    finally:
        stop_group(CURRENT_CHILD, signal.SIGKILL)
        receipt["elapsed_seconds_including_capture_cleanup"] = time.monotonic() - started
        receipt["command_capture_bound_seconds"] = WALL_SECONDS
        receipt["bounded_termination_cleanup_seconds"] = 5
        if directory is not None:
            receipt_raw = json_bytes(receipt)
            require(len(receipt_raw) <= MAX_RECEIPT_BYTES, "Receipt exceeds fixed envelope limit")
            receipt_pin = write_new(directory / "DIAGNOSTIC_RECEIPT.json", receipt_raw)
            compressed = gzip.compress(receipt_raw, compresslevel=9, mtime=0)
            envelope = {
                "schema": "p196-next8-default-git-diagnostic-envelope-v1",
                "receipt": {key: value for key, value in receipt_pin.items() if key != "path"},
                "encoding": "gzip+base64", "compressed_bytes": len(compressed),
                "compressed_sha256": hashlib.sha256(compressed).hexdigest(),
                "original_source_commit": SOURCE,
                "workflow_definition_commit": receipt.get("workflow_definition_commit"),
                "run_id": os.environ.get("GITHUB_RUN_ID"),
            }
            write_new(directory / "RECEIPT_ENVELOPE.json", json_bytes(envelope))
            encoded = base64.b64encode(compressed).decode("ascii")
            write_new(directory / "RECEIPT_ENVELOPE.base64.txt", (encoded + "\n").encode("ascii"))
            print("P196_NEXT8_DEFAULT_GIT_RECEIPT_HEADER " + json.dumps(envelope, sort_keys=True), flush=True)
            print("P196_NEXT8_DEFAULT_GIT_RECEIPT_BASE64_BEGIN", flush=True)
            for offset in range(0, len(encoded), 120):
                print(encoded[offset:offset + 120], flush=True)
            print("P196_NEXT8_DEFAULT_GIT_RECEIPT_BASE64_END", flush=True)
            print("Diagnostic capture status: " + receipt["status"], flush=True)
        else:
            print("Diagnostic precondition failed before output directory creation: " + str(failure),
                  file=sys.stderr, flush=True)
    return exitcode


if __name__ == "__main__":
    sys.exit(main())
