#!/usr/bin/env python3
"""Run one reviewed metadata assembly; preserve the complete original attempt."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time

sys.dont_write_bytecode = True
PROJECT = "reproduction/actual196_direct36_strengthened_profile_41ada"
BOUND = PROJECT + "/runtime_assembly_bound_joint_51787225792"
HOSTED = PROJECT + "/hosted_runtime_copy_51787225792"
BRANCH = "research/41ada-strengthened-profile-runtime-copy"
WORKFLOW = ".github/workflows/research-41ada-strengthened-profile-runtime-copy.yml"
BOUND_COMMIT = "27f8d07ece3b46f7fad8a4ba4fd7d4eb0267efcf"
PLAN_SHA256 = "c6ff3c990ffe9a72d2fd985687c676bc3a1e6c8a650e913057db38162d16b178"
RUNNER_SHA256 = "e9300ca429f1f3d862522a95bb2280663dbc2bcf6f096adc116f3738e963f21f"
OUTPUT = Path("/tmp/p196_strengthened_runtime_assembly_joint_51787225792_first_0001")
MAX_MEMORY = 6144 * 1024 * 1024
TIMEOUT = 420
MAX_METADATA_BYTES = 4 * 1024 * 1024
ZERO_TARGETS = {"compiler_calls": 0, "checker_calls": 0, "proof_replays": 0,
                "control_calls": 0, "adapter_calls": 0, "solver_calls": 0,
                "native_queries": 0, "network_calls": 0, "git_writes": 0}

class MetadataCopyError(RuntimeError):
    pass

def need(value, code):
    if not value:
        raise MetadataCopyError(code)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def constant(_):
        raise MetadataCopyError("NONFINITE_JSON_VALUE")
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)

def read_regular(path, expected_hash=None):
    for item in (path, *path.parents):
        need(not item.is_symlink(), "SYMLINK_INPUT_REFUSED")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_size <= MAX_METADATA_BYTES,
         "BOUNDED_REGULAR_METADATA_REQUIRED")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        opened = os.fstat(stream.fileno())
        need((opened.st_dev, opened.st_ino, opened.st_size) ==
             (before.st_dev, before.st_ino, before.st_size), "INPUT_CHANGED_BEFORE_READ")
        raw = stream.read(before.st_size + 1)
        after_fd = os.fstat(stream.fileno())
    after = path.lstat()
    fields = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    need(fields(before) == fields(after_fd) == fields(after) and len(raw) == before.st_size,
         "INPUT_CHANGED_DURING_READ")
    need(expected_hash is None or sha(raw) == expected_hash, "METADATA_HASH_DIFFERS")
    return raw

def write_new(root, name, value):
    path = root / name
    need(not path.exists() and not path.is_symlink(), "OUTPUT_ALREADY_EXISTS")
    raw = json_bytes(value)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return {"path": name, "bytes": len(raw), "sha256": sha(raw)}

def git_read(workspace, args):
    result = subprocess.run(["git", "-C", str(workspace), *args],
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                            check=False, timeout=30)
    need(result.returncode == 0, "LOCAL_GIT_METADATA_READ_FAILED")
    need(len(result.stdout) <= MAX_METADATA_BYTES, "LOCAL_GIT_METADATA_TOO_LARGE")
    return result.stdout.decode("utf-8").strip()

def child_limits():
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = MAX_MEMORY if hard == resource.RLIM_INFINITY else min(MAX_MEMORY, hard)
    if soft != resource.RLIM_INFINITY:
        cap = min(cap, soft)
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    os.setsid()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--execution-review-sha256", required=True)
    args = parser.parse_args()
    need(re.fullmatch(r"[0-9a-f]{64}", args.execution_review_sha256) is not None,
         "ACTUAL_ASSEMBLY_EXECUTION_REVIEW_HASH_REQUIRED")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm",
         "WRONG_REPOSITORY")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "ONLY_FIRST_BRANCH_PUSH_ALLOWED")
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    need(workspace.is_absolute() and workspace.resolve() == workspace,
         "EXACT_CHECKOUT_DIRECTORY_REQUIRED")
    hosted = workspace / HOSTED
    need(Path(__file__).absolute() == hosted / "run_metadata_copy.py",
         "EXACT_HOSTED_SOURCE_REQUIRED")
    for item in (hosted, *hosted.parents):
        need(not item.is_symlink(), "SYMLINK_CHECKOUT_REFUSED")
    evidence = hosted / "execution_evidence"
    need(not evidence.exists() and not evidence.is_symlink(), "PRIOR_HOSTED_ATTEMPT_REFUSED")
    evidence.mkdir()
    state = {"phase": "CHECK_ACTUAL_REVIEW_AND_SINGLE_CHILD", "assembler_spawn_attempts": 0,
             "assembler_process_started": 0, "metadata_copy_calls_observed": None}
    process = None
    try:
        package = workspace / BOUND / "package"
        carriers = workspace / BOUND / "carrier_root"
        need(package.is_dir() and carriers.is_dir() and not package.is_symlink() and
             not carriers.is_symlink(), "EXACT_SIBLING_INPUT_ROOTS_REQUIRED")
        plan_raw = read_regular(package / "assembly_plan.json", PLAN_SHA256)
        runner_raw = read_regular(package / "assemble_runtime_gate.py", RUNNER_SHA256)
        review_raw = read_regular(package / "independent_execution_review.json",
                                  args.execution_review_sha256)
        plan, review = strict_json(plan_raw), strict_json(review_raw)
        need(review.get("status") == "PASS_BOUND_STRENGTHENED_RUNTIME_ASSEMBLY_EXECUTION"
             and review.get("reviewed_commit") == BOUND_COMMIT
             and review.get("plan_sha256") == PLAN_SHA256
             and review.get("runner_sha256") == RUNNER_SHA256
             and type(review.get("metadata_copy_calls_allowed")) is int
             and review["metadata_copy_calls_allowed"] == 1,
             "ACTUAL_ASSEMBLY_REVIEW_BINDING_DIFFERS")
        need(plan.get("output_root") == str(OUTPUT) and plan.get("actual_copy") is None
             and plan.get("native_enablement_context") is None and plan.get("native_query") is None,
             "FROZEN_PLAN_OR_FUTURE_NULL_BOUNDARY_DIFFERS")
        need(not OUTPUT.exists() and not OUTPUT.is_symlink(), "PRIOR_ASSEMBLY_OUTPUT_REFUSED")
        dispatch_raw = read_regular(hosted / "dispatch.json")
        dispatch = strict_json(dispatch_raw)
        head = git_read(workspace, ["rev-parse", "HEAD"])
        parents = git_read(workspace, ["rev-list", "--parents", "-n", "1", "HEAD"]).split()
        need(head == os.environ.get("GITHUB_SHA") and len(parents) == 2 and
             parents[0] == head and re.fullmatch(r"[0-9a-f]{40}", parents[1]) is not None,
             "EXACT_SINGLE_PARENT_CHILD_REQUIRED")
        need(dispatch.get("schema") == "p196-strengthened-runtime-copy-first-dispatch-v1"
             and dispatch.get("status") == "ROOT_REVIEWED_FIRST_METADATA_COPY"
             and dispatch.get("branch") == BRANCH
             and dispatch.get("parent_commit") == parents[1]
             and dispatch.get("bound_source_commit") == BOUND_COMMIT
             and dispatch.get("assembly_review_sha256") == args.execution_review_sha256
             and dispatch.get("plan_sha256") == PLAN_SHA256
             and dispatch.get("runner_sha256") == RUNNER_SHA256
             and type(dispatch.get("metadata_copy_calls_allowed")) is int
             and dispatch["metadata_copy_calls_allowed"] == 1,
             "ROOT_DISPATCH_BINDING_DIFFERS")
        changed = git_read(workspace, ["diff", "--name-only", parents[1], head]).splitlines()
        expected_changes = sorted([WORKFLOW, HOSTED + "/dispatch.json",
                                   BOUND + "/package/independent_execution_review.json"])
        need(sorted(changed) == expected_changes, "ACTIVATION_CHILD_CHANGED_EXTRA_FILES")
        context = {
            "schema": "p196-strengthened-runtime-copy-hosted-context-v1",
            "status": "EXACT_INPUTS_AND_ROOT_FIRST_DISPATCH_CHECKED",
            "provider": {"source": head, "parent": parents[1],
                         "run": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1},
            "plan_sha256": sha(plan_raw), "runner_sha256": sha(runner_raw),
            "assembly_execution_review_sha256": sha(review_raw),
            "dispatch_sha256": sha(dispatch_raw), "output_root": str(OUTPUT),
            "memory_limit_bytes": MAX_MEMORY, "timeout_seconds": TIMEOUT,
            "native_enablement_context": None, **ZERO_TARGETS}
        write_new(evidence, "context.json", context)
        state["phase"] = "SOLE_REVIEWED_METADATA_ASSEMBLY"
        state["assembler_spawn_attempts"] = 1
        command = [sys.executable, "-I", "-B", str(package / "assemble_runtime_gate.py"),
                   "--package", str(package), "--carrier-root", str(carriers),
                   "--execution-review-sha256", args.execution_review_sha256]
        write_new(evidence, "started.json", {
            "schema": "p196-strengthened-runtime-copy-hosted-started-v1",
            "status": "SOLE_ASSEMBLER_SPAWN_PENDING", "command": command,
            "automatic_retry": False, **state, **ZERO_TARGETS})
        start = time.monotonic()
        timed_out = False
        with (evidence / "assembly.log").open("xb") as log:
            process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT,
                                       preexec_fn=child_limits)
            state["assembler_process_started"] = 1
            try:
                code = process.wait(timeout=TIMEOUT)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
        elapsed = time.monotonic() - start
        log_raw = read_regular(evidence / "assembly.log")
        write_new(evidence, "invocation.json", {
            "schema": "p196-strengthened-runtime-copy-hosted-invocation-v1",
            "status": "PROCESS_TERMINAL", "command": command, "returncode": code,
            "timed_out": timed_out, "elapsed_seconds": elapsed,
            "memory_limit_bytes": MAX_MEMORY, "timeout_seconds": TIMEOUT,
            "log": {"path": "assembly.log", "sha256": sha(log_raw), "bytes": len(log_raw)},
            "assembler_spawn_attempts": 1, "assembler_process_started": 1,
            "automatic_retry": False, **ZERO_TARGETS})
        need(code == 0 and not timed_out, "METADATA_ASSEMBLY_INCOMPLETE")
        state["phase"] = "READ_NEW_ORIGINAL_METADATA_RESULT"
        completed_raw = read_regular(OUTPUT / "assembly_completed.json")
        readback_raw = read_regular(OUTPUT / "strengthened_binding/readback.json")
        context_raw = read_regular(OUTPUT / "operations_context.candidate.json")
        completed, readback, candidate = map(strict_json,
                                           (completed_raw, readback_raw, context_raw))
        need(completed.get("status") ==
             "ACTUAL_METADATA_COPY_COMPLETE_FINAL_NATIVE_PACKET_REVIEW_PENDING"
             and completed.get("plan_sha256") == PLAN_SHA256
             and type(completed.get("metadata_guard_copy_invocations")) is int
             and completed["metadata_guard_copy_invocations"] == 1,
             "ORIGINAL_ASSEMBLY_COMPLETION_DIFFERS")
        need(readback.get("status") == "PASS_ACTUAL_PROFILE_STRENGTHENED_COPY_READBACK"
             and readback.get("plan_sha256") == PLAN_SHA256
             and readback.get("runner_sha256") == RUNNER_SHA256
             and readback.get("all_bound_bytes_equal") is True
             and type(readback.get("metadata_guard_copy_invocations")) is int
             and readback["metadata_guard_copy_invocations"] == 1,
             "ORIGINAL_COPY_READBACK_DIFFERS")
        need(candidate.get("status") == "BOUND_ACTUAL_FIVE_PROOFS_CONTROLS_AND_COPY"
             and type(candidate.get("source_files")) is int and candidate["source_files"] == 374
             and type(candidate.get("source_groups")) is int and candidate["source_groups"] == 50,
             "ORIGINAL_CANDIDATE_CONTEXT_DIFFERS")
        state["metadata_copy_calls_observed"] = 1
        state["phase"] = "ORIGINAL_METADATA_COPY_COMPLETE_ROOT_REVIEW_PENDING"
        result = {
            "schema": "p196-strengthened-runtime-copy-hosted-result-v1",
            "status": "PASS_ORIGINAL_METADATA_COPY_PRESERVED_ROOT_REVIEW_PENDING",
            "provider": context["provider"], "plan_sha256": PLAN_SHA256,
            "runner_sha256": RUNNER_SHA256,
            "assembly_execution_review_sha256": args.execution_review_sha256,
            "original_completion": {"sha256": sha(completed_raw), "bytes": len(completed_raw)},
            "original_copy_readback": {"sha256": sha(readback_raw), "bytes": len(readback_raw)},
            "original_operations_context": {"sha256": sha(context_raw), "bytes": len(context_raw)},
            "output_root": str(OUTPUT), "all_original_output_retained": True,
            "actual_native_emission_asserted": False, "native_activation": False,
            "automatic_retry": False, **state, **ZERO_TARGETS}
        write_new(evidence, "result.json", result)
        print(json.dumps(result, sort_keys=True))
    except BaseException as error:
        if process is not None and process.poll() is None:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        failure = {
            "schema": "p196-strengthened-runtime-copy-hosted-failure-v1",
            "status": "INCOMPLETE_ORIGINAL_ATTEMPT_PRESERVED_NO_RETRY",
            "error_class": type(error).__name__,
            "owned_error_code": str(error) if isinstance(error, MetadataCopyError) else None,
            "original_outputs_retained": True, "automatic_retry": False,
            "native_activation": False, **state, **ZERO_TARGETS}
        write_new(evidence, "failure.json", failure)
        raise MetadataCopyError("Original metadata-copy attempt incomplete; preserve without retry") from None

if __name__ == "__main__":
    main()
