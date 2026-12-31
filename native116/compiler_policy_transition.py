#!/usr/bin/env python3
"""Bind one freshly authorized complete canonical FULL attempt on MAIN.

Historical progress mechanisms remain preserved but are not admitted by this
fresh policy. Every current module requires a new official kernel replay.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

POLICY_ID = "lean419-j1-stack65536-asyncfalse-warningerror-v1"
CACHE_EPOCH = "compiler_j1_stack65536_asyncfalse_warningerror_fresh_v1"
MODE = "fresh-project-cache"
PROGRESS_MODE = "same-policy-build-progress"
STRONG_PROGRESS_MODE = "same-strong-policy-build-progress"
DURABLE_PROGRESS_MODE = "durable-artifact-build-progress"
REPOSITORY = "taco-jpg/p196-algorithm"
REF_PATTERN = r"refs/heads/main"
WORKFLOW_PATH = ".github/workflows/verify-final-integrated-migration.yml"
EXECUTOR = "879"
OLD_BINDING = {"bytes": 9694274,
               "sha256": "d1e543b00e1e429b3d2b2eb44e2c737e5db58bd915f5378aca8b41f5a58d6bd9",
               "git_blob": "7492bb626ddc490f448af9d70c56d85767bc9108"}
TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
VERIFIER_SHA256 = "c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c"
CONTROL_NAMES = {
    "final_full_gate.py", "report_validation.py", "prepare_runtime.py", "run_phase.py",
    "vendor/check_composed_evidence.py", "vendor/registry_fragments.py", "workflow.yml.in",
    "compiler_policy_transition.py", "test_compiler_policy_transition.py", "literal_audit_validation.py",
    "compilation_progress.py", "cache_metadata_preflight.py",
    "binding_codec.py", "native_domain.json", "test_current_full.py",
}
PACKAGE = Path(__file__).resolve().parent
MAX_BINDING = 16 * 1024 * 1024
CHUNK = 65536


def require(value, message):
    if not value:
        raise ValueError(message)


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                     allow_nan=False).encode()).hexdigest()


def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate input JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))


def stable(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def read_file(path, maximum, keep=False):
    path = Path(path)
    require(all(parent.is_dir() and not parent.is_symlink() for parent in path.parents),
            "Input traverses a nonregular parent")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum,
            "Input is not a bounded regular file")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    total, chunks = 0, []
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    try:
        require(stable(os.fstat(fd)) == stable(before), "Input changed on open")
        while True:
            block = os.read(fd, CHUNK)
            if not block:
                break
            total += len(block)
            require(total <= before.st_size and total <= maximum, "Input grew during read")
            sha.update(block)
            git.update(block)
            if keep:
                chunks.append(block)
        require(total == before.st_size and
                stable(os.fstat(fd)) == stable(before) == stable(path.lstat()),
                "Input changed during complete read")
    finally:
        os.close(fd)
    return {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}, b"".join(chunks) if keep else None


def valid_pin(value):
    require(type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= MAX_BINDING
            and type(value["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and type(value["git_blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
            "A genuine external Root approval descriptor remains unbound")
    return value


def source_contract(binding):
    """Validate a complete pinned source domain; no candidate or count defaults."""
    require(type(binding) is dict and type(binding.get("schema_version")) is int
            and binding["schema_version"] == 1 and binding.get("main_updated") is False,
            "Complete source binding remains unbound")
    for key in ("candidate_commit", "candidate_tree"):
        require(type(binding.get(key)) is str and re.fullmatch(r"[0-9a-f]{40}", binding[key]),
                "Actual immutable candidate identity remains unbound")
    source = binding.get("source")
    require(type(source) is dict and set(source) == {
        "tracked_inventory", "tracked_fingerprint_sha256", "mathematical_inputs",
        "mathematical_fingerprint_sha256", "native_inputs", "native_fingerprint_sha256",
        "source_modules_sha256", "registry_sha256", "toolchain", "counts"},
        "Complete source-state domain differs")
    counts = source["counts"]
    require(type(counts) is dict and set(counts) == {
        "tracked_files", "native_inputs", "mathematical_inputs", "registry_fragments",
        "active_modules", "registered_projects", "registered_endpoints"},
        "Complete source counts remain unbound")
    ceilings = {"tracked_files": 131072, "native_inputs": 16384, "mathematical_inputs": 16384,
                "registry_fragments": 2048, "active_modules": 8192,
                "registered_projects": 2048, "registered_endpoints": 65536}
    require(all(type(counts[name]) is int and 0 < counts[name] <= bound
                for name, bound in ceilings.items()), "Source population is not bounded")
    tracked, native, inputs, modules = (
        source[name] for name in ("tracked_inventory", "native_inputs",
                                 "mathematical_inputs", "source_modules_sha256"))
    require(all(type(value) is dict for value in (tracked, native, inputs, modules)),
            "Complete source maps remain unbound")
    require(len(tracked) == counts["tracked_files"] and len(native) == counts["native_inputs"]
            and len(inputs) == counts["mathematical_inputs"]
            and len(modules) == counts["active_modules"], "Bound source population differs")
    require(source["toolchain"] == TOOLCHAIN, "Bound source toolchain differs")
    require(fingerprint(tracked) == source["tracked_fingerprint_sha256"]
            and fingerprint(native) == source["native_fingerprint_sha256"]
            and fingerprint(inputs) == source["mathematical_fingerprint_sha256"],
            "Complete source-map fingerprints differ")
    for value in (source["registry_sha256"], *modules.values()):
        require(type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value),
                "A bound source/registry hash is invalid")
    for name, value in tracked.items():
        require(type(name) is str and name and not name.startswith("/")
                and all(part not in ("", ".", "..") for part in name.split("/"))
                and not any(c in name for c in "\0\r\n\\")
                and type(value) is dict and set(value) == {"mode", "blob", "bytes", "sha256"}
                and value["mode"] in ("100644", "100755", "120000")
                and type(value["bytes"]) is int and 0 <= value["bytes"] <= 128 * 1024 * 1024
                and type(value["blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["blob"])
                and type(value["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]),
                "A complete tracked-source tuple is invalid")
    require(all(name in tracked and value == tracked[name] for name, value in native.items()),
            "Native tuples differ from the complete tracked source")
    require(all(name in native and type(blob) is str and native[name]["blob"] == blob
                for name, blob in inputs.items()), "Mathematical inputs differ from native tuples")
    require(counts["registry_fragments"] == sum(
        name.startswith("lean/registry.d/") and name.endswith(".json") for name in inputs),
        "Registry-fragment census differs")
    require(all(type(name) is str and name.startswith("P196.")
                and "lean/" + name.replace(".", "/") + ".lean" in inputs
                and native["lean/" + name.replace(".", "/") + ".lean"]["sha256"] == digest
                for name, digest in modules.items()), "Complete module/source correspondence differs")
    require({name for name in inputs if name.startswith("lean/P196/") and name.endswith(".lean")} ==
            {"lean/" + name.replace(".", "/") + ".lean" for name in modules},
            "The bound active module domain is incomplete")
    require(native.get("tools/verify.py", {}).get("sha256") == VERIFIER_SHA256,
            "The unchanged canonical full verifier differs")
    return source


def require_current_native(source):
    """Current native identity is exact; this is not the complete-tree guard."""
    _pin, raw = read_file(PACKAGE / "native_domain.json", 2 * 1024 * 1024, True)
    domain = parse(raw)
    require(domain.get("schema") == "p196.full-fresh.native-domain.v1"
            and domain.get("status") == "SOURCE_DOMAIN_ONLY_NOT_FINAL_TREE_BINDING",
            "The separately retained native basis differs")
    require(source["native_inputs"] == domain["native_inputs"]
            and source["native_fingerprint_sha256"] == domain["native_fingerprint_sha256"]
            and source["mathematical_fingerprint_sha256"] == domain["mathematical_fingerprint_sha256"]
            and fingerprint(source["source_modules_sha256"]) == domain["source_modules_fingerprint_sha256"]
            and source["toolchain"] == domain["toolchain"],
            "Current complete native source/module identities differ")
    require({name: source["counts"][name] for name in domain["expected_native_counts"]}
            == domain["expected_native_counts"]
            and source["counts"]["active_modules"] == 7492,
            "All current native/module/registry counts must be exact")
    require(domain.get("cache_admission") == {
        "mode": "fresh-project-cache", "project_object_reuse": False,
        "prior_build_success_credit": False, "inherited_kernel_replay_credit": False,
        "fresh_official_replays_required": 7492},
        "No historical build or replay credit is admitted")
    return source


def execution_contract(source, mode=MODE, donor=None):
    if mode == DURABLE_PROGRESS_MODE:
        from compilation_progress import durable_execution_contract
        return durable_execution_contract(source, donor)
    if mode == STRONG_PROGRESS_MODE:
        from compilation_progress import strong_execution_contract
        return strong_execution_contract(source, donor)
    require(mode == MODE, "Only fresh current full execution is admitted")
    require(donor is None, "Fresh execution cannot carry an implicit progress donor")
    return {
        "schema": "p196.compiler-policy.fresh-full-execution.v2", "mode": MODE,
        "historical_source_binding": OLD_BINDING,
        "source_state_sha256": fingerprint(source),
        "cache_restore_allowed": False, "cache_fallback_allowed": False,
        "inherited_replay_acceptance": False,
        "fresh_official_replays_required": source["counts"]["active_modules"],
        "accepted_unchanged_count_required": 0,
        "prior_probe_success_required": False, "native_acceptance": False}


def load_bound_input(binding_path):
    info, raw = read_file(binding_path, MAX_BINDING, True)
    require(info["sha256"] == os.environ.get("P196_FINAL_BINDING_SHA256"),
            "New policy binding differs from the actual workflow pin")
    wire = parse(raw)
    controls = wire.get("binding_metadata", {}).get("control_files")
    require(type(controls) is dict and set(controls) == CONTROL_NAMES,
            "The complete authenticated control source domain is required")
    for name, expected in controls.items():
        actual, _ = read_file(PACKAGE / name, 2 * 1024 * 1024)
        require({key: actual[key] for key in ("bytes", "sha256")} == expected,
                "Source-bound control changed before decoding: " + name)
    # Only the complete just-authenticated codec may decode the bounded wire.
    if str(PACKAGE) not in sys.path:
        sys.path.insert(0, str(PACKAGE))
    from binding_codec import decode
    binding = decode(raw)
    require(binding.get("control_files") == controls, "Decoded control identities differ")
    source = require_current_native(source_contract(binding))
    require(binding.get("cache_epoch") == CACHE_EPOCH, "Fresh compiler-policy cache epoch differs")
    policy = binding["runtime_contract"]["compiler_policy"]
    require(type(policy) is dict and set(policy) == {
        "schema_version", "policy_id", "compiler_argv_prefix", "checker_argv_prefix",
        "competing_thread_options", "runtime_preparer_sha256", "wrapper_template_sha256"}
        and type(policy["schema_version"]) is int and policy["schema_version"] == 1
        and policy["policy_id"] == POLICY_ID
        and policy["compiler_argv_prefix"] == ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]
        and policy["checker_argv_prefix"] == []
        and policy["competing_thread_options"] == "rejected-before-native"
        and re.fullmatch(r"[0-9a-f]{64}", policy["runtime_preparer_sha256"])
        and re.fullmatch(r"[0-9a-f]{64}", policy["wrapper_template_sha256"]),
        "Explicit compiler-only policy differs")
    controls = binding["control_files"]
    require(type(controls) is dict and set(controls) == CONTROL_NAMES, "Exact control source domain differs")
    for name, expected in controls.items():
        actual, _ = read_file(PACKAGE / name, 2 * 1024 * 1024)
        require({key: actual[key] for key in ("bytes", "sha256")} == expected,
                "Source-bound control changed: " + name)
    require(controls["prepare_runtime.py"]["sha256"] == policy["runtime_preparer_sha256"],
            "Runtime preparer does not bind the declared compiler policy")
    # -I omits the script directory; add only the just-authenticated control package.
    if str(PACKAGE) not in sys.path:
        sys.path.insert(0, str(PACKAGE))
    limits = {key: binding["runtime_contract"][key] for key in (
        "toolchain", "lean_commit", "checker_commit", "wall_seconds_per_file",
        "cpu_seconds_per_file", "virtual_memory_kib", "stack_kib")}
    require(limits == {"toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT,
                       "checker_commit": CHECKER_COMMIT, "wall_seconds_per_file": 1200,
                       "cpu_seconds_per_file": 1200, "virtual_memory_kib": 8388608,
                       "stack_kib": 65536}, "Original compiler resource limits changed")
    execution = binding.get("compiler_policy_execution")
    require(type(execution) is dict
            and execution == execution_contract(source, execution.get("mode"),
                execution.get("donor") if execution.get("mode") in (STRONG_PROGRESS_MODE, DURABLE_PROGRESS_MODE) else None)
            and execution["mode"] == os.environ.get("P196_COMPILER_EXECUTION_MODE", MODE),
            "Only the exact separately authorized workflow execution mode is admitted")
    require(binding["native_command"] == [
        "<observed-python-executable>", "-B", "tools/verify.py", "--report-json",
        "<outside-evidence>/final-verification.json"], "Original full native command changed")
    return binding, info


def authorize(binding_path, *, minimum_remaining_seconds=0):
    binding, binding_pin = load_bound_input(binding_path)
    expected_sha = os.environ.get("P196_COMPILER_POLICY_AUTHORIZATION_SHA256", "")
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha), "Genuine Root policy authorization remains unbound")
    auth_info, raw = read_file(PACKAGE / "compiler-policy-authorization.json", 65536, True)
    require(auth_info["sha256"] == expected_sha, "Root policy authorization differs from its workflow pin")
    auth = parse(raw)
    candidate = {"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]}
    mode = binding["compiler_policy_execution"]["mode"]
    branch = auth.get("branch")
    require(branch == "refs/heads/main" and re.fullmatch(REF_PATTERN, branch),
            "The exact current MAIN route is required")
    if mode == MODE:
        require(auth.get("schema") == "p196.full-fresh.main-execution-authorization.v1"
                and auth.get("status") == "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT"
                and auth.get("executor") == EXECUTOR and auth.get("repository") == REPOSITORY
                and auth.get("mode") == mode == MODE
                and auth.get("binding") == binding_pin and auth.get("candidate") == candidate
                and auth.get("source_state_sha256") == fingerprint(binding["source"])
                and auth.get("expected_counts") == binding["source"]["counts"]
                and auth.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
                and auth.get("single_run") is True and type(auth.get("attempt")) is int
                and auth["attempt"] == 1 and auth.get("native_acceptance") is False
                and auth.get("cache_restore_allowed") is False
                and auth.get("prior_probe_success_required") is False
                and auth.get("workflow_path") == WORKFLOW_PATH,
                "Genuine Root authority does not bind this exact fresh FULL attempt")
    elif mode == DURABLE_PROGRESS_MODE:
        from compilation_progress import (
            DURABLE_AUTHORIZATION_SCHEMA, DURABLE_AUTHORIZATION_STATUS,
            require_durable_authorized,
        )
        require(auth.get("schema") == DURABLE_AUTHORIZATION_SCHEMA
                and auth.get("status") == DURABLE_AUTHORIZATION_STATUS
                and auth.get("executor") == EXECUTOR and auth.get("repository") == REPOSITORY
                and auth.get("mode") == mode
                and auth.get("binding") == binding_pin and auth.get("candidate") == candidate
                and auth.get("source_state_sha256") == fingerprint(binding["source"])
                and auth.get("expected_counts") == binding["source"]["counts"]
                and auth.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
                and auth.get("single_run") is True and type(auth.get("attempt")) is int
                and auth["attempt"] == 1 and auth.get("native_acceptance") is False
                and auth.get("cache_restore_allowed") is False
                and auth.get("cache_fallback_allowed") is False
                and auth.get("artifact_restore_allowed") is True
                and auth.get("prior_probe_success_required") is False
                and auth.get("workflow_path") == WORKFLOW_PATH,
                "Genuine Root authority does not bind this exact artifact FULL continuation")
        require_durable_authorized(binding, auth)
    else:
        from compilation_progress import (
            STRONG_AUTHORIZATION_SCHEMA, STRONG_AUTHORIZATION_STATUS,
            require_strong_authorized,
        )
        require(mode == STRONG_PROGRESS_MODE
                and auth.get("schema") == STRONG_AUTHORIZATION_SCHEMA
                and auth.get("status") == STRONG_AUTHORIZATION_STATUS
                and auth.get("executor") == EXECUTOR and auth.get("repository") == REPOSITORY
                and auth.get("mode") == mode
                and auth.get("binding") == binding_pin and auth.get("candidate") == candidate
                and auth.get("source_state_sha256") == fingerprint(binding["source"])
                and auth.get("expected_counts") == binding["source"]["counts"]
                and auth.get("compiler_policy") == binding["runtime_contract"]["compiler_policy"]
                and auth.get("single_run") is True and type(auth.get("attempt")) is int
                and auth["attempt"] == 1 and auth.get("native_acceptance") is False
                and auth.get("cache_restore_allowed") is True
                and auth.get("cache_fallback_allowed") is False
                and auth.get("prior_probe_success_required") is False
                and auth.get("workflow_path") == WORKFLOW_PATH,
                "Genuine Root authority does not bind this exact strong FULL continuation")
        require_strong_authorized(binding, auth)
    for name in ("root_source_approval", "root_input_approval", "ownership_receipt"):
        valid_pin(auth.get(name))
    ownership = auth.get("ownership")
    require(type(ownership) is dict and set(ownership) == {"assembly", "transport", "organization"},
            "All current ownership domains remain unbound")
    for entry in ownership.values():
        require(type(entry) is dict and set(entry) == {"task_id", "fence", "owner"}
                and entry["owner"] == EXECUTOR and type(entry["fence"]) is int
                and entry["fence"] > 0 and type(entry["task_id"]) is str
                and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]{0,199}", entry["task_id"]),
                "A current genuine ownership fence remains unbound")
    controller, main_before, provider = (auth.get(name) for name in ("controller", "main_before", "provider"))
    for value in (controller, main_before):
        require(type(value) is dict and set(value) == {"commit", "tree"}
                and all(type(item) is str and re.fullmatch(r"[0-9a-f]{40}", item)
                        for item in value.values()),
                "Exact immutable controller and preceding MAIN identities are required")
    require(type(provider) is dict and set(provider) == {"actor", "actor_id", "repository_id", "owner_id"}
            and type(provider["actor"]) is str and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]{0,99}", provider["actor"])
            and all(type(provider[name]) is str and re.fullmatch(r"[1-9][0-9]{0,19}", provider[name])
                    for name in ("actor_id", "repository_id", "owner_id")),
            "Exact provider actor/repository identities remain unbound")
    lower = datetime.datetime.fromisoformat(auth["not_before_utc"])
    upper = datetime.datetime.fromisoformat(auth["execution_expires_at_utc"])
    current = datetime.datetime.now(datetime.timezone.utc)
    require(lower.tzinfo is not None and upper.tzinfo is not None
            and lower <= current <= upper and 0 < (upper - lower).total_seconds() <= 7 * 3600,
            "Finite Root execution authorization expired or is invalid")
    require((upper - current).total_seconds() >= minimum_remaining_seconds,
            "Finite execution authorization cannot cover the remaining bounded job")
    require(auth.get("lease_receipts_are_separate") is True,
            "The finite execution grant remains distinct from renewable task leases")
    event_sha = os.environ.get("GITHUB_SHA", "")
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == branch
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
            and re.fullmatch(r"[1-9][0-9]*", os.environ.get("GITHUB_RUN_ID", ""))
            and re.fullmatch(r"[0-9a-f]{40}", event_sha)
            and event_sha != controller["commit"]
            and os.environ.get("P196_CONTROL_COMMIT") == controller["commit"]
            and os.environ.get("P196_CONTROL_TREE") == controller["tree"]
            and os.environ.get("P196_MAIN_BEFORE_COMMIT") == main_before["commit"]
            and os.environ.get("P196_MAIN_BEFORE_TREE") == main_before["tree"]
            and os.environ.get("P196_CANDIDATE_COMMIT") == candidate["commit"]
            and os.environ.get("P196_CANDIDATE_TREE") == candidate["tree"]
            and os.environ.get("GITHUB_ACTOR") == provider["actor"]
            and os.environ.get("GITHUB_ACTOR_ID") == provider["actor_id"]
            and os.environ.get("GITHUB_REPOSITORY_ID") == provider["repository_id"]
            and os.environ.get("GITHUB_REPOSITORY_OWNER_ID") == provider["owner_id"]
            and os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW_PATH + "@refs/heads/main"
            and os.environ.get("GITHUB_WORKFLOW_SHA") == event_sha,
            "Actual provider, detached controller, source or MAIN attempt differs")
    event_path = os.environ.get("GITHUB_EVENT_PATH", "")
    require(event_path and Path(event_path).is_absolute(), "Actual push event is unavailable")
    _event_pin, event_raw = read_file(event_path, 2 * 1024 * 1024, True)
    event = parse(event_raw)
    require(event.get("before") == main_before["commit"] and event.get("after") == event_sha
            and event.get("ref") == branch and event.get("created") is False
            and event.get("deleted") is False and event.get("forced") is False
            and event.get("repository", {}).get("full_name") == REPOSITORY
            and str(event.get("repository", {}).get("id")) == provider["repository_id"]
            and str(event.get("repository", {}).get("owner", {}).get("id")) == provider["owner_id"]
            and str(event.get("sender", {}).get("id")) == provider["actor_id"],
            "Only the exact existing MAIN nonforce push is admitted")
    return binding, binding_pin, auth_info


def require_empty_cache(root):
    cache = Path(root) / "lean/.lake"
    require(not cache.is_symlink(), "Fresh cache cannot be a symlink")
    require(not cache.exists() or (cache.is_dir() and not any(cache.iterdir())),
            "Fresh mode requires an empty project cache; no donor fallback is permitted")


def runtime_preflight(root, binding_path, evidence, policy):
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    binding, binding_pin, auth_pin = authorize(binding_path)
    require(not evidence.is_relative_to(root)
            and evidence.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()),
            "Runtime evidence must remain external in RUNNER_TEMP")
    require(binding["runtime_contract"]["compiler_policy"] == policy,
            "Prepared compiler policy differs from the sealed contract")
    if binding["compiler_policy_execution"]["mode"] in (PROGRESS_MODE, STRONG_PROGRESS_MODE, DURABLE_PROGRESS_MODE):
        from compilation_progress import runtime_preflight as progress_preflight
        return progress_preflight(root, evidence, binding, binding_pin, auth_pin, policy)
    info, raw = read_file(evidence / "cache-source-check.json", 1024 * 1024, True)
    receipt = parse(raw)
    require(receipt.get("schema_version") == 1
            and receipt.get("action") == "fresh-empty-project-cache"
            and receipt.get("previous_marker") is None
            and receipt.get("native_verification") == "not-run"
            and receipt.get("main_updated") is False
            and receipt.get("compiler_policy") == policy
            and receipt.get("policy_binding") == binding_pin
            and receipt.get("root_policy_authorization") == auth_pin,
            "Actual fresh source/cache authorization did not pass")
    require_empty_cache(root)
    return {"status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
            "binding": binding_pin, "preflight": info, "root_authorization": auth_pin,
            "compiler_policy": policy, "inherited_replay_acceptance": False,
            "native_acceptance": False}


def require_fresh_replay_start(root, evidence, runtime, policy):
    cache = Path(root) / "lean/.lake"
    require(cache.is_dir() and not cache.is_symlink(), "Missing regular fresh runtime cache")
    ledger = cache / "kernel-replay-ok.json"
    marker = cache / "p196-final-source-cache.json"
    require(not ledger.exists() and not ledger.is_symlink()
            and not marker.exists() and not marker.is_symlink(),
            "No old replay ledger or source-cache marker may precede first-policy native work")
    replay = runtime["replay_cache"]
    require(replay.get("action") == "fresh-ledger-required"
            and replay.get("previous_binding_matches") is False
            and replay.get("retained_previous_binding") is None
            and replay.get("canonical_ledger_entries_rewritten") is False
            and not (Path(evidence) / "runtime/previous-runtime-binding.json").exists()
            and not (Path(evidence) / "runtime/unbound-kernel-replay-ok.json").exists(),
            "Fresh mode cannot inherit or silently quarantine restored replay acceptance")
    expected = {
        "schema_version": 2, "compiler_policy": policy,
        "toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT,
        "lean_native_sha256": runtime["lean"]["native"]["sha256"],
        "checker_commit": CHECKER_COMMIT,
        "checker_native_sha256": runtime["checker_native"]["sha256"],
        "verifier_sha256": VERIFIER_SHA256,
        "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)",
    }
    _info, raw = read_file(cache / "p196-runtime-binding.json", 1024 * 1024, True)
    require(parse(raw) == expected and replay.get("expected") == expected,
            "Actual policy-aware replay binding differs")


def require_complete_fresh_replay(validated, binding):
    counts = binding["source"]["counts"]
    replay = validated["kernel_replay"]
    expected = {"module_count": counts["active_modules"],
                "requested_replay_count": counts["active_modules"],
                "accepted_unchanged_count": 0, "incomplete_count": 0}
    require(all(type(replay.get(key)) is int and replay[key] == value for key, value in expected.items()),
            "Every bound current module requires a fresh official kernel replay")
    for name, count in {"active_modules": counts["active_modules"],
                        "mathematical_inputs": counts["mathematical_inputs"],
                        "registered_projects": counts["registered_projects"],
                        "endpoint_entries": counts["registered_endpoints"]}.items():
        require(type(validated["coverage"].get(name)) is int
                and validated["coverage"][name] == count,
                "Complete bound current coverage differs: " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["authorize"])
    parser.add_argument("--binding", type=Path, required=True)
    args = parser.parse_args()
    binding, binding_pin, auth_pin = authorize(args.binding, minimum_remaining_seconds=360 * 60)
    status = ("ROOT_AUTHORIZED_SAME_POLICY_FULL_CONTINUATION"
              if binding["compiler_policy_execution"]["mode"] in (PROGRESS_MODE, STRONG_PROGRESS_MODE)
              else "ROOT_AUTHORIZED_FRESH_FULL_ATTEMPT")
    print(json.dumps({"status": status,
                      "binding": binding_pin, "authorization": auth_pin,
                      "native_acceptance": False}, sort_keys=True))


if __name__ == "__main__":
    main()
