#!/usr/bin/env python3
"""Bind a real full verifier run to an immutable, clean final candidate.

This controller does not publish, modify refs, acquire historical evidence, or
turn engineering checks into native proof acceptance. Sealing does not run Lean.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
from report_validation import load_pinned_composer, validate_full_report
import compiler_policy_transition as policy_guard
import literal_audit_validation as literal_audits
from prepare_runtime import compiler_policy, compiler_wrapper_bytes, wrapper_bytes
import binding_codec

PACKAGE = Path(__file__).resolve().parent
CONTROL_FILES = (
    "final_full_gate.py", "report_validation.py", "prepare_runtime.py",
    "run_phase.py", "vendor/check_composed_evidence.py",
    "vendor/registry_fragments.py", "workflow.yml.in",
    "compiler_policy_transition.py", "test_compiler_policy_transition.py", "literal_audit_validation.py",
    "compilation_progress.py", "cache_metadata_preflight.py",
    "binding_codec.py", "native_domain.json", "test_current_full.py",
)
TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CACHE_MARKER = "p196-final-source-cache.json"
NATIVE_SIDE_INPUTS = (
    ".gitattributes", "tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py",
)
BANNED_ENV = (
    "LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN", "LEAN_PATH", "LEAN_SRC_PATH",
    "PYTHONPATH", "PYTHONHOME", "PYTHONINSPECT", "PYTHONSTARTUP", "KERNEL_REPLAY_BUDGET_MIN",
)
PROVIDER_KEYS = (
    "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
    "GITHUB_WORKFLOW", "GITHUB_JOB", "GITHUB_EVENT_NAME",
    "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE",
    "P196_CONTROL_COMMIT", "P196_CONTROL_TREE",
    "P196_MAIN_BEFORE_COMMIT", "P196_MAIN_BEFORE_TREE",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(value):
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def strict_json(path):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "Duplicate JSON key: " + key)
            out[key] = value
        return out
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Expected regular JSON file: " + str(path))
    return json.loads(path.read_bytes(), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def file_identity(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    data = path.read_bytes()
    return {"sha256": sha(data), "bytes": len(data)}


def write_new(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    body = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(body)
        stream.flush()
        os.fsync(stream.fileno())
    return file_identity(path)


def run_git(root, *args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    return subprocess.run(
        ["git", "--no-replace-objects", "-c", "core.fsmonitor=false",
         "-c", "core.untrackedCache=false", "-C", str(root), *args],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        check=True, timeout=120).stdout


def safe_relative(value):
    path = PurePosixPath(value)
    require(path.as_posix() == value and not path.is_absolute()
            and not any(part in ("", ".", "..") for part in path.parts)
            and not any(c in value for c in "\0\r\n"), "Unsafe relative path")
    return path


def clean_inventory(root, commit, tree):
    """Rehash every tracked worktree blob, not just Git's stat-cache results."""
    root = Path(root).resolve()
    require(re.fullmatch(r"[0-9a-f]{40}", commit or "") is not None, "Invalid candidate commit")
    require(re.fullmatch(r"[0-9a-f]{40}", tree or "") is not None, "Invalid candidate tree")
    require(run_git(root, "rev-parse", "--show-toplevel").decode().strip() == str(root),
            "Candidate must be an isolated repository root")
    require(run_git(root, "rev-parse", "HEAD^{commit}").decode().strip() == commit,
            "Candidate HEAD differs from the sealed commit")
    require(run_git(root, "rev-parse", "HEAD^{tree}").decode().strip() == tree,
            "Candidate tree differs from the sealed tree")
    require(not run_git(root, "status", "--porcelain=v1", "--untracked-files=all"),
            "Candidate is not clean")
    expected, index = {}, {}
    for row in run_git(root, "ls-tree", "-r", "-z", "--full-tree", "HEAD").split(b"\0"):
        if not row:
            continue
        metadata, raw_name = row.split(b"\t", 1)
        mode, kind, blob = metadata.decode("ascii").split()
        name = raw_name.decode("utf-8")
        safe_relative(name)
        require(kind == "blob" and mode in ("100644", "100755", "120000"),
                "Unsupported tracked entry: " + name)
        path = root / name
        require(not any(parent.is_symlink() for parent in path.parents if parent != root and parent.is_relative_to(root)),
                "Tracked path traverses a symlink: " + name)
        if mode == "120000":
            require(path.is_symlink(), "Tracked symlink changed type: " + name)
            data = os.fsencode(os.readlink(path))
        else:
            require(path.is_file() and not path.is_symlink(), "Tracked file changed type: " + name)
            data = path.read_bytes()
            actual_mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
            require(actual_mode == mode, "Tracked executable mode changed: " + name)
        require(git_blob(data) == blob, "Tracked bytes differ from HEAD: " + name)
        expected[name] = {"mode": mode, "blob": blob, "bytes": len(data), "sha256": sha(data)}
    for row in run_git(root, "ls-files", "--stage", "-z").split(b"\0"):
        if not row:
            continue
        metadata, raw_name = row.split(b"\t", 1)
        mode, blob, stage = metadata.decode("ascii").split()
        name = raw_name.decode("utf-8")
        require(stage == "0" and name not in index, "Unmerged or duplicate index entry")
        index[name] = {"mode": mode, "blob": blob}
    require(index == {name: {"mode": value["mode"], "blob": value["blob"]}
                      for name, value in expected.items()}, "Index differs from HEAD")
    return dict(sorted(expected.items()))


def source_state(root, commit, tree):
    inventory = clean_inventory(root, commit, tree)
    require(not list((Path(root) / "tools").rglob("*.pyc"))
            and not list((Path(root) / "tools").rglob("__pycache__")),
            "Candidate tool bytecode must not bypass source loading")
    helper = load_pinned_composer(PACKAGE / "vendor")
    snap = helper.snapshot(root)
    for name, blob in snap["input_git_blob_sha1"].items():
        require(name in inventory and inventory[name]["blob"] == blob,
                "An active mathematical input is untracked or differs: " + name)
    projects = snap["registry"]["projects"]
    require(all(name in inventory for name in NATIVE_SIDE_INPUTS), "Missing native side input")
    native_names = set(snap["input_git_blob_sha1"]) | set(NATIVE_SIDE_INPUTS)
    native = {name: inventory[name] for name in sorted(native_names)}
    return {
        "tracked_inventory": inventory,
        "tracked_fingerprint_sha256": fingerprint(inventory),
        "mathematical_inputs": snap["input_git_blob_sha1"],
        "mathematical_fingerprint_sha256": helper.fingerprint(snap["input_git_blob_sha1"]),
        "native_inputs": native, "native_fingerprint_sha256": fingerprint(native),
        "source_modules_sha256": snap["source_modules_sha256"],
        "registry_sha256": sha(json.dumps(snap["registry"], sort_keys=True).encode()),
        "toolchain": snap["toolchain"],
        "counts": {"tracked_files": len(inventory), "native_inputs": len(native),
                   "mathematical_inputs": len(snap["input_git_blob_sha1"]),
                   "registry_fragments": sum(name.startswith("lean/registry.d/") and name.endswith(".json")
                                             for name in snap["input_git_blob_sha1"]),
                   "active_modules": len(snap["source_modules_sha256"]),
                   "registered_projects": len(projects),
                   "registered_endpoints": sum(len(project["endpoints"]) for project in projects.values())},
    }


def control_identity():
    return {name: file_identity(PACKAGE / name) for name in CONTROL_FILES}


def seal(root, commit, tree, destination, cache_epoch):
    root = Path(root).resolve()
    require(not Path(destination).resolve().is_relative_to(root), "Binding must be outside the candidate")
    require(cache_epoch == policy_guard.CACHE_EPOCH, "A distinct compiler-policy cache epoch is required")
    state = source_state(root, commit, tree)
    require(state["toolchain"] == TOOLCHAIN, "Unsupported toolchain")
    binding = {
        "schema_version": 1,
        "purpose": "Exact final integrated candidate; sealing is not native verification",
        "candidate_commit": commit, "candidate_tree": tree,
        "source": state, "control_files": control_identity(), "cache_epoch": cache_epoch,
        "runtime_contract": {"toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT,
                             "checker_commit": CHECKER_COMMIT, "wall_seconds_per_file": 1200,
                             "cpu_seconds_per_file": 1200, "virtual_memory_kib": 8388608,
                             "stack_kib": 65536, "compiler_policy": compiler_policy()},
        "compiler_policy_execution": policy_guard.execution_contract(state, policy_guard.MODE),
        "native_command": ["<observed-python-executable>", "-B", "tools/verify.py",
                           "--report-json", "<outside-evidence>/final-verification.json"],
        "main_updated": False,
    }
    policy_guard.require_current_native(policy_guard.source_contract(binding))
    raw = binding_codec.encode(binding)
    require(binding_codec.decode(raw) == binding, "Complete binding codec roundtrip differs")
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    require(destination.read_bytes() == raw, "Complete binding changed during write")
    return binding


def load_binding(path):
    _pin, raw = policy_guard.read_file(path, binding_codec.MAX_WIRE, True)
    binding = binding_codec.decode(raw)
    require(binding.get("schema_version") == 1, "Unsupported binding schema")
    require(binding.get("control_files") == control_identity(), "Control source differs from sealed bytes")
    source = policy_guard.require_current_native(policy_guard.source_contract(binding))
    require(binding.get("runtime_contract", {}).get("compiler_policy") == compiler_policy()
            and binding.get("cache_epoch") == policy_guard.CACHE_EPOCH
            and type(binding.get("compiler_policy_execution")) is dict
            and binding["compiler_policy_execution"].get("mode") in
                (policy_guard.MODE, policy_guard.STRONG_PROGRESS_MODE)
            and binding["compiler_policy_execution"] == policy_guard.execution_contract(
                source, binding["compiler_policy_execution"].get("mode"),
                binding["compiler_policy_execution"].get("donor") if
                binding["compiler_policy_execution"].get("mode") == policy_guard.STRONG_PROGRESS_MODE else None),
            "Complete current source or explicit compiler policy differs")
    expected = os.environ.get("P196_FINAL_BINDING_SHA256")
    if expected is not None:
        require(file_identity(path)["sha256"] == expected, "Binding bytes differ from workflow pin")
    return binding


def assert_source(root, binding):
    state = source_state(root, binding["candidate_commit"], binding["candidate_tree"])
    require(state == binding["source"], "Current complete source state differs from the sealed candidate")
    return {key: value for key, value in state.items()
            if key not in ("tracked_inventory", "mathematical_inputs", "source_modules_sha256", "native_inputs")}


def cache_source(binding, binding_path):
    return {"binding_sha256": file_identity(binding_path)["sha256"],
            "candidate_commit": binding["candidate_commit"],
            "candidate_tree": binding["candidate_tree"],
            "tracked_fingerprint_sha256": binding["source"]["tracked_fingerprint_sha256"],
            "mathematical_fingerprint_sha256": binding["source"]["mathematical_fingerprint_sha256"],
            "cache_epoch": binding["cache_epoch"]}


def evidence_directory(root, evidence):
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    require(not evidence.is_relative_to(root), "Evidence must be outside the candidate")
    evidence.mkdir(parents=True, exist_ok=True)
    return evidence


def cache_contents(cache):
    """Inventory exactly the cache paths transported by this workflow."""
    cache = Path(cache)
    require(not cache.is_symlink(), "Cache root cannot be a symlink")
    files, directories = {}, []
    build = cache / "build"
    require(not build.is_symlink(), "Project build cache cannot be a symlink")
    if build.exists():
        require(build.is_dir(), "Project build cache must be a directory")
        for directory, children, names in os.walk(build, followlinks=False):
            directory = Path(directory)
            require(not directory.is_symlink(), "Cache directory cannot be a symlink")
            directories.append(directory.relative_to(cache).as_posix())
            for child in children:
                require(not (directory / child).is_symlink(), "Cache subtree cannot be a symlink")
            for name in names:
                path = directory / name
                entry = file_identity(path)
                entry["mode"] = oct(stat.S_IMODE(path.stat().st_mode))
                files[path.relative_to(cache).as_posix()] = entry
    for name in ("kernel-replay-ok.json", "p196-runtime-binding.json"):
        path = cache / name
        if path.exists() or path.is_symlink():
            entry = file_identity(path)
            entry["mode"] = oct(stat.S_IMODE(path.stat().st_mode))
            files[name] = entry
    return {"files": dict(sorted(files.items())), "directories": sorted(directories)}


def cache_check(root, binding_path, evidence):
    binding = load_binding(binding_path)
    _bound, policy_binding, policy_authorization = policy_guard.authorize(binding_path)
    if binding["compiler_policy_execution"]["mode"] == policy_guard.DURABLE_PROGRESS_MODE:
        from compilation_progress import durable_cache_check
        evidence = evidence_directory(root, evidence)
        summary = assert_source(root, binding)
        literal_audits.before(root, binding, evidence)
        return durable_cache_check(root, evidence, binding, summary, policy_binding,
                                   policy_authorization,
                                   file_identity(evidence / "literal-audits-before.json"))
    if binding["compiler_policy_execution"]["mode"] in (policy_guard.PROGRESS_MODE, policy_guard.STRONG_PROGRESS_MODE):
        from compilation_progress import cache_check as progress_cache_check
        evidence = evidence_directory(root, evidence)
        summary = assert_source(root, binding)
        literal_audits.before(root, binding, evidence)
        return progress_cache_check(root, evidence, binding, summary, policy_binding,
                                    policy_authorization,
                                    file_identity(evidence / "literal-audits-before.json"))
    policy_guard.require_empty_cache(root)
    evidence = evidence_directory(root, evidence)
    summary = assert_source(root, binding)
    literal_audits.before(root, binding, evidence)
    cache = Path(root) / "lean/.lake"
    require(not cache.is_symlink(), "Cache root cannot be a symlink")
    marker = cache / CACHE_MARKER
    if marker.exists() or marker.is_symlink():
        saved = strict_json(marker)
        require(saved.get("schema_version") == 1 and saved.get("source") == cache_source(binding, binding_path),
                "Restored cache is not bound to this exact final candidate and controller")
        require(saved.get("contents") == cache_contents(cache),
                "Restored project artifacts or replay ledger differ from saved progress")
        action = "resume-identical-final-candidate"
    else:
        require(not cache.exists() or not any(cache.iterdir()),
                "A fresh final gate must start with an empty project cache")
        saved, action = None, "fresh-empty-project-cache"
    receipt = {"schema_version": 1, "action": action, "source": summary,
               "cache_source": cache_source(binding, binding_path), "previous_marker": saved,
               "recorded_at": now(), "native_verification": "not-run", "main_updated": False,
               "compiler_policy": compiler_policy(), "policy_binding": policy_binding,
               "root_policy_authorization": policy_authorization,
               "literal_audit_inputs": file_identity(evidence / "literal-audits-before.json")}
    write_new(evidence / "cache-source-check.json", receipt)
    return receipt


def runtime_identity(runtime_path, binding):
    receipt = strict_json(runtime_path)
    require(receipt.get("status") == "tools-prepared" and receipt.get("toolchain") == TOOLCHAIN,
            "Runtime preparation did not succeed for the pinned toolchain")
    require(receipt.get("lean_commit") == LEAN_COMMIT and receipt.get("checker_commit") == CHECKER_COMMIT,
            "Runtime source pins differ")
    require(receipt["lean"]["githash"] == LEAN_COMMIT
            and receipt["checker_source"]["commit"] == CHECKER_COMMIT
            and receipt["checker_source"]["clean_before_and_after_build"] is True,
            "Prepared native source identities differ")
    policy = compiler_policy()
    require(receipt.get("compiler_policy") == policy
            and receipt["lean"].get("compiler_policy") == policy
            and binding["runtime_contract"]["compiler_policy"] == policy,
            "Actual prepared compiler policy differs")
    require(Path(receipt["lean"]["wrapper"]["path"]).read_bytes() ==
            compiler_wrapper_bytes(Path(receipt["lean"]["native"]["path"]))
            and Path(receipt["checker_wrapper"]["path"]).read_bytes() ==
            wrapper_bytes(Path(receipt["checker_native"]["path"])),
            "Actual compiler/checker wrapper recipe differs")
    require(receipt["lean_shared_library"]["path"] == str(
        Path(receipt["lean"]["native"]["path"]).parent.parent / "lib/lean/libleanshared.so"),
        "Prepared shared library does not belong to the selected official compiler tree")
    observed = {}
    for name, entry in (("lean_native", receipt["lean"]["native"]),
                        ("lean_wrapper", receipt["lean"]["wrapper"]),
                        ("checker_native", receipt["checker_native"]),
                        ("checker_wrapper", receipt["checker_wrapper"]),
                        ("lean_shared_library", receipt["lean_shared_library"])):
        path = Path(entry["path"])
        identity = file_identity(path)
        require(identity == {key: entry[key] for key in ("sha256", "bytes")},
                "Prepared runtime bytes changed: " + name)
        require(oct(stat.S_IMODE(path.stat().st_mode)) == entry["mode"]
                and (name == "lean_shared_library" or os.access(path, os.X_OK)),
                "Prepared runtime permissions changed: " + name)
        observed[name] = identity
    for name, value in {"wall_seconds": 1200, "cpu_seconds": 1200,
                        "virtual_memory_kib": 8388608, "stack_kib": 65536}.items():
        require(receipt.get(name) == value and receipt["lean"].get(name) == value,
                "Resource limit contract differs: " + name)
    return {"toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT, "checker_commit": CHECKER_COMMIT,
            "lean_version": receipt["lean"]["version"],
            "lean_native": observed["lean_native"], "checker_native": observed["checker_native"],
            "lean_shared_library": observed["lean_shared_library"],
            "historical_shared_library_equality": None,
            "compiler_policy": policy}, receipt


def check_environment(binding, runtime):
    require(not [name for name in BANNED_ENV if name in os.environ], "Uncontrolled compiler or Python selector")
    require(os.environ.get("PYTHONOPTIMIZE", "0") in ("", "0"), "Python optimization must be disabled")
    require(os.environ.get("P196_CANDIDATE_COMMIT") == binding["candidate_commit"]
            and os.environ.get("P196_CANDIDATE_TREE") == binding["candidate_tree"], "Provider candidate fields differ")
    expected_exports = {"LEAN4CHECKER": runtime["checker_wrapper"]["path"],
                        "LEAN_NUM_THREADS": "1", "ELAN_TOOLCHAIN": TOOLCHAIN,
                        "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1",
                        "KERNEL_REPLAY_CHUNK_SIZE": "1"}
    require(runtime.get("exports") == expected_exports, "Prepared runtime export domain differs")
    for name, value in expected_exports.items():
        require(os.environ.get(name) == value, "Runtime export differs: " + name)
    require(os.environ.get("GITHUB_ACTIONS") == "true", "This runtime controller requires actual GitHub Actions")
    require(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm", "Unexpected provider repository")
    for name in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", os.environ.get(name, "")) is not None, "Missing actual provider run identity")
    require(all(os.environ.get(name) for name in PROVIDER_KEYS), "Incomplete actual provider context")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]) is not None, "Invalid actual control commit")


def provider_context():
    return {name: os.environ[name] for name in PROVIDER_KEYS}


def before(root, binding_path, evidence):
    binding = load_binding(binding_path)
    _bound, policy_binding, policy_authorization = policy_guard.authorize(binding_path)
    evidence = evidence_directory(root, evidence)
    summary = assert_source(root, binding)
    runtime_path = evidence / "runtime/runtime-preparation.json"
    runtime_key, runtime = runtime_identity(runtime_path, binding)
    check_environment(binding, runtime)
    cache = strict_json(evidence / "cache-source-check.json")
    require(cache["cache_source"] == cache_source(binding, binding_path), "Cache preflight binding differs")
    if binding["compiler_policy_execution"]["mode"] in (policy_guard.PROGRESS_MODE, policy_guard.STRONG_PROGRESS_MODE, policy_guard.DURABLE_PROGRESS_MODE):
        from compilation_progress import validate_before
        validate_before(root, evidence, binding, runtime_key, runtime, cache,
                        policy_binding, policy_authorization)
    else:
        require(cache["action"] == "fresh-empty-project-cache" and cache["previous_marker"] is None
                and cache.get("compiler_policy") == compiler_policy()
                and cache.get("policy_binding") == policy_binding
                and cache.get("root_policy_authorization") == policy_authorization,
                "Only the actual fresh-cache policy preflight is admitted")
        setup = runtime.get("compiler_policy_transition", {})
        cache_pin, _ = policy_guard.read_file(evidence / "cache-source-check.json", 1024 * 1024)
        require(setup.get("status") == "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP"
                and setup.get("binding") == policy_binding and setup.get("preflight") == cache_pin
                and setup.get("root_authorization") == policy_authorization
                and setup.get("compiler_policy") == compiler_policy()
                and setup.get("inherited_replay_acceptance") is False,
                "Runtime did not consume the actual fresh source-policy preflight")
    policy_guard.require_fresh_replay_start(root, evidence, runtime, compiler_policy())
    require(cache["literal_audit_inputs"] == file_identity(evidence / "literal-audits-before.json"),
            "Pinned literal audit preflight changed")
    require(not (evidence / "final-verification.json").exists()
            and not (evidence / "canonical-verification.json").exists(), "Native evidence already exists")
    receipt = {"schema_version": 1, "status": "ready-for-full-verification", "recorded_at": now(),
               "source": summary, "runtime": runtime_key, "runtime_receipt": file_identity(runtime_path),
               "provider_context": provider_context(),
               "cache_source": cache_source(binding, binding_path),
               "python_executable": str(Path(sys.executable).resolve()),
               "literal_audit_inputs": cache["literal_audit_inputs"],
               "native_verification": "not-run", "main_updated": False}
    write_new(evidence / "source-before.json", receipt)
    return receipt


def after(root, binding_path, evidence):
    binding = load_binding(binding_path)
    policy_guard.authorize(binding_path)
    evidence = evidence_directory(root, evidence)
    summary = assert_source(root, binding)
    prior = strict_json(evidence / "source-before.json")
    runtime_path = evidence / "runtime/runtime-preparation.json"
    runtime_key, runtime = runtime_identity(runtime_path, binding)
    check_environment(binding, runtime)
    require(prior["source"] == summary and prior["runtime"] == runtime_key
            and prior["runtime_receipt"] == file_identity(runtime_path)
            and prior["cache_source"] == cache_source(binding, binding_path),
            "Source or prepared runtime changed across the native phase")
    phase_path = evidence / "canonical-verification.json"
    raw_path = evidence / "final-verification.json"
    phase = strict_json(phase_path)
    require(prior.get("provider_context") == provider_context()
            and phase.get("run") == prior["provider_context"],
            "Native phase does not belong to this actual job and preflight")
    require(phase.get("argv") == [prior["python_executable"], "-B", "tools/verify.py",
                                  "--report-json", str(raw_path)], "Native argv differs from the exact full command")
    validated = validate_full_report(Path(root).resolve(), raw_path,
                                     binding["candidate_commit"], binding["candidate_tree"],
                                     runtime_path, phase_path, PACKAGE / "vendor")
    policy_guard.require_complete_fresh_replay(validated, binding)
    require(prior["literal_audit_inputs"] == file_identity(evidence / "literal-audits-before.json"),
            "Literal audit preflight changed during native work")
    literal_result = literal_audits.after(root, binding, evidence, provider_context())
    require(assert_source(root, binding) == summary, "Source changed during report validation")
    receipt = {"schema_version": 1, "status": "passed-final-integrated-full-verification",
               "recorded_at": now(), "candidate_commit": binding["candidate_commit"],
               "candidate_tree": binding["candidate_tree"], "source": summary,
               "provider_context": provider_context(),
               "source_before": file_identity(evidence / "source-before.json"),
               "runtime_receipt": file_identity(runtime_path), "phase_receipt": file_identity(phase_path),
               "raw_report": file_identity(raw_path), "validated_report": validated,
               "raw_report_modified": False, "main_updated": False,
               "compiler_policy": compiler_policy(),
                "fresh_official_kernel_replays": binding["source"]["counts"]["active_modules"],
               "accepted_unchanged_replays": 0, "literal_type_audits": literal_result,
               "scope": "Actual full verifier invocation on this exact final candidate; publication is separate"}
    write_new(evidence / "final-full-gate.json", receipt)
    return receipt


def cache_save(root, binding_path, evidence):
    binding = load_binding(binding_path)
    policy_guard.authorize(binding_path)
    evidence = evidence_directory(root, evidence)
    summary = assert_source(root, binding)
    prior = strict_json(evidence / "source-before.json")
    runtime_key, runtime = runtime_identity(evidence / "runtime/runtime-preparation.json", binding)
    check_environment(binding, runtime)
    require(prior["source"] == summary and prior["runtime"] == runtime_key,
            "Do not preserve cache after a source/runtime change")
    require(prior.get("provider_context") == provider_context()
            and prior["runtime_receipt"] == file_identity(evidence / "runtime/runtime-preparation.json"),
            "Do not preserve cache after a provider or runtime-receipt change")
    cache = Path(root) / "lean/.lake"
    require(cache.is_dir() and not cache.is_symlink(), "Missing regular project cache")
    marker = {"schema_version": 1, "source": cache_source(binding, binding_path), "runtime": runtime_key,
              "contents": cache_contents(cache),
              "native_acceptance": "not-asserted; inspect original full report and final receipt"}
    path = cache / CACHE_MARKER
    if path.exists() or path.is_symlink():
        old = strict_json(path)
        require(old.get("source") == marker["source"] and old.get("runtime") == marker["runtime"],
                "Existing final cache source/runtime differs")
        # Replace only our authenticated marker after the full native attempt.
        # Original preflight retains the prior marker and its exact content map.
        temporary = cache / (CACHE_MARKER + ".next")
        write_new(temporary, marker)
        os.replace(temporary, path)
    else:
        write_new(path, marker)
    receipt = {"schema_version": 1, "status": "source-bound-progress-preserved",
               "marker": file_identity(path), "native_acceptance": "not-asserted", "main_updated": False}
    write_new(evidence / "cache-save-guard.json", receipt)
    return receipt


def render(binding_path, output, branch, controller_commit, controller_tree):
    binding = load_binding(binding_path)
    require(branch == "main", "This FULL producer requires exact existing MAIN")
    mode = binding["compiler_policy_execution"]["mode"]
    expected_schema = "p196.full-fresh.main-execution-authorization.v1"
    expected_status = "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT"
    if mode == policy_guard.STRONG_PROGRESS_MODE:
        from compilation_progress import STRONG_AUTHORIZATION_SCHEMA, STRONG_AUTHORIZATION_STATUS
        expected_schema, expected_status = STRONG_AUTHORIZATION_SCHEMA, STRONG_AUTHORIZATION_STATUS
    _auth_pin, auth_raw = policy_guard.read_file(PACKAGE / "compiler-policy-authorization.json", 65536, True)
    auth = policy_guard.parse(auth_raw)
    require(auth.get("schema") == expected_schema
            and auth.get("status") == expected_status
            and auth.get("executor") == policy_guard.EXECUTOR
            and auth.get("repository") == policy_guard.REPOSITORY
            and auth.get("branch") == "refs/heads/main"
            and auth.get("workflow_path") == policy_guard.WORKFLOW_PATH
            and auth.get("binding") == _binding_pin(binding_path)
            and auth.get("candidate") == {"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]}
            and auth.get("controller") == {"commit": controller_commit, "tree": controller_tree},
            "Current Root authorization does not bind the selected detached controller")
    for value in (controller_commit, controller_tree, *auth.get("main_before", {}).values()):
        require(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value),
                "An actual immutable controller or MAIN boundary remains unbound")
    require(set(auth.get("main_before", {})) == {"commit", "tree"},
            "Both exact preceding MAIN identities are required")
    for name in ("root_source_approval", "root_input_approval", "ownership_receipt"):
        policy_guard.valid_pin(auth.get(name))
    provider = auth.get("provider", {})
    require(set(provider) == {"actor", "actor_id", "repository_id", "owner_id"}
            and type(provider["actor"]) is str and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]{0,99}", provider["actor"])
            and all(type(provider[name]) is str and re.fullmatch(r"[1-9][0-9]{0,19}", provider[name])
                    for name in ("actor_id", "repository_id", "owner_id")),
            "Actual provider identity remains unbound")
    import base64
    encoded = base64.b64encode(auth_raw).decode("ascii")
    fragments = [encoded[i:i + 10000] for i in range(0, len(encoded), 10000)]
    require(0 < len(fragments) <= 9, "Root authorization fragment bound")
    values = {"@@CANDIDATE_COMMIT@@": binding["candidate_commit"],
              "@@CANDIDATE_TREE@@": binding["candidate_tree"],
              "@@BINDING_SHA256@@": file_identity(binding_path)["sha256"],
              "@@POLICY_AUTHORIZATION_SHA256@@": _auth_pin["sha256"],
              "@@CONTROL_COMMIT@@": controller_commit, "@@CONTROL_TREE@@": controller_tree,
              "@@MAIN_BEFORE_COMMIT@@": auth["main_before"]["commit"],
              "@@MAIN_BEFORE_TREE@@": auth["main_before"]["tree"],
              "@@ACTOR@@": provider["actor"], "@@ACTOR_ID@@": provider["actor_id"],
              "@@REPOSITORY_ID@@": provider["repository_id"], "@@OWNER_ID@@": provider["owner_id"],
              "@@AUTH_FRAGMENT_ENV@@": "\n".join("          P196_AUTH_%02d: '%s'" % (i, part)
                                                for i, part in enumerate(fragments)),
              "@@AUTH_FRAGMENT_COUNT@@": str(len(fragments))}
    text = (PACKAGE / "workflow.yml.in").read_text()
    if mode == policy_guard.STRONG_PROGRESS_MODE:
        from compilation_progress import render_strong_workflow
        text = render_strong_workflow(text, binding, auth)
    for key, value in values.items():
        require(key in text, "Missing workflow placeholder: " + key)
        text = text.replace(key, value)
    require("@@" not in text, "Unresolved workflow placeholder")
    run_bodies = re.findall(r"(?m)^        run: \|\n((?:          .*\n|\n)*)", text)
    require(run_bodies and all(len("\n".join(line[10:] for line in body.splitlines())) <= 21000
                               for body in run_bodies),
            "Every concrete Actions run block must fit its own 21000-character limit")
    with Path(output).open("x", encoding="utf-8") as stream:
        stream.write(text)
    return {"workflow": file_identity(output), "activation": "not-performed", "main_updated": False}


def _binding_pin(path):
    return policy_guard.read_file(path, binding_codec.MAX_WIRE)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("seal")
    p.add_argument("--root", type=Path, required=True)
    p.add_argument("--commit", required=True)
    p.add_argument("--tree", required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--cache-epoch", default=policy_guard.CACHE_EPOCH)
    p = sub.add_parser("render")
    p.add_argument("--binding", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--branch", required=True)
    p.add_argument("--controller-commit", required=True)
    p.add_argument("--controller-tree", required=True)
    for name in ("cache-check", "before", "after", "cache-save"):
        p = sub.add_parser(name)
        p.add_argument("--root", type=Path, required=True)
        p.add_argument("--binding", type=Path, required=True)
        p.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "seal":
        result = seal(args.root, args.commit, args.tree, args.output, args.cache_epoch)
        print(json.dumps({"binding": file_identity(args.output), "source": result["source"]["counts"],
                          "native_verification": "not-run"}, sort_keys=True))
    elif args.command == "render":
        print(json.dumps(render(args.binding, args.output, args.branch, args.controller_commit, args.controller_tree), sort_keys=True))
    else:
        function = {"cache-check": cache_check, "before": before, "after": after, "cache-save": cache_save}[args.command]
        result = function(args.root.resolve(), args.binding, args.evidence)
        print(json.dumps({"status": result.get("status", result.get("action")), "main_updated": False}, sort_keys=True))


if __name__ == "__main__":
    main()
