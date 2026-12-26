#!/usr/bin/env python3
"""Restore105 accepted279 products plus147 compiled-only285 cache products.

The genuine11937-byte ledger is copied unchanged. Only the repaired leaf is built;
all22 SAME-object FIRST replays and24 full imported statements remain mandatory.
"""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import time

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
HELPER_BLOBS = {
    "Registry.json": "70794ade0c79891d5177c8f703eba0b1626d659f",
    "check.py": "db86496fe6c1f85fa3b86189eec91c53f645b4ee",
    "collect_evidence.py": "a2461b23bab748f519ef371411895c2c96e3a1fa",
    "corridor_inputs.py": "46312771e7f279337d39cb422c712fb9e6918bb4",
    "fetch_original285.py": "d9d737f17653bd6cefb94f52ae09dc3fb31969bc",
    "original279-spec.json": "b4f0f47b992e18c52b7aa78f2aad3fee95bdafe8",
    "original279_authority.py": "4cda97337d38213786ef5ecea50df937a8d02644",
    "original285-provider.json": "1d1641c9cb59fa906e9e9c22e1374397e38908df",
    "original285-spec.json": "fab7616b8d010504afbe8e67e44915d95465dc6e",
    "original285_authority.py": "a2af43a8b2a9ab49d2fd90ece2de0a97fad2d4c6",
    "preflight.py": "30b6d09726e9c6d86fa7545ebd17b496b1fe8c61",
    "run_imported_audits.py": "f4da2bbd97a7d288ef63b0b68faaebc88fc1d96e",
    "target_constants.py": "c870d40938435d18cebd60da59de5ccb1a3f77a4"
}
INPUTS_BLOB = "46312771e7f279337d39cb422c712fb9e6918bb4"
_bootstrap = _PACKET / "corridor_inputs.py"
assert _bootstrap.is_file() and not _bootstrap.is_symlink()
_bootstrap_raw = _bootstrap.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_bootstrap_raw)).encode() + b"\0" + _bootstrap_raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("corridor22_core_primitives", _bootstrap)
assert _loader is not None and _loader.loader is not None
c = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(c)
t = c.t
for _name in dir(t):
    if _name.isupper():
        globals()[_name] = getattr(t, _name)
require = c.require
git_blob, record, parse_json = c.git_blob, c.record, c.parse_json
source_path, build_paths = c.source_path, c.build_paths
INTAKE_SCHEMA = "p196-corridor22-105-accepted-147-compiled-intake-v1"
AFTER_SCHEMA = "p196-corridor22-final259-preservation-v1"
ACCEPTANCE_SCHEMA = "p196-corridor22-22-first-24-full-acceptance-v1"
APPLICATION_SUCCESS = "ACCEPTED105_AND_COMPILED_ONLY147_READY_FOR22_FIRSTS"

def _load_local(filename, module_name):
    raw = c.regular_bytes(_PACKET, filename)
    require(c.git_blob(raw) == HELPER_BLOBS[filename], "Exact current helper changed: " + filename)
    loader = importlib.util.spec_from_file_location(module_name, _PACKET / filename)
    require(loader is not None and loader.loader is not None, "Cannot load pinned helper")
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    return module


a = _load_local("original285_authority.py", "corridor22_original285_authority")
g = _load_local("fetch_original285.py", "corridor22_original285_fetch")
require(a.SPEC_RAW == g.a.SPEC_RAW, "Current helpers disagree on exact original285 authority")
f = a.f
SPEC = a.SPEC
AXIOMS = set(t.AXIOMS)


def regular_bytes(root, name, max_bytes=32 * 1024 * 1024):
    return c.regular_bytes(root, name, max_bytes)


def require_bound_parent_spec():
    parent = a.require_spec()
    g.saved_provider_records()
    return parent


def require_application_target_pins():
    c.require_target_contract()
    for name, pin in HELPER_BLOBS.items():
        require(isinstance(pin, str) and re.fullmatch(r"[0-9a-f]{40}", pin)
                and git_blob(regular_bytes(_PACKET, name)) == pin,
                "A current source/helper pin differs: " + name)
    require(HELPER_BLOBS["corridor_inputs.py"] == INPUTS_BLOB, "Current primitive pin differs")
    return True


def expected_manifest(restorer_blob, base_commit):
    require(isinstance(restorer_blob, str) and re.fullmatch(r"[0-9a-f]{40}", restorer_blob)
            and (base_commit is None or isinstance(base_commit, str)
                 and re.fullmatch(r"[0-9a-f]{40}", base_commit)), "Invalid current CORE/base pin")
    require_application_target_pins()
    return {
        "schema": "p196-source35-corridor22-application-v1",
        "base_commit": base_commit,
        "restorer_source_git_blob": restorer_blob,
        "packet": APPLICATION_PACKET,
        "runtime": APPLICATION_RUNTIME,
        "registry_key": APPLICATION_PROJECT,
        "registry_path": "lean/registry.d/" + APPLICATION_PROJECT + ".json",
        "workflow_path": APPLICATION_WORKFLOW,
        "targets": copy.deepcopy(APPLICATION_SOURCE_INPUTS),
        "endpoints": copy.deepcopy(APPLICATION_AUDITS),
        "imported_audit_inputs": copy.deepcopy(APPLICATION_IMPORTED_AUDIT_INPUTS),
        "audit_explicit_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "audit_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
        "audit_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
        "audit_proof_delimiters": copy.deepcopy(APPLICATION_AUDIT_DELIMITERS),
        "source_proof_delimiters": copy.deepcopy(APPLICATION_SOURCE_DELIMITERS),
        "source_audit_declarations": copy.deepcopy(APPLICATION_SOURCE_AUDITS),
        "allowed_standard_imports": copy.deepcopy(APPLICATION_STANDARD_IMPORTS),
        "fresh_module_dependencies": copy.deepcopy(APPLICATION_FRESH_DEPENDENCIES),
        "source_graph": copy.deepcopy(APPLICATION_SOURCE_GRAPH),
        "compile_closure": copy.deepcopy(APPLICATION_COMPILE_CLOSURE),
        "full_support_literals": copy.deepcopy(APPLICATION_SUPPORT_LITERALS),
        "expected_new_modules": 22,
        "expected_new_builds": 1,
        "expected_first_replays": 22,
        "expected_full_endpoints": 24,
        "expected_explicit_arguments": 382,
        "expected_retained_modules": 15,
        "expected_retained_products": 105,
        "expected_installed_files_including_genuine_ledger": 253,
        "expected_fresh_products": 154,
        "expected_new_build_products": 7,
        "expected_compiled_cache_modules": 21,
        "expected_compiled_cache_products": 147,
        "expected_protected_modules": 36,
        "expected_protected_products": 252,
        "compiled_cache_modules": copy.deepcopy(APPLICATION_COMPILE_CACHE_MODULES),
        "compiled_cache_product_paths": copy.deepcopy(APPLICATION_COMPILE_CACHE_PRODUCT_PATHS),
        "new_build_modules": copy.deepcopy(APPLICATION_NEW_BUILD_MODULES),
        "compiled_cache_authority": "WHOLE285_BOUND_BYTES_AND_SAME_SOURCE_GRAPH;NO_PRIOR_ACCEPTANCE",
        "expected_final_products": 259,
        "expected_imported_modules": 13,
        "expected_mathematical_source_closure": 35,
        "expected_custody_source_graph": 37,
        "retained_modules": copy.deepcopy(APPLICATION_ACCEPTED_MODULES),
        "retained_accepted_keys": copy.deepcopy(APPLICATION_ACCEPTED_KEYS),
        "retained_source_pins": copy.deepcopy(APPLICATION_ACCEPTED_SOURCES),
        "retained_owner_pins": copy.deepcopy(APPLICATION_OWNER_PINS),
        "retained_product_records": copy.deepcopy(ORIGINAL279_PRODUCTS),
        "genuine_current279_baseline_ledger": copy.deepcopy(ORIGINAL279_LEDGER),
        "owner_source_visibility": "ALL_OWNER_REGISTERED_CANONICAL_SOURCES_UNCHANGED_AT_IMMEDIATE_BASE",
        "current_acquisition_carrier": copy.deepcopy(SPEC["parent"]),
        "retained_inner_custody": copy.deepcopy(SPEC["retained_inner"]),
        "compiler_observation_contract": copy.deepcopy(SPEC["compiler_observation"]),
        "original279_root_acceptance": a.p.SPEC["historical"]["root_acceptance"],
        "original279_independent_acceptance": a.p.SPEC["historical"]["independent_acceptance"],
        "old_original_provider_acquisitions": 0,
        "current_parent_acquisitions": 1,
        "original279_acquisitions": 0,
        "original285_acquisitions": 1,
        "separate_capsule_acquisitions": 0,
        "historical_semantic_controller_calls": 0,
        "complete_parent_archive_retention_required": True,
        "helper_blobs": copy.deepcopy(HELPER_BLOBS),
        "protected_control_sha256": copy.deepcopy(CONTROL_PINS),
        "protected_control_paths": copy.deepcopy(CONTROLS),
        "source_assembly_indexes": copy.deepcopy(SOURCE_ASSEMBLY_INDEXES),
        "source_peer_indexes": copy.deepcopy(SOURCE_PEER_INDEXES),
        "source_assembly_review_index": copy.deepcopy(SOURCE_ASSEMBLY_REVIEW_INDEX),
        "source_repair_index": SOURCE_REPAIR_INDEX,
        "source_repair_peer_index": SOURCE_REPAIR_PEER_INDEX,
        "canonical_verifier": copy.deepcopy(CANONICAL_VERIFIER),
        "source_validator": copy.deepcopy(SOURCE_VALIDATOR),
        "resource_limits": copy.deepcopy(RESOURCE_LIMITS),
        "ledger_policy": "COPY_CURRENT279_RAW;ADD_ONLY_22_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT",
        "historical_admission_boundary": "VALIDATE_WHOLE285;ACCEPTED279_SEMANTICS_UNCHANGED;21_CACHES_PENDING22_FIRSTS",
        "original_proof_reexecution_allowed": False,
        "current_runtime_authority": {"source_commit": None, "run_id": None, "job_id": None, "receipt": None, "keys": None, "ready": False},
    }


def current_manifest(root):
    require(_PACKET == Path(root).resolve(strict=True) / APPLICATION_PACKET,
            "Current packet is not the canonical checkout packet")
    raw = regular_bytes(_PACKET, "candidate-inputs.json")
    manifest = parse_json(raw, "Current corridor22 exact manifest")
    base = manifest["base_commit"]
    require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
            "Current activation base is still NULL")
    blob = git_blob(regular_bytes(_PACKET, "restore_inputs.py"))
    require(manifest == expected_manifest(blob, base), "Current complete corridor22 manifest differs")
    return raw, manifest


def validate_packet_sources(root):
    pins = c.validate_packet_sources(root)
    for name, blob in HELPER_BLOBS.items():
        raw = regular_bytes(root, APPLICATION_PACKET + "/" + name)
        require(git_blob(raw) == blob, "Exact source helper differs")
        pins[APPLICATION_PACKET + "/" + name] = record(raw)
    return pins


def validate_checkout_sources(root):
    pins = c.validate_checkout_sources(root)
    for owner_pin in APPLICATION_OWNER_PINS:
        path = owner_pin["path"]
        raw = regular_bytes(root, path)
        require(git_blob(raw) == owner_pin["git_blob"], "Frozen accepted owner changed: " + path)
        owner = parse_json(raw, "Current immutable accepted registry")
        entry = owner["projects"][owner_pin["project"]] if owner_pin["central"] else owner[owner_pin["project"]]
        require(set(owner_pin["modules"]) <= set(entry["modules"]),
                "An accepted module lost its exact registry owner")
        pins[path] = record(raw)
        # The unchanged canonical verifier requires every module of a visible owner.
        for module in entry["modules"]:
            source = source_path(module)
            pins[source] = record(regular_bytes(root, source))
    for path, digest in CONTROL_PINS.items():
        raw = regular_bytes(root, path)
        require(hashlib.sha256(raw).hexdigest() == digest, "Protected canonical control changed")
        pins[path] = record(raw)
    for path in CONTROLS:
        pins[path] = record(regular_bytes(root, path))
    return pins


def write_receipt(path, payload):
    return f.write_receipt(path, payload)


def runtime_paths():
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    paths = a.runtime_paths()
    return root, tmp, paths["zip_name"], paths["view_name"]


def protect_sources(root):
    pins = {**validate_packet_sources(root), **validate_checkout_sources(root)}
    names = set(pins) | {APPLICATION_PACKET + "/restore_inputs.py",
                        APPLICATION_PACKET + "/candidate-inputs.json", APPLICATION_WORKFLOW,
                        ".github/workflows/verify.yml"}
    for name in list(names):
        parent = Path(name).parent
        while parent != Path("."):
            names.add((parent / "AGENTS.md").as_posix())
            parent = parent.parent
    names.add("AGENTS.md")
    absent = []
    for name in sorted(names):
        path = root.joinpath(*c._relative(name))
        require(not path.is_symlink(), "Protected path is a symlink: " + name)
        if path.exists():
            pins[name] = record(regular_bytes(root, name))
        else:
            require(name.endswith("AGENTS.md"), "Required protected source absent: " + name)
            absent.append(name)
    return {"files": pins, "absent_instruction_files": absent}


def compare_protected(root, snapshot):
    require(protect_sources(root) == snapshot, "Current source/control/instruction set changed")


def installed_file_fingerprint(root, name):
    path = Path(root).joinpath(*c._relative(name))
    before = path.lstat()
    raw = regular_bytes(root, name)
    after = path.lstat()
    require(c._stable(before) == c._stable(after), "Product changed across fingerprint")
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "device": before.st_dev, "inode": before.st_ino, "size": before.st_size,
            "mtime_ns": before.st_mtime_ns, "ctime_ns": before.st_ctime_ns}


def module_key(root, module):
    stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
    h = hashlib.sha256(TOOLCHAIN.encode("utf-8"))
    h.update(regular_bytes(root, stem + ".olean"))
    h.update(regular_bytes(root, stem + ".trace"))
    return h.hexdigest()


def fingerprint_modules(root, modules):
    result = {name: installed_file_fingerprint(root, name)
              for module in modules for name in build_paths(module)}
    require(len(result) == 7 * len(modules), "Repeated product path")
    return result


def measured_compiler(root, phase):
    """Preserve both raw streams before any exit-code or exact-version decision."""
    require(phase in ("before-acquisition", "before-installation", "after-native"),
            "Unknown compiler observation phase")
    root = Path(root).resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    stem = APPLICATION_RUNTIME + "-compiler-" + phase
    stdout_name, stderr_name, receipt_name = stem + ".stdout", stem + ".stderr", stem + ".json"
    for name in (stdout_name, stderr_name, receipt_name):
        path = tmp / name
        require(not path.exists() and not path.is_symlink(), "Compiler observation already exists")
    command = ["lake", "env", "lean", "--version"]
    observation = {
        "schema": "p196-corridor22-compiler-observation-v1", "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "phase": phase,
        "command": command, "cwd": str(root / "lean"), "timeout_seconds": 30,
        "expected_version": COMPILER_VERSION, "stderr_used_for_version": False,
        "returncode": None, "stdout": None, "stderr": None, "timed_out": False,
        "acceptance_claimed": False,
    }
    write_receipt(tmp / receipt_name, observation)
    started = time.monotonic()
    failure = None
    stdout_raw, stderr_raw = b"", b""
    try:
        result = subprocess.run(command, cwd=root / "lean",
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                timeout=30, check=False)
        stdout_raw, stderr_raw = result.stdout, result.stderr
        observation["returncode"] = result.returncode
    except subprocess.TimeoutExpired as error:
        stdout_raw, stderr_raw = error.stdout or b"", error.stderr or b""
        observation["timed_out"] = True
        failure = error
    except BaseException as error:
        failure = error
    observation["elapsed_seconds"] = time.monotonic() - started
    require(isinstance(stdout_raw, bytes) and isinstance(stderr_raw, bytes),
            "Compiler did not return binary streams")
    # Each raw stream is durable before return-code, UTF-8, or version checks.
    f._owned_file_write(tmp, stdout_name, stdout_raw)
    f._owned_file_write(tmp, stderr_name, stderr_raw)
    observation.update({"status": "RAW_STREAMS_RETAINED",
                        "stdout": {"path": stdout_name, "record": record(stdout_raw)},
                        "stderr": {"path": stderr_name, "record": record(stderr_raw)}})
    write_receipt(tmp / receipt_name, observation)
    try:
        if failure is not None:
            raise failure
        require(observation["returncode"] == 0, "Live compiler version command failed")
        text = stdout_raw.decode("utf-8", errors="strict").strip()
        require(text == COMPILER_VERSION, "Live compiler differs from the accepted4.19.0 authority")
    except BaseException as error:
        observation.update({"status": "FAILED_CLOSED",
                            "error": {"type": type(error).__name__, "message": str(error)}})
        write_receipt(tmp / receipt_name, observation)
        raise
    observation["status"] = "EXACT_COMPILER_VERSION_PASSED"
    write_receipt(tmp / receipt_name, observation)
    return text


def compiler_observation_record(root, tmp, phase):
    require(phase in ("before-acquisition", "before-installation", "after-native"),
            "Unknown compiler record phase")
    stem = APPLICATION_RUNTIME + "-compiler-" + phase
    raw = regular_bytes(tmp, stem + ".json")
    stdout_raw = regular_bytes(tmp, stem + ".stdout")
    stderr_raw = regular_bytes(tmp, stem + ".stderr")
    observation = parse_json(raw, "Current strict compiler observation")
    require(observation["schema"] == "p196-corridor22-compiler-observation-v1"
            and observation["status"] == "EXACT_COMPILER_VERSION_PASSED"
            and observation["source_commit"] == os.environ["GITHUB_SHA"]
            and observation["phase"] == phase
            and observation["command"] == ["lake", "env", "lean", "--version"]
            and observation["cwd"] == str(Path(root).resolve(strict=True) / "lean")
            and observation["timeout_seconds"] == 30 and observation["returncode"] == 0
            and observation["timed_out"] is False and observation["stderr_used_for_version"] is False
            and observation["expected_version"] == COMPILER_VERSION
            and observation["stdout"] == {"path": stem + ".stdout", "record": record(stdout_raw)}
            and observation["stderr"] == {"path": stem + ".stderr", "record": record(stderr_raw)}
            and observation["acceptance_claimed"] is False
            and stdout_raw.decode("utf-8", errors="strict").strip() == COMPILER_VERSION,
            "Saved compiler streams or exact strict result differ")
    return {"receipt": record(raw), "stdout": record(stdout_raw), "stderr": record(stderr_raw),
            "returncode": 0, "timeout_seconds": 30}


def check_compiler_before_acquisition():
    root, tmp, archive, view = runtime_paths()
    current_manifest(root)
    protected = protect_sources(root)
    c.require_fresh_products_absent(root)
    for path in a.runtime_paths().values():
        require(not path.exists() and not path.is_symlink(),
                "Compiler pre-intake observation must precede the original285 selection")
    partial = archive.with_name(archive.name + ".partial")
    require(not partial.exists() and not partial.is_symlink(), "Previous partial intake exists")
    text = measured_compiler(root, "before-acquisition")
    compare_protected(root, protected)
    receipt = regular_bytes(tmp, APPLICATION_RUNTIME + "-compiler-before-acquisition.json")
    print(json.dumps({"schema": "COMPACT_CORRIDOR22_COMPILER_OBSERVATION_V1",
                      "status": "EXACT_COMPILER_VERSION_PASSED",
                      "source_commit": os.environ["GITHUB_SHA"], "compiler_version": text,
                      "observation": record(receipt), "acceptance_claimed": False},
                     sort_keys=True))


def install_exact(root, name, raw, authority):
    a.require_live_authority(authority)
    expected = authority["ledger_raw"] if name == LEDGER else authority["products"].get(name)
    require(isinstance(expected, bytes) and raw == expected, "Installation lacks matching live raw authority")
    require(name in set(APPLICATION_PROTECTED_PRODUCT_PATHS) | {LEDGER},
            "Installation attempted a source or an unselected product")
    path = Path(root)
    parts = c._relative(name)
    for part in parts[:-1]:
        path = path / part
        if not path.exists():
            path.mkdir()
        require(path.is_dir() and not path.is_symlink(), "Install ancestor is redirected")
    path = path / parts[-1]
    require(not path.is_symlink(), "Install target is a symlink")
    if path.exists():
        require(regular_bytes(root, name) == raw, "Existing selected input differs")
        return False
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    finally:
        os.close(fd)
    require(regular_bytes(root, name) == raw, "Installed selected input differs")
    return True


def validate_acquisition(root, tmp, authority):
    """Current receipts are compared only after live whole285 and retained279 authentication."""
    a.require_live_authority(authority)
    compiler = g.require_preacquisition_compiler(root, tmp)
    paths = a.runtime_paths()
    download_raw = regular_bytes(tmp, paths["download_receipt"].name)
    selection_raw = regular_bytes(tmp, paths["selection_receipt"].name)
    download = parse_json(download_raw, "Actual sole original285 acquisition")
    selection = parse_json(selection_raw, "Current285 and retained279 raw views")
    expected_selection = {
        "schema": "p196-corridor22-original285-raw-selection-v1",
        "status": "COMPLETE_ORIGINAL285_MEMBER_VIEW_AUTHENTICATED",
        "source_commit": os.environ["GITHUB_SHA"],
        "raw_view": paths["view_name"].name, "outer285": authority["outer285"],
        "retained279_transport": authority["outer279"],
        "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
        "historical_semantic_controller_calls": 0, "acceptance_claimed": False}
    require(selection == expected_selection, "Current complete raw selection differs from live inputs")
    require(download["schema"] == "p196-corridor22-original285-download-v1"
            and download["status"] == "COMPLETE285_AND_RETAINED279_BYTES_AUTHENTICATED"
            and download["source_commit"] == os.environ["GITHUB_SHA"]
            and download["parent"] == SPEC["parent"]
            and download["saved_provider_records"] == g.saved_provider_records()
            and download["archive"] == authority["outer285"]["archive"]
            and download["outer285"] == authority["outer285"]
            and download["retained279_transport"] == authority["outer279"]
            and download["compiler_before_acquisition"] == compiler
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == download["original285_acquisitions"] == 1
            and download["original279_acquisitions"] == download["old_provider_acquisitions"]
                == download["fresh_provider_metadata_request_count"]
                == download["separate_capsule_acquisitions"] == download["accepted_input_compilations"]
                == download["accepted_input_replays"] == download["ledger_entries_synthesized"]
                == download["historical_semantic_controller_calls"] == 0
            and download["selection"] == record(selection_raw)
            and download["acceptance_claimed"] is False and 0 <= download["elapsed_seconds"] <= 300,
            "Actual sole285 acquisition or no-reacquisition accounting differs")
    return {"archive": authority["outer285"]["archive"], "outer285": authority["outer285"],
            "retained279_transport": authority["outer279"],
            "download_receipt": record(download_raw), "selection_receipt": record(selection_raw),
            "compiler_before_acquisition": compiler, "current_parent_acquisitions": 1,
            "original285_acquisitions": 1, "original279_acquisitions": 0,
            "old_original_provider_acquisitions": 0, "separate_capsule_acquisitions": 0,
            "historical_semantic_controller_calls": 0}


def prepare_restore_admit():
    root, tmp, archive, view = runtime_paths()
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Corridor22 restoration300-second limit exceeded")
    manifest_raw, manifest = current_manifest(root)
    preparation = tmp / (APPLICATION_RUNTIME + "-preparation.json")
    intake_path = tmp / (APPLICATION_RUNTIME + "-intake.json")
    for path in (preparation, intake_path):
        require(not path.exists() and not path.is_symlink(), "Current restoration receipt already exists")
    state = {"schema": "p196-corridor22-preparation-v1", "status": "STARTED",
             "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
             "manifest": record(manifest_raw), "accepted_input_compilations": 0,
             "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
             "source_overwrites": 0, "acceptance_claimed": False}
    write_receipt(preparation, state)
    try:
        protected = protect_sources(root)
        initial_target_products_absent = c.require_fresh_products_absent(root)
        # Only this complete live invocation establishes installation authority.
        authority = a.authenticate_inputs(root, remaining)
        acquisition = validate_acquisition(root, tmp, authority)
        compiler = measured_compiler(root, "before-installation")
        compiler_capture = compiler_observation_record(root, tmp, "before-installation")
        a.require_live_authority(authority)
        install = {**authority["products"], LEDGER: authority["ledger_raw"]}
        require(len(install) == 253 and len(authority["products"]) == 252,
                "Only105 accepted and147 compiled-only products plus the genuine279 ledger may be installed")
        state.update({"status": "COMPLETE_LIVE_AUTHORITY_VALIDATED_BEFORE_INSTALLATION",
                      "original_authority": authority["summary"], "acquisition": acquisition,
                      "protected_sources": protected,
                      "install_records": {name: record(raw) for name, raw in install.items()},
                      "fresh_products_absent": list(APPLICATION_NEW_BUILD_PRODUCT_PATHS),
                      "initial_target_products_absent": initial_target_products_absent})
        write_receipt(preparation, state)
        destinations = {}
        for name, raw in install.items():
            remaining()
            destinations[name] = {"record": record(raw),
                                  "newly_installed": install_exact(root, name, raw, authority)}
        for name, raw in install.items():
            require(regular_bytes(root, name) == raw, "Current retained input differs from actual authority")
        require({m: module_key(root, m) for m in APPLICATION_ACCEPTED_MODULES}
                    == APPLICATION_ACCEPTED_KEYS
                and {m: module_key(root, m) for m in APPLICATION_COMPILE_CACHE_MODULES}
                    == authority["cache_keys"]
                and regular_bytes(root, LEDGER) == authority["ledger_raw"],
                "Installed SAME-object keys or untouched current279 ledger differ")
        c.require_new_build_products_absent(root)
        compare_protected(root, protected)
        before = fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)
        require(len(before) == 252, "Wrong current252-product before epoch")
        elapsed = time.monotonic() - started
        remaining()
        intake = {
            "schema": INTAKE_SCHEMA, "status": APPLICATION_SUCCESS,
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "acquisition": acquisition,
            "target_modules": list(APPLICATION_MODULES), "requested_full_audits": list(APPLICATION_AUDITS),
            "explicit_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
            "full_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
            "full_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
            "original_authority": authority["summary"], "accepted_module_keys": authority["keys"],
            "compiled_only_module_keys": authority["cache_keys"],
            "compiled_only_trace_records": authority["cache_trace_records"],
            "compiled_only_status": "COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT",
            "installed_original_product_records": {name: record(raw) for name, raw in authority["products"].items()},
            "installed_dependency_fingerprints": before, "destinations": destinations,
            "genuine_original279_ledger": record(authority["ledger_raw"]),
            "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
            "foundation_key_present_in_genuine_ledger": False,
            "fresh_products_absent": list(APPLICATION_NEW_BUILD_PRODUCT_PATHS),
            "initial_target_products_absent": initial_target_products_absent,
            "protected_sources": protected, "compiler_version_observation": compiler,
            "compiler_observation_record": compiler_capture,
            "retained_modules": 15, "retained_products": 105,
            "compiled_only_modules": 21, "compiled_only_products": 147,
            "protected_products": 252, "installed_files_including_ledger": 253,
            "accepted_input_compilations": 0, "accepted_input_replays": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
            "historical_controller_calls": 0, "elapsed_seconds": elapsed,
        }
        write_receipt(intake_path, intake)
        state["status"] = "COMPLETE_252_PRODUCT_RESTORATION_WITH_GENUINE279_LEDGER"
        state["intake"] = record(regular_bytes(tmp, intake_path.name))
        state["elapsed_seconds"] = elapsed
        write_receipt(preparation, state)
        print(json.dumps({"status": APPLICATION_SUCCESS, "retained_modules": 15, "retained_products": 105,
                          "genuine_ledger_bytes": 11937, "foundation_ledger_key_present": False,
                          "retained_native2_keys": NATIVE2_RETAINED_KEYS,
                          "compiled_only_modules": 21, "protected_products": 252,
                          "fresh_builds_pending": 1, "first_replays_pending": 22,
                          "full_endpoints_pending": 24, "explicit_arguments": 382}, sort_keys=True))
        return intake
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED_NO_NATIVE_ACCEPTANCE"
        state["error"] = {"type": type(error).__name__, "message": str(error)}
        write_receipt(preparation, state)
        raise


def validate_intake(root, tmp, manifest_raw, manifest, authority):
    a.require_live_authority(authority)
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-intake.json")
    intake = parse_json(raw, "Current accepted105 and compiled-only147 intake")
    require(intake["schema"] == INTAKE_SCHEMA and intake["status"] == APPLICATION_SUCCESS
            and intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["base_commit"] == manifest["base_commit"]
            and intake["manifest"] == record(manifest_raw)
            and intake["acquisition"] == validate_acquisition(root, tmp, authority),
            "Current source/base/manifest/acquisition differs")
    require(intake["target_modules"] == APPLICATION_MODULES
            and intake["requested_full_audits"] == APPLICATION_AUDITS
            and intake["explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and intake["full_public_types"] == APPLICATION_PUBLIC_TYPES
            and intake["full_result_types"] == APPLICATION_RESULT_TYPES,
            "Current complete native22 type/audit scope differs")
    require(intake["original_authority"] == authority["summary"]
            and intake["accepted_module_keys"] == authority["keys"] == APPLICATION_ACCEPTED_KEYS
            and intake["compiled_only_module_keys"] == authority["cache_keys"]
            and intake["compiled_only_trace_records"] == authority["cache_trace_records"]
            and intake["compiled_only_status"] == "COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"
            and intake["installed_original_product_records"] == {
                name: record(data) for name, data in authority["products"].items()}
            and intake["genuine_original279_ledger"] == record(authority["ledger_raw"])
            and intake["retained_native2_keys"] == NATIVE2_RETAINED_KEYS
            and intake["foundation_key_present_in_genuine_ledger"] is False,
            "Current intake differs from newly authenticated full retained authority")
    install = {**authority["products"], LEDGER: authority["ledger_raw"]}
    require(set(intake["destinations"]) == set(install) and len(install) == 253,
            "Original installation scope differs")
    for name, data in install.items():
        row = intake["destinations"][name]
        require(set(row) == {"record", "newly_installed"}
                and row["record"] == record(data) and type(row["newly_installed"]) is bool,
                "An original destination record differs")
    require(intake["fresh_products_absent"] == APPLICATION_NEW_BUILD_PRODUCT_PATHS
            and intake["initial_target_products_absent"] == APPLICATION_FRESH_PRODUCT_PATHS
            and intake["retained_modules"] == 15 and intake["retained_products"] == 105
            and intake["compiled_only_modules"] == 21 and intake["compiled_only_products"] == 147
            and intake["protected_products"] == 252 and intake["installed_files_including_ledger"] == 253
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and intake["compiler_version_observation"] == COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler_observation_record(root, tmp, "before-installation")
            and 0 <= intake["elapsed_seconds"] <= 300, "Intake scope/limits differ")
    require(intake["installed_dependency_fingerprints"] ==
                fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)
            and len(intake["installed_dependency_fingerprints"]) == 252,
            "One of252 current protected byte/stat fingerprints changed")
    require({m: module_key(root, m) for m in APPLICATION_ACCEPTED_MODULES} == APPLICATION_ACCEPTED_KEYS
            and {m: module_key(root, m) for m in APPLICATION_COMPILE_CACHE_MODULES} == authority["cache_keys"],
            "An accepted or compiled-only SAME-object key changed")
    for name, data in authority["products"].items():
        require(regular_bytes(root, name) == data, "An original product changed: " + name)
    expected_preparation = {
        "schema": "p196-corridor22-preparation-v1",
        "status": "COMPLETE_252_PRODUCT_RESTORATION_WITH_GENUINE279_LEDGER",
        "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
        "source_overwrites": 0, "acceptance_claimed": False,
        "original_authority": authority["summary"], "acquisition": intake["acquisition"],
        "protected_sources": intake["protected_sources"],
        "install_records": {name: record(data) for name, data in install.items()},
        "fresh_products_absent": list(APPLICATION_NEW_BUILD_PRODUCT_PATHS),
        "initial_target_products_absent": list(APPLICATION_FRESH_PRODUCT_PATHS),
        "intake": record(raw), "elapsed_seconds": intake["elapsed_seconds"],
    }
    preparation_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-preparation.json")
    require(parse_json(preparation_raw, "Complete current preparation") == expected_preparation,
            "Current preparation differs from its full measured installation")
    compare_protected(root, intake["protected_sources"])
    return raw, intake


def validate_current_canonical(root, tmp, manifest, parent):
    report_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.json")
    log_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.log")
    report = parse_json(report_raw, "Current corridor22 canonical report")
    a.p.complete_report(report, "Current corridor22")
    require(report["schema"] == 1 and report["status"] == "passed" and report["errors"] == []
            and report["source_commit"] == os.environ["GITHUB_SHA"]
            and report["base"] == manifest["base_commit"] and report["mode"] == "changed"
            and report["toolchain"] == TOOLCHAIN
            and report["compiler_version"] == COMPILER_VERSION,
            "Current canonical source/base/compiler identity differs")
    require(report["requested_build_modules"] == sorted(APPLICATION_MODULES)
            and report["requested_audit_projects"] == [APPLICATION_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 22
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 24
            and report["kernel_replay_batch_size"] == 1,
            "Exact22-selected/24-source-audit canonical scope differs")
    require(all(report["phases"][phase]["status"] == "passed"
                for phase in ("rules", "build", "kernel_replay", "axioms"))
            and report["phases"]["rules"]["errors"] == []
            and report["phases"]["axioms"]["errors"] == [],
            "A canonical phase is incomplete")
    require(report["verification_script_sha256"] ==
                hashlib.sha256(regular_bytes(root, "tools/verify.py")).hexdigest()
            and report["verification_support_sha256"] == {
                "lean_source.py": hashlib.sha256(regular_bytes(root, "tools/lean_source.py")).hexdigest()},
            "Canonical engine/parser bytes differ")
    require(report["allowed_axioms"] == sorted(AXIOMS), "Canonical axiom allowance changed")
    source_hashes = report["source_modules_sha256"]
    for module in [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES]:
        source = regular_bytes(root, source_path(module))
        require(source_hashes[module] == hashlib.sha256(source).hexdigest(),
                "Canonical report source binding differs: " + module)
    expected_tree = hashlib.sha256(json.dumps({
        "modules": source_hashes, "registry": report["registry_sha256"], "toolchain": report["toolchain"]
    }, sort_keys=True).encode()).hexdigest()
    require(report["source_tree_sha256"] == expected_tree, "Canonical source-tree record is inconsistent")
    keys = {m: module_key(root, m) for m in APPLICATION_MODULES}
    require({m: keys[m] for m in APPLICATION_COMPILE_CACHE_MODULES} == parent["cache_keys"],
            "The21 compiled-only objects differ from their eventual FIRST objects")
    replay = report["phases"]["kernel_replay"]
    require(replay["status"] == "passed" and replay["errors"] == []
            and replay["module_count"] == replay["requested_replay_count"] == 22
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == keys,
            "Exact22 FIRST SAME-object replay keys were not accepted")
    require(set(report["endpoint_audits"]) == {APPLICATION_PROJECT},
            "An extra project audit is being claimed")
    audit = report["endpoint_audits"][APPLICATION_PROJECT]
    require(audit["requested"] == APPLICATION_AUDITS
            and set(audit["observed_axioms"]) == set(APPLICATION_AUDITS)
            and all(isinstance(value, list) and set(value) <= AXIOMS
                    for value in audit["observed_axioms"].values()),
            "The complete24 source endpoints or their axioms differ")
    ledger_raw = regular_bytes(root, LEDGER)
    ledger = parse_json(ledger_raw, "Genuine parent ledger plus current FIRST keys")
    require(not set(parent["ledger"]) & set(APPLICATION_MODULES)
            and ledger == {**parent["ledger"], **keys},
            "Current ledger is not exactly current279 plus22 actual FIRST keys")
    require(FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger,
            "The absent accepted Foundation key was synthesized")
    require(all(ledger.get(module) == key for module, key in APPLICATION_ACCEPTED_KEYS.items()
                if module != FOUNDATION) and ledger.get(FIVE_TWO) == FIVE_TWO_KEY,
            "A genuine current279 accepted key or preexisting FiveTwoG key was lost")
    text = log_raw.decode("utf-8", errors="strict")
    compiled_lines = [line for line in text.splitlines() if "Built " in line or "Building " in line]
    def mentions(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line) is not None
    unexpected = [line for line in compiled_lines
                  if any(mentions(line, m) for m in APPLICATION_ACCEPTED_MODULES)]
    require(unexpected == [], "An accepted old source was compiled")
    require("ALL CHECKS PASSED" in text
            and "[kernel replay] 22 module(s); 0 unchanged since lean4checker last accepted them; 22 to re-check" in text,
            "Current canonical completion/FIRST log is missing")
    final = fingerprint_modules(root, [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES])
    require(len(final) == 259, "The canonical final259 product inventory is incomplete")
    return {
        "report_raw": report_raw, "report": report, "log_raw": log_raw, "audit": audit,
        "keys": keys, "ledger_raw": ledger_raw, "ledger": ledger, "final_fingerprints": final,
        "unexpected_original_compilations": unexpected,
        "observed_new_compilation_modules": [
            m for m in APPLICATION_MODULES if any(mentions(line, m) for line in compiled_lines)],
        "build_authority": "ONLY7_REPAIRED_PRODUCTS_ABSENT_BEFORE_BUILD;252_ACCEPTED_AND_CACHE_PRODUCTS_PRESERVED",
        "displayed_build_log_may_be_truncated": True,
    }


def validate_full_imported(root, tmp, canonical):
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-full-imported-audits.json")
    receipt = parse_json(raw, "All24 full imported statements")
    require(receipt["schema"] == "p196-source35-corridor22-full-imported-audits-v1"
            and receipt["status"] == "ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED"
            and receipt["source_commit"] == os.environ["GITHUB_SHA"]
            and receipt["inputs"] == APPLICATION_IMPORTED_AUDIT_INPUTS
            and receipt["full_example_count"] == 24
            and receipt["accepted_input_compilations"] == receipt["kernel_replay_invocations"] == 0,
            "Full imported statement receipt scope/status differs")
    before, after = (receipt["all259_product_fingerprints_before"],
                     receipt["all259_product_fingerprints_after"])
    require(before == after == canonical["final_fingerprints"] and len(after) == 259,
            "A current259 product byte/stat fingerprint changed across full imported examples")
    require(receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"]),
            "Full imported examples changed the genuine canonical ledger")
    rows = receipt["results"]
    require(len(rows) == 22, "Twenty-two complete imported files required")
    work = tmp / (APPLICATION_RUNTIME + "-full-imported-audits")
    wanted = {name for i in range(22) for name in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")}
    require(work.is_dir() and not work.is_symlink()
            and {path.name for path in work.iterdir()} == wanted,
            "Imported work directory has missing or extra output files")
    for ordinal, (row, expected) in enumerate(zip(rows, APPLICATION_IMPORTED_AUDIT_INPUTS, strict=True)):
        source = regular_bytes(root, expected["path"])
        log = regular_bytes(work, "Audit" + str(ordinal) + ".log")
        require(regular_bytes(work, "Audit" + str(ordinal) + ".lean") == source
                and row["module"] == expected["module"] and row["source"] == record(source)
                and row["source_git_blob"] == expected["git_blob"]
                and row["endpoints"] == expected["endpoints"]
                and row["explicit_arguments"] == expected["explicit_arguments"]
                and row["command"] == ["lake", "env", "lean", str(work / ("Audit" + str(ordinal) + ".lean"))]
                and row["returncode"] == 0 and row["timeout"] is False
                and 0 <= row["elapsed_seconds"] <= 900 and row["log"] == record(log),
                "Full imported command/source/result differs: " + expected["module"])
        cleanup = row["cleanup"]
        require(cleanup["parent_reaped"] is True and cleanup["group_absent"] is True
                and cleanup["output_pipe_complete"] is True
                and not cleanup.get("unexpected_residual_group", False),
                "An imported audit retained an owned child process")
        require(type(cleanup["pid"]) is int and cleanup["pid"] > 0
                and cleanup["pgid"] == cleanup["pid"], "Invalid imported process ownership record")
    return raw, receipt


def finish_after_and_check():
    root, tmp, archive, view = runtime_paths()
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Corridor22 final-check300-second limit exceeded")
    manifest_raw, manifest = current_manifest(root)
    after_path = tmp / (APPLICATION_RUNTIME + "-after.json")
    acceptance_path = tmp / (APPLICATION_RUNTIME + "-acceptance.json")
    failure_path = tmp / (APPLICATION_RUNTIME + "-check-failure.json")
    require(not after_path.exists() and not after_path.is_symlink()
            and not acceptance_path.exists() and not acceptance_path.is_symlink(),
            "Current final receipts already exist")
    try:
        # Reauthenticate whole285 and its complete accepted279 view; no receipt grants authority.
        authority = a.authenticate_inputs(root, remaining)
        measured_compiler(root, "after-native")
        compiler_captures = {phase: compiler_observation_record(root, tmp, phase)
                             for phase in ("before-acquisition", "before-installation", "after-native")}
        intake_raw, intake = validate_intake(root, tmp, manifest_raw, manifest, authority)
        canonical = validate_current_canonical(root, tmp, manifest, authority)
        full_raw, full = validate_full_imported(root, tmp, canonical)
        compare_protected(root, intake["protected_sources"])
        remaining()
        old_after = {name: canonical["final_fingerprints"][name]
                     for name in intake["installed_dependency_fingerprints"]}
        require(old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 252,
                "Final252 protected products differ from their genuine current before epoch")
        after = {
            "schema": AFTER_SCHEMA, "status": "ALL252_PROTECTED_PRODUCTS_PRESERVED_FINAL259_VERIFIED",
            "compiler_observations": compiler_captures,
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "intake": record(intake_raw),
            "original_authority": authority["summary"], "archive": intake["acquisition"]["archive"],
            "complete_parent_archive_present_and_authenticated": True,
            "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
            "original279_acquisitions": 0, "original285_acquisitions": 1,
            "historical_semantic_controller_calls": 0,
            "separate_capsule_acquisitions": 0,
            "genuine_original279_ledger": record(authority["ledger_raw"]),
            "current_ledger": record(canonical["ledger_raw"]),
            "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
            "foundation_key_present_in_current_ledger": False,
            "new_module_keys": canonical["keys"],
            "prior_compiled_only_module_keys": authority["cache_keys"],
            "prior_compiled_only_trace_records": authority["cache_trace_records"],
            "all252_product_fingerprints_before": intake["installed_dependency_fingerprints"],
            "all252_product_fingerprints_after": old_after,
            "all259_product_fingerprints_after": canonical["final_fingerprints"],
            "protected_sources": intake["protected_sources"],
            "canonical_report": record(canonical["report_raw"]),
            "canonical_log": record(canonical["log_raw"]),
            "full_imported_audits": record(full_raw),
            "unexpected_original_compilations": canonical["unexpected_original_compilations"],
            "observed_new_compilation_modules": canonical["observed_new_compilation_modules"],
            "build_authority": canonical["build_authority"],
            "displayed_build_log_may_be_truncated": True,
            "retained_modules": 15, "retained_products": 105,
            "compiled_only_inputs": 21, "compiled_only_products": 147,
            "protected_products": 252, "final_products": 259,
            "new_builds": 1, "new_first_replays": 22, "full_source_endpoints": 24,
            "full_imported_examples": 24, "explicit_arguments": 382,
            "accepted_input_compilations": 0, "accepted_input_replays": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
        }
        after_pin = write_receipt(after_path, after)
        result = {
            "schema": ACCEPTANCE_SCHEMA, "status": "TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED",
            "compiler_observations": compiler_captures,
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "intake": record(intake_raw), "after": after_pin,
            "canonical_report": record(canonical["report_raw"]), "canonical_log": record(canonical["log_raw"]),
            "full_imported_audits": record(full_raw),
            "target_modules": list(APPLICATION_MODULES), "target_source_blobs": copy.deepcopy(APPLICATION_BLOBS),
            "accepted_module_keys": canonical["keys"], "full_source_endpoints": canonical["audit"],
            "explicit_endpoint_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
            "complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
            "public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
            "original_authority": authority["summary"],
            "retained_accepted_keys": authority["keys"],
            "prior_compiled_only_module_keys": authority["cache_keys"],
            "prior_compiled_only_trace_records": authority["cache_trace_records"],
            "prior_compile_cache_scope": "21_UNACCEPTED_MODULES_BEFORE_CURRENT22_FIRSTS",
            "genuine_original279_ledger": record(authority["ledger_raw"]),
            "current_ledger": record(canonical["ledger_raw"]),
            "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
            "foundation_key_present_in_current_ledger": False,
            "fresh_product_records": {name: record(regular_bytes(root, name))
                                      for name in APPLICATION_FRESH_PRODUCT_PATHS},
            "all259_product_fingerprints": canonical["final_fingerprints"],
            "all252_preinstalled_bytes_and_stat_fingerprints_unchanged": True,
            "all259_unchanged_across_full_imported_examples": True,
            "new_builds": 1, "first_same_object_replays": 22,
            "full_source_audits": 24, "full_imported_examples": 24, "explicit_arguments": 382,
            "old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0,
            "archive": intake["acquisition"]["archive"],
            "complete_parent_archive_present_and_authenticated": True,
            "complete_parent_archive_retention_required_in_artifact": True,
            "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
            "original279_acquisitions": 0, "original285_acquisitions": 1,
            "historical_semantic_controller_calls": 0,
            "separate_capsule_acquisitions": 0,
            "evidence_scope": (
                "One complete original285 carrier retains every original member and its unchanged inner279 "
                "archive. The accepted279 raw source/compiler/FIRST/audit/ledger/product evidence remains "
                "authenticated directly, with no historical semantic-controller execution. All105 accepted "
                "products, including the two unrelated native2 modules, and147 authenticated compiled-only "
                "products from21 unchanged285 sources are installed once with the genuine11937-byte "
                "current279 ledger. No failed285 product is admitted. The21 caches have no prior FIRST "
                "or full-audit acceptance. Their exact objects undergo the current22 FIRST replays. "
                "Only the repaired leaf's seven products are absent after restoration and built now; "
                "all252 preinstalled byte/stat fingerprints remain unchanged through canonical work "
                "and24 full imported statements, with259 final products. The ledger retains every old "
                "entry and adds only22 measured current FIRST keys; Foundation stays absent. Historical "
                "70/105 and285 restoration stat epochs remain original evidence and never replace "
                "current252 measurements. No old provider intake, accepted source compilation, accepted "
                "kernel replay, failed cache admission or synthetic key is permitted."),
            "mathematical_scope": (
                "The frozen22-module Source35 corridor cohort has24 complete public endpoints and382 "
                "explicit arguments. Its35-node mathematical dependency graph imports13 accepted modules; "
                "the two unrelated accepted native2 modules remain custody inputs. Full SAME-row returns, "
                "finite departures, corrected Std proof openings and exact audit headers are unchanged. "
                "No general P196 resolution or occurrence assertion is claimed."),
        }
        acceptance_pin = write_receipt(acceptance_path, result)
        compact = {
            "schema": "COMPACT_CORRIDOR22_ACCEPTANCE_V1", "status": result["status"],
            "source_commit": result["source_commit"], "base_commit": result["base_commit"],
            "target_modules": result["target_modules"], "accepted_module_keys": result["accepted_module_keys"],
            "endpoints": list(APPLICATION_AUDITS), "full_arguments": APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
            "observed_axioms": canonical["audit"]["observed_axioms"],
            "acceptance": acceptance_pin, "intake": result["intake"], "after": after_pin,
            "canonical_report": result["canonical_report"], "full_imported_audits": result["full_imported_audits"],
            "current_ledger": result["current_ledger"], "genuine_original279_ledger": result["genuine_original279_ledger"],
            "retained105_unchanged": True, "compiled_only147_unchanged": True,
            "protected252_unchanged": True, "final259_unchanged": True,
            "retained_native2_keys": NATIVE2_RETAINED_KEYS,
            "genuine_current279_ledger_plus_22_actual_first_keys": True,
            "foundation_key_present": False, "old_compilations": 0, "old_replays": 0, "synthetic_keys": 0,
            "archive": result["archive"], "old_original_provider_acquisitions": 0,
            "current_parent_acquisitions": 1,
            "original279_acquisitions": 0, "original285_acquisitions": 1,
            "historical_semantic_controller_calls": 0,
        }
        text = json.dumps(compact, sort_keys=True)
        require(len(text.encode("utf-8")) < 200000, "Compact acceptance exceeds stdout bound")
        print(text)
        return result
    except BaseException as error:
        failure = {"schema": "p196-corridor22-final-check-failure-v1", "status": "FAILED_CLOSED",
                   "source_commit": os.environ.get("GITHUB_SHA"),
                   "error": {"type": type(error).__name__, "message": str(error)},
                   "acceptance_claimed": False}
        write_receipt(failure_path, failure)
        raise


if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("check_compiler", "prepare_restore_admit", "after"),
            "Usage: restore_inputs.py check_compiler|prepare_restore_admit|after")
    if sys.argv[1] == "check_compiler":
        check_compiler_before_acquisition()
    elif sys.argv[1] == "prepare_restore_admit":
        prepare_restore_admit()
    else:
        finish_after_and_check()
