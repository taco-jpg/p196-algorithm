#!/usr/bin/env python3
"""Exact native2 restoration and final verification for one accepted Foundation.

Only seven original239 products and its unchanged ledger are installed.
No Foundation proof is rebuilt/replayed and no old ledger key is fabricated.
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
    "native2_inputs.py": "c0f5a9d2da44edd9870ff7ff6f27856c2d38fc46",
    "target_constants.py": "90fd0f14d9ba3c33e09a72c09bbee967da7e2620",
    "foundation-parent-spec.json": "ea398f4d04597ef5f7d9abfe214d4170cb9e4bfb",
    "original251-provider.json": "0e4b02b83c47f7a3149b4d3634b195345bfcf21b",
    "original251-collector-summary.json": "dc7dba80ff745d5ea710f0aa0dd678c0dc1c67ea",
    "foundation_authority.py": "488fbe8c5ed4a1831020ec8e09a28f41da65ce63",
    "fetch_foundation_parent.py": "a8cf1efee2fabad79dce4d0be3c103df2d1b275d",
    "preflight.py": "e27171beb608971276347a723ed286db07f8e8a3",
    "run_imported_audits.py": "07d3d4f7eaa06026b6b45c9a4aae1b3b0e92a465",
    "check.py": "868561ac808d6864d63e14953b48f0942bbeb21b",
    "collect_evidence.py": "bfbe5629d762706a0ac0ca318398bd6de0a22d46",
    "original255-carrier-spec.json": "b1f1263e587dc68597ef49c48da174d1b42deed4",
    "original255-provider.json": "b7ca59334081aeaf8755d366d08cf0d2c826c971",
    "original255-collector-summary.json": "9d4d782afbea8c7c150a6bce153e4d6cee877135",
    "fetch_original255.py": "a06a853c0efc08b9a97f3786cac9adcb4314afe6"
}
INPUTS_BLOB = "c0f5a9d2da44edd9870ff7ff6f27856c2d38fc46"
_bootstrap = _PACKET / "native2_inputs.py"
assert _bootstrap.is_file() and not _bootstrap.is_symlink()
_bootstrap_raw = _bootstrap.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_bootstrap_raw)).encode() + b"\0" + _bootstrap_raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("native2_core_primitives", _bootstrap)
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
CURRENT_OWNER = {"path": "lean/registry.json",
                 "git_blob": "47438c0ba613448b9180b9e8dd20017d7324a369"}
INTAKE_SCHEMA = "p196-native2-seven-original-products-intake-v1"
AFTER_SCHEMA = "p196-native2-final21-preservation-v1"
ACCEPTANCE_SCHEMA = "p196-native2-two-first-six-full-acceptance-v1"
APPLICATION_SUCCESS = "EXACT_ACCEPTED_FOUNDATION_SEVEN_PRODUCTS_READY"


def _load_local(filename, module_name):
    raw = c.regular_bytes(_PACKET, filename)
    require(c.git_blob(raw) == HELPER_BLOBS[filename], "Exact current helper changed: " + filename)
    loader = importlib.util.spec_from_file_location(module_name, _PACKET / filename)
    require(loader is not None and loader.loader is not None, "Cannot load pinned helper")
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    return module


a = _load_local("foundation_authority.py", "native2_current_foundation_authority")
f = _load_local("fetch_foundation_parent.py", "native2_current_parent_reader")
g = _load_local("fetch_original255.py", "native2_current_outer255_reader")
require(a.SPEC_RAW == f.a.SPEC_RAW == g.a.SPEC_RAW, "Current helpers disagree on the original parent")
SPEC = a.SPEC
CARRIER = g.CARRIER
AXIOMS = set(t.AXIOMS)
FOUNDATION = t.FOUNDATION


def regular_bytes(root, name, max_bytes=32 * 1024 * 1024):
    return c.regular_bytes(root, name, max_bytes)


def require_bound_parent_spec():
    original = a.require_bound_parent_spec()
    g.require_carrier_spec()
    return original


def require_application_target_pins():
    c.require_target_contract()
    for name, pin in HELPER_BLOBS.items():
        require(isinstance(pin, str) and re.fullmatch(r"[0-9a-f]{40}", pin)
                and git_blob(regular_bytes(_PACKET, name)) == pin,
                "A current source/helper pin differs: " + name)
    require(HELPER_BLOBS["native2_inputs.py"] == INPUTS_BLOB, "Current primitive pin differs")
    return True


def expected_manifest(restorer_blob, base_commit):
    require(isinstance(restorer_blob, str) and re.fullmatch(r"[0-9a-f]{40}", restorer_blob)
            and (base_commit is None or isinstance(base_commit, str)
                 and re.fullmatch(r"[0-9a-f]{40}", base_commit)), "Invalid current CORE/base pin")
    require_application_target_pins()
    return {
        "schema": "p196-ten-thirteen-fourteen-eighteen-native2-application-v1",
        "base_commit": base_commit, "restorer_source_git_blob": restorer_blob,
        "packet": APPLICATION_PACKET, "runtime": APPLICATION_RUNTIME,
        "registry_key": APPLICATION_PROJECT,
        "registry_path": "lean/registry.d/" + APPLICATION_PROJECT + ".json",
        "workflow_path": APPLICATION_WORKFLOW,
        "targets": copy.deepcopy(APPLICATION_SOURCE_INPUTS),
        "endpoints": list(APPLICATION_AUDITS),
        "imported_audit_inputs": copy.deepcopy(APPLICATION_IMPORTED_AUDIT_INPUTS),
        "audit_explicit_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "audit_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
        "audit_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
        "source_audit_declarations": copy.deepcopy(APPLICATION_SOURCE_AUDITS),
        "allowed_standard_imports": list(APPLICATION_STANDARD_IMPORTS),
        "fresh_module_dependencies": copy.deepcopy(APPLICATION_FRESH_DEPENDENCIES),
        "source_graph": copy.deepcopy(APPLICATION_SOURCE_GRAPH),
        "full_support_literals": copy.deepcopy(APPLICATION_SUPPORT_LITERALS),
        "expected_new_modules": 2, "expected_new_builds": 2, "expected_first_replays": 2,
        "expected_full_endpoints": 6, "expected_explicit_arguments": 51,
        "expected_retained_modules": 1, "expected_retained_products": 7,
        "expected_installed_files_including_genuine_ledger": 8,
        "expected_fresh_products": 14, "expected_final_products": 21,
        "expected_imported_modules": 1, "retained_modules": list(APPLICATION_ACCEPTED_MODULES),
        "retained_accepted_keys": copy.deepcopy(APPLICATION_ACCEPTED_KEYS),
        "required_foundation_source": copy.deepcopy(FOUNDATION_SOURCE),
        "required_foundation_products": copy.deepcopy(FOUNDATION_PRODUCTS),
        "current_foundation_owner": copy.deepcopy(CURRENT_OWNER),
        "original239_genuine_ledger": copy.deepcopy(ORIGINAL239_LEDGER),
        "original_parent_selection": copy.deepcopy(SPEC),
        "current_acquisition_carrier": copy.deepcopy(CARRIER),
        "compiler_observation_contract": copy.deepcopy(CARRIER["compiler_observation"]),
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "separate_capsule_acquisitions": 0,
        "complete_parent_archive_retention_required": True,
        "helper_blobs": copy.deepcopy(HELPER_BLOBS),
        "protected_control_sha256": copy.deepcopy(CONTROL_PINS),
        "protected_control_paths": list(CONTROLS),
        "source_assembly_index": SOURCE_ASSEMBLY_INDEX, "source_peer_index": SOURCE_PEER_INDEX,
        "canonical_verifier": copy.deepcopy(CANONICAL_VERIFIER),
        "source_validator": copy.deepcopy(SOURCE_VALIDATOR),
        "resource_limits": copy.deepcopy(RESOURCE_LIMITS),
        "ledger_policy": "COPY_ORIGINAL239_RAW_BYTES;ADD_ONLY_TWO_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT",
        "original_proof_reexecution_allowed": False,
        "current_runtime_authority": {"source_commit": None, "run_id": None, "job_id": None,
                                      "receipt": None, "keys": None, "ready": False},
    }


def current_manifest(root):
    require(_PACKET == Path(root).resolve(strict=True) / APPLICATION_PACKET,
            "Current packet is not the canonical checkout packet")
    raw = regular_bytes(_PACKET, "candidate-inputs.json")
    manifest = parse_json(raw, "Current native2 exact manifest")
    base = manifest["base_commit"]
    require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
            "Current activation base is still NULL")
    blob = git_blob(regular_bytes(_PACKET, "restore_inputs.py"))
    require(manifest == expected_manifest(blob, base), "Current complete native2 manifest differs")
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
    owner_raw = regular_bytes(root, CURRENT_OWNER["path"])
    require(git_blob(owner_raw) == CURRENT_OWNER["git_blob"], "Frozen current Foundation owner changed")
    owner = parse_json(owner_raw, "Current immutable central registry")
    require(FOUNDATION in {m for project in owner["projects"].values() for m in project["modules"]},
            "Current registry no longer owns Foundation")
    pins[CURRENT_OWNER["path"]] = record(owner_raw)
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
    return root, tmp, tmp / CARRIER["runtime"]["zip_name"], tmp / SPEC["runtime"]["view_name"]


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
        "schema": "p196-native2-compiler-observation-v1", "status": "STARTED",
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
    require(observation["schema"] == "p196-native2-compiler-observation-v1"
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
    retained = tmp / SPEC["runtime"]["zip_name"]
    require(not archive.exists() and not archive.is_symlink()
            and not retained.exists() and not retained.is_symlink()
            and not view.exists() and not view.is_symlink(),
            "Compiler pre-intake observation must precede original selection")
    text = measured_compiler(root, "before-acquisition")
    compare_protected(root, protected)
    receipt = regular_bytes(tmp, APPLICATION_RUNTIME + "-compiler-before-acquisition.json")
    print(json.dumps({"schema": "COMPACT_NATIVE2_COMPILER_OBSERVATION_V1",
                      "status": "EXACT_COMPILER_VERSION_PASSED",
                      "source_commit": os.environ["GITHUB_SHA"], "compiler_version": text,
                      "observation": record(receipt), "acceptance_claimed": False},
                     sort_keys=True))


def install_exact(root, name, raw):
    require(name in set(APPLICATION_RETAINED_PRODUCT_PATHS) | {LEDGER},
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


def validate_acquisition(tmp, archive, authority):
    """Freshly authenticate255 and retained251; receipt fields never install a product."""
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Carrier revalidation300-second limit exceeded")
    retained = tmp / SPEC["runtime"]["zip_name"]
    transport = g.retained_transport(archive, retained, remaining, materialize=False)
    compiler = g.require_preacquisition_compiler(Path.cwd().resolve(strict=True), tmp)
    download_raw = regular_bytes(tmp, CARRIER["runtime"]["download_receipt"])
    selection_raw = regular_bytes(tmp, CARRIER["runtime"]["selection_receipt"])
    download = parse_json(download_raw, "Actual single original255 download")
    selection = parse_json(selection_raw, "Actual retained251 fifteen-member selection")
    require(download["schema"] == "p196-native2-original255-download-v1"
            and download["status"] == "COMPLETE255_RETAINED251_AND_FIFTEEN_RAW_MEMBERS_AUTHENTICATED"
            and download["source_commit"] == os.environ["GITHUB_SHA"]
            and download["parent"] == CARRIER["parent"]
            and download["archive"] == transport["archive"] and download["transport"] == transport
            and download["compiler_before_acquisition"] == compiler
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == 1
            and download["original251_provider_acquisitions"] == download["old_provider_acquisitions"]
                == download["fresh_provider_metadata_request_count"] == 0
            and download["selection"] == record(selection_raw)
            and download["acceptance_claimed"] is False and 0 <= download["elapsed_seconds"] <= 300,
            "Actual single255 intake accounting differs")
    raw251binding = authority["selected_data"]["authority/carrier-binding.json"]
    binding251 = parse_json(raw251binding, "Freshly authenticated original251 binding")
    prior = {
        "archive": transport["retained_original251_archive"], "archive_total_files": 22994,
        "archive_declared_uncompressed_bytes": len(raw251binding) + sum(
            pin["bytes"] for pin in binding251["files"].values()),
        "all_unselected_payloads_inflated_or_rehashed": False,
        "complete_archive_retained": True,
        "original239_binding": authority["records"]["authority/original239-binding.json"],
        "carrier_binding": authority["records"]["authority/carrier-binding.json"],
        "exact_original239_prefix": SPEC["original239_prefix"],
        "files": authority["records"],
        "source_member_map": authority["compact_authority"]["source_member_map"],
    }
    require(selection["schema"] == "p196-native2-original255-retained251-selected-view-v1"
            and selection["status"] == "COMPLETE255_AND_RETAINED251_AUTHENTICATED_FIFTEEN_RAW_MEMBERS_SELECTED"
            and selection["source_commit"] == os.environ["GITHUB_SHA"]
            and selection["actual_carrier"] == CARRIER["parent"]
            and selection["transport"] == transport and selection["original251_selection"] == prior
            and selection["files"] == authority["records"]
            and selection["source_member_map"] == authority["compact_authority"]["source_member_map"]
            and selection["original251_provider_acquisitions"] == selection["old_original_provider_acquisitions"]
                == selection["separate_capsule_acquisitions"] == 0
            and selection["current_parent_acquisitions"] == 1
            and selection["accepted_input_compilations"] == selection["accepted_input_replays"]
                == selection["ledger_entries_synthesized"] == selection["source_overwrites"] == 0
            and selection["acceptance_claimed"] is False,
            "Measured retained251 member identities or provider scope differ")
    return {"archive": transport["archive"],
            "retained_original251_archive": transport["retained_original251_archive"],
            "outer255_binding": transport["binding"],
            "download_receipt": record(download_raw), "selection_receipt": record(selection_raw),
            "compiler_before_acquisition": compiler,
            "current_parent_acquisitions": 1, "original251_provider_acquisitions": 0,
            "old_original_provider_acquisitions": 0, "separate_capsule_acquisitions": 0}


def prepare_restore_admit():
    root, tmp, archive, view = runtime_paths()
    started = time.monotonic()
    manifest_raw, manifest = current_manifest(root)
    preparation = tmp / (APPLICATION_RUNTIME + "-preparation.json")
    intake_path = tmp / (APPLICATION_RUNTIME + "-intake.json")
    for path in (preparation, intake_path):
        require(not path.exists() and not path.is_symlink(), "Current restoration receipt already exists")
    state = {"schema": "p196-native2-preparation-v1", "status": "STARTED",
             "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
             "manifest": record(manifest_raw), "accepted_input_compilations": 0,
             "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
             "source_overwrites": 0, "acceptance_claimed": False}
    write_receipt(preparation, state)
    try:
        protected = protect_sources(root)
        c.require_fresh_products_absent(root)
        # This call establishes live authority immediately before installation.
        authority = a.authenticate_foundation(root, view)
        acquisition = validate_acquisition(tmp, archive, authority)
        compiler = measured_compiler(root, "before-installation")
        compiler_capture = compiler_observation_record(root, tmp, "before-installation")
        install = {**authority["products"], LEDGER: authority["ledger_raw"]}
        require(len(install) == 8 and len(authority["products"]) == 7,
                "Only seven products plus the untouched genuine ledger may be installed")
        state.update({"status": "COMPLETE_SELECTED_AUTHORITY_VALIDATED_BEFORE_INSTALLATION",
                      "original_foundation_authority": authority["compact_authority"],
                      "acquisition": acquisition, "protected_sources": protected,
                      "install_records": {name: record(raw) for name, raw in install.items()},
                      "fresh_products_absent": list(APPLICATION_FRESH_PRODUCT_PATHS)})
        write_receipt(preparation, state)
        destinations = {name: {"record": record(raw), "newly_installed": install_exact(root, name, raw)}
                        for name, raw in install.items()}
        for name, raw in install.items():
            require(regular_bytes(root, name) == raw, "Current selected original input differs")
        require(module_key(root, FOUNDATION) == FOUNDATION_KEY
                and regular_bytes(root, LEDGER) == authority["ledger_raw"],
                "Installed Foundation key or untouched old ledger differs")
        c.require_fresh_products_absent(root)
        compare_protected(root, protected)
        before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)
        require(len(before) == 7, "Wrong current seven-product before epoch")
        elapsed = time.monotonic() - started
        require(elapsed <= 300, "Native2 restoration300-second limit exceeded")
        intake = {
            "schema": INTAKE_SCHEMA, "status": APPLICATION_SUCCESS,
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "acquisition": acquisition,
            "target_modules": list(APPLICATION_MODULES), "requested_full_audits": list(APPLICATION_AUDITS),
            "explicit_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
            "full_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
            "full_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
            "original_foundation_authority": authority["compact_authority"],
            "accepted_module_keys": {FOUNDATION: authority["key"]},
            "installed_original_product_records": {name: record(raw) for name, raw in authority["products"].items()},
            "installed_dependency_fingerprints": before, "destinations": destinations,
            "genuine_original239_ledger": record(authority["ledger_raw"]),
            "foundation_key_present_in_genuine_ledger": False,
            "fresh_products_absent": list(APPLICATION_FRESH_PRODUCT_PATHS),
            "protected_sources": protected, "compiler_version_observation": compiler,
            "compiler_observation_record": compiler_capture,
            "retained_modules": 1, "retained_products": 7, "installed_files_including_ledger": 8,
            "accepted_input_compilations": 0, "accepted_input_replays": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
            "historical_controller_calls": 0, "elapsed_seconds": elapsed,
        }
        write_receipt(intake_path, intake)
        state["status"] = "COMPLETE_SEVEN_PRODUCT_RESTORATION_WITH_GENUINE_LEDGER"
        state["intake"] = record(regular_bytes(tmp, intake_path.name))
        state["elapsed_seconds"] = elapsed
        write_receipt(preparation, state)
        print(json.dumps({"status": APPLICATION_SUCCESS, "retained_products": 7,
                          "genuine_ledger_bytes": 10148, "foundation_ledger_key_present": False,
                          "fresh_builds_pending": 2, "first_replays_pending": 2,
                          "full_endpoints_pending": 6, "explicit_arguments": 51}, sort_keys=True))
        return intake
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED_NO_NATIVE_ACCEPTANCE"
        state["error"] = {"type": type(error).__name__, "message": str(error)}
        write_receipt(preparation, state)
        raise


def validate_intake(root, tmp, manifest_raw, manifest, authority):
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-intake.json")
    intake = parse_json(raw, "Current native2 exact seven-product intake")
    _, _, archive, _ = runtime_paths()
    require(intake["schema"] == INTAKE_SCHEMA and intake["status"] == APPLICATION_SUCCESS
            and intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["base_commit"] == manifest["base_commit"]
            and intake["manifest"] == record(manifest_raw)
            and intake["acquisition"] == validate_acquisition(tmp, archive, authority),
            "Current source/base/manifest/acquisition differs")
    require(intake["target_modules"] == APPLICATION_MODULES
            and intake["requested_full_audits"] == APPLICATION_AUDITS
            and intake["explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and intake["full_public_types"] == APPLICATION_PUBLIC_TYPES
            and intake["full_result_types"] == APPLICATION_RESULT_TYPES,
            "Current complete native2 type/audit scope differs")
    require(intake["original_foundation_authority"] == authority["compact_authority"]
            and intake["accepted_module_keys"] == {FOUNDATION: authority["key"]}
            and intake["installed_original_product_records"] == {
                name: record(data) for name, data in authority["products"].items()}
            and intake["genuine_original239_ledger"] == record(authority["ledger_raw"])
            and intake["foundation_key_present_in_genuine_ledger"] is False,
            "Current intake differs from newly authenticated selected raw authority")
    install = {**authority["products"], LEDGER: authority["ledger_raw"]}
    require(set(intake["destinations"]) == set(install), "Old installation scope differs")
    for name, data in install.items():
        row = intake["destinations"][name]
        require(row["record"] == record(data) and type(row["newly_installed"]) is bool,
                "An old destination record differs")
    require(intake["fresh_products_absent"] == APPLICATION_FRESH_PRODUCT_PATHS
            and intake["retained_modules"] == 1 and intake["retained_products"] == 7
            and intake["installed_files_including_ledger"] == 8
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and intake["compiler_version_observation"] == COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler_observation_record(root, tmp, "before-installation")
            and 0 <= intake["elapsed_seconds"] <= 300, "Old intake scope/limits differ")
    require(intake["installed_dependency_fingerprints"] ==
                fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES),
            "One of seven original current byte/stat fingerprints changed")
    require(module_key(root, FOUNDATION) == FOUNDATION_KEY, "Old SAME-object key changed")
    for name, data in authority["products"].items():
        require(regular_bytes(root, name) == data, "An original product changed: " + name)
    compare_protected(root, intake["protected_sources"])
    return raw, intake


def validate_current_canonical(root, tmp, manifest, parent):
    report_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.json")
    log_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.log")
    report = parse_json(report_raw, "Current native2 canonical report")
    a._complete_report(report, "Current native2")
    require(report["schema"] == 1 and report["status"] == "passed" and report["errors"] == []
            and report["source_commit"] == os.environ["GITHUB_SHA"]
            and report["base"] == manifest["base_commit"] and report["mode"] == "changed"
            and report["toolchain"] == TOOLCHAIN
            and report["compiler_version"] == COMPILER_VERSION,
            "Current canonical source/base/compiler identity differs")
    require(report["requested_build_modules"] == sorted(APPLICATION_MODULES)
            and report["requested_audit_projects"] == [APPLICATION_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 6
            and report["kernel_replay_batch_size"] == 1,
            "Exact2-build/6-source-audit canonical scope differs")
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
    replay = report["phases"]["kernel_replay"]
    require(replay["status"] == "passed" and replay["errors"] == []
            and replay["module_count"] == replay["requested_replay_count"] == 2
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == keys,
            "Exact two FIRST SAME-object replay keys were not accepted")
    require(set(report["endpoint_audits"]) == {APPLICATION_PROJECT},
            "An extra project audit is being claimed")
    audit = report["endpoint_audits"][APPLICATION_PROJECT]
    require(audit["requested"] == APPLICATION_AUDITS
            and set(audit["observed_axioms"]) == set(APPLICATION_AUDITS)
            and all(isinstance(value, list) and set(value) <= AXIOMS
                    for value in audit["observed_axioms"].values()),
            "The complete six source endpoints or their axioms differ")
    ledger_raw = regular_bytes(root, LEDGER)
    ledger = parse_json(ledger_raw, "Genuine parent ledger plus current FIRST keys")
    require(not set(parent["ledger"]) & set(APPLICATION_MODULES)
            and ledger == {**parent["ledger"], **keys},
            "Current ledger is not exactly original239 plus two actual FIRST keys")
    require(FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger,
            "The absent accepted Foundation key was synthesized")
    text = log_raw.decode("utf-8", errors="strict")
    compiled_lines = [line for line in text.splitlines() if "Built " in line or "Building " in line]
    def mentions(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line) is not None
    unexpected = [line for line in compiled_lines
                  if any(mentions(line, m) for m in APPLICATION_ACCEPTED_MODULES)]
    require(unexpected == [], "An accepted old source was compiled")
    require("ALL CHECKS PASSED" in text
            and "[kernel replay] 2 module(s); 0 unchanged since lean4checker last accepted them; 2 to re-check" in text,
            "Current canonical completion/FIRST log is missing")
    final = fingerprint_modules(root, [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES])
    require(len(final) == 21, "The canonical final21 product inventory is incomplete")
    return {
        "report_raw": report_raw, "report": report, "log_raw": log_raw, "audit": audit,
        "keys": keys, "ledger_raw": ledger_raw, "ledger": ledger, "final_fingerprints": final,
        "unexpected_original_compilations": unexpected,
        "observed_new_compilation_modules": [
            m for m in APPLICATION_MODULES if any(mentions(line, m) for line in compiled_lines)],
        "build_authority": "ALL14_FRESH_PRODUCTS_ABSENT_BEFORE_AND_PRESENT_AFTER_SUCCESSFUL_CANONICAL_BUILD",
        "displayed_build_log_may_be_truncated": True,
    }

def validate_full_imported(root, tmp, canonical):
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-full-imported-audits.json")
    receipt = parse_json(raw, "All six full imported statements")
    require(receipt["schema"] == "p196-ten-thirteen-fourteen-eighteen-native2-full-imported-audits-v1"
            and receipt["status"] == "ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED"
            and receipt["source_commit"] == os.environ["GITHUB_SHA"]
            and receipt["inputs"] == APPLICATION_IMPORTED_AUDIT_INPUTS
            and receipt["full_example_count"] == 6
            and receipt["accepted_input_compilations"] == receipt["kernel_replay_invocations"] == 0,
            "Full imported statement receipt scope/status differs")
    before, after = (receipt["all21_product_fingerprints_before"],
                     receipt["all21_product_fingerprints_after"])
    require(before == after == canonical["final_fingerprints"] and len(after) == 21,
            "A current21 product byte/stat fingerprint changed across full imported examples")
    require(receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"]),
            "Full imported examples changed the genuine canonical ledger")
    rows = receipt["results"]
    require(len(rows) == 2, "Two complete imported files required")
    work = tmp / (APPLICATION_RUNTIME + "-full-imported-audits")
    wanted = {name for i in range(2) for name in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")}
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
    manifest_raw, manifest = current_manifest(root)
    after_path = tmp / (APPLICATION_RUNTIME + "-after.json")
    acceptance_path = tmp / (APPLICATION_RUNTIME + "-acceptance.json")
    failure_path = tmp / (APPLICATION_RUNTIME + "-check-failure.json")
    require(not after_path.exists() and not after_path.is_symlink()
            and not acceptance_path.exists() and not acceptance_path.is_symlink(),
            "Current final receipts already exist")
    try:
        # Read all selected raw authorities anew. An old intake flag is never an authority.
        authority = a.authenticate_foundation(root, view)
        measured_compiler(root, "after-native")
        compiler_captures = {phase: compiler_observation_record(root, tmp, phase)
                             for phase in ("before-acquisition", "before-installation", "after-native")}
        intake_raw, intake = validate_intake(root, tmp, manifest_raw, manifest, authority)
        canonical = validate_current_canonical(root, tmp, manifest, authority)
        full_raw, full = validate_full_imported(root, tmp, canonical)
        compare_protected(root, intake["protected_sources"])
        require(time.monotonic() - started <= 300, "Native2 final-check300-second limit exceeded")
        old_after = {name: canonical["final_fingerprints"][name]
                     for name in intake["installed_dependency_fingerprints"]}
        require(old_after == intake["installed_dependency_fingerprints"],
                "Final seven retained products differ from their genuine current before epoch")
        after = {
            "schema": AFTER_SCHEMA, "status": "ALL7_RETAINED_PRODUCTS_PRESERVED_FINAL21_VERIFIED",
            "compiler_observations": compiler_captures,
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "intake": record(intake_raw),
            "original_foundation_authority": authority["compact_authority"],
            "archive": intake["acquisition"]["archive"],
            "complete_parent_archive_present_and_authenticated": True,
            "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
            "separate_capsule_acquisitions": 0,
            "genuine_original239_ledger": record(authority["ledger_raw"]),
            "current_ledger": record(canonical["ledger_raw"]),
            "foundation_key_present_in_current_ledger": False,
            "new_module_keys": canonical["keys"],
            "all7_product_fingerprints_before": intake["installed_dependency_fingerprints"],
            "all7_product_fingerprints_after": old_after,
            "all21_product_fingerprints_after": canonical["final_fingerprints"],
            "protected_sources": intake["protected_sources"],
            "canonical_report": record(canonical["report_raw"]),
            "canonical_log": record(canonical["log_raw"]),
            "full_imported_audits": record(full_raw),
            "unexpected_original_compilations": canonical["unexpected_original_compilations"],
            "observed_new_compilation_modules": canonical["observed_new_compilation_modules"],
            "build_authority": canonical["build_authority"],
            "displayed_build_log_may_be_truncated": True,
            "retained_modules": 1, "retained_products": 7, "final_products": 21,
            "new_builds": 2, "new_first_replays": 2, "full_source_endpoints": 6,
            "full_imported_examples": 6, "explicit_arguments": 51,
            "accepted_input_compilations": 0, "accepted_input_replays": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
        }
        after_pin = write_receipt(after_path, after)
        result = {
            "schema": ACCEPTANCE_SCHEMA, "status": "TWO_FIRST_AND_SIX_FULL_STATEMENTS_ACCEPTED",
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
            "original_foundation_authority": authority["compact_authority"],
            "accepted_foundation_key": authority["key"],
            "genuine_original239_ledger": record(authority["ledger_raw"]),
            "current_ledger": record(canonical["ledger_raw"]),
            "foundation_key_present_in_current_ledger": False,
            "fresh_product_records": {name: record(regular_bytes(root, name))
                                      for name in APPLICATION_FRESH_PRODUCT_PATHS},
            "all21_product_fingerprints": canonical["final_fingerprints"],
            "all7_old_bytes_and_stat_fingerprints_unchanged": True,
            "all21_unchanged_across_full_imported_examples": True,
            "new_builds": 2, "first_same_object_replays": 2,
            "full_source_audits": 6, "full_imported_examples": 6, "explicit_arguments": 51,
            "old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0,
            "archive": intake["acquisition"]["archive"],
            "complete_parent_archive_present_and_authenticated": True,
            "complete_parent_archive_retention_required_in_artifact": True,
            "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
            "separate_capsule_acquisitions": 0,
            "evidence_scope": (
                "One previously accepted Foundation object is admitted through exact original239 "
                "member records in the complete original251 ZIP retained inside authenticated255. "
                "No251 provider request is repeated. Its seven products and source "
                "match the independently accepted92af replay key. The original239 raw ledger is "
                "preserved before native and gains exactly two actual current FIRST keys. Foundation's "
                "known absent ledger entry remains absent. This is not a new63-module historical "
                "acceptance audit and requires no successful251 or255 fresh-native result."),
            "mathematical_scope": (
                "The two unchanged sources prove their exact six supplied-row and actual-orbit "
                "incoming exclusions. Their complete premises are retained; no general P196 resolution "
                "or occurrence of a local control is asserted."),
        }
        acceptance_pin = write_receipt(acceptance_path, result)
        compact = {
            "schema": "COMPACT_NATIVE2_ACCEPTANCE_V1", "status": result["status"],
            "source_commit": result["source_commit"], "base_commit": result["base_commit"],
            "target_modules": result["target_modules"], "accepted_module_keys": result["accepted_module_keys"],
            "endpoints": list(APPLICATION_AUDITS), "full_arguments": APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
            "observed_axioms": canonical["audit"]["observed_axioms"],
            "acceptance": acceptance_pin, "intake": result["intake"], "after": after_pin,
            "canonical_report": result["canonical_report"], "full_imported_audits": result["full_imported_audits"],
            "current_ledger": result["current_ledger"], "retained7_unchanged": True,
            "final21_unchanged": True, "genuine_original239_ledger_plus_two_actual_first_keys": True,
            "foundation_key_present": False, "old_compilations": 0, "old_replays": 0, "synthetic_keys": 0,
            "archive": result["archive"], "old_original_provider_acquisitions": 0,
            "current_parent_acquisitions": 1,
        }
        text = json.dumps(compact, sort_keys=True)
        require(len(text.encode("utf-8")) < 200000, "Compact acceptance exceeds stdout bound")
        print(text)
        return result
    except BaseException as error:
        failure = {"schema": "p196-native2-final-check-failure-v1", "status": "FAILED_CLOSED",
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
