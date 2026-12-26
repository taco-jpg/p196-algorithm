#!/usr/bin/env python3
"""Authenticate original239 and original423, restore448 products, and verify native9.

The only restoration entry point consumes live authenticated original bytes.
Saved receipts never authorize restoration. Historical validators are imported
unchanged; their main functions, compilers and kernel replays are never called.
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
_CHECKOUT = Path.cwd().resolve(strict=True)
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
INPUTS_BLOB = "525a5f44808c7e7fdb58a0267a16ab416c1f2075"
PARENT_BLOB = "debebadafdd2e4481696e594bab586d2f2692d9a"
SUPPLIER_BLOB = "e38e1bf330db30f47b46a6f6842317c14c683bc6"
CARRIER_READER_BLOB = "4fa10ca5b2d2622cba763e3a8fcb292319faccf5"

def _load_local(name, expected, label):
    path = _PACKET / name
    if path.is_symlink() or not path.is_file():
        raise RuntimeError("Missing immutable current helper: " + label)
    raw = path.read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if actual != expected:
        raise RuntimeError("Current helper differs: " + label)
    spec = importlib.util.spec_from_file_location("native9_current_" + label, path)
    if spec is None or spec.loader is None:
        raise RuntimeError("Current helper loader unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

c = _load_local("native9_inputs.py", INPUTS_BLOB, "inputs")
p = _load_local("original239_authority.py", PARENT_BLOB, "original239")
s = _load_local("original423_inputs.py", SUPPLIER_BLOB, "original423")
f = _load_local("fetch_original247.py", CARRIER_READER_BLOB, "original247_views")
CARRIER = copy.deepcopy(f.SPEC)
t = c.t
legacy = p.load_exact(_CHECKOUT, p.SPEC["packet"] + "/restore_inputs.py",
                      p.PINS["restore_inputs.py"], "unchanged_parent_primitives")
for _name in vars(t):
    if _name.startswith("APPLICATION_"):
        globals()[_name] = copy.deepcopy(getattr(t, _name))
for _name in ("TOOLCHAIN", "CONTROLS", "CONTROL_PINS", "LEDGER", "FOUNDATION", "AXIOMS"):
    globals()[_name] = copy.deepcopy(getattr(legacy, _name))
require = c.require
git_blob = c.git_blob
parse_json = c.parse_json
source_path = c.source_path
build_paths = c.build_paths
record = legacy.record
installed_file_fingerprint = legacy.installed_file_fingerprint
APPLICATION_SUCCESS = "EXACT_ORIGINAL239_AND423_PRODUCTS_READY"
APPLICATION_ACCEPTED_MODULES = [*p.SPEC["all_parent_modules"], t.ORIGINAL423["module"]]
APPLICATION_ACCEPTED_KEYS = {
    **p.SPEC["all_parent_keys"],
    t.ORIGINAL423["module"]: t.ORIGINAL423["historical_authority"]["original_accepted_module_key"],
}
APPLICATION_ACCEPTED_SOURCE_BLOBS = {
    **legacy.APPLICATION_ACCEPTED_SOURCE_BLOBS, **legacy.APPLICATION_BLOBS,
    t.ORIGINAL423["module"]: t.ORIGINAL423["source"]["computed_git_blob"],
}
APPLICATION_IMPORTED_KEYS = {m: APPLICATION_ACCEPTED_KEYS[m] for m in APPLICATION_IMPORTED_MODULES}
APPLICATION_RETAINED_NOT_IMPORTED_MODULES = [
    m for m in APPLICATION_ACCEPTED_MODULES if m not in APPLICATION_IMPORTED_MODULES]
APPLICATION_OWNER_PINS = copy.deepcopy(p.SPEC["owner_pins"])
HELPER_BLOBS = json.loads(r'''{
  "native9_inputs.py": "525a5f44808c7e7fdb58a0267a16ab416c1f2075",
  "original239_authority.py": "debebadafdd2e4481696e594bab586d2f2692d9a",
  "original423_inputs.py": "e38e1bf330db30f47b46a6f6842317c14c683bc6",
  "original239-spec.json": "e3a7e73d41d84b9044ed06af91cbd91bd7c4773d",
  "target_constants.py": "cf66d36a6a97bd5049bbe5f817e8ae3ab233dee7",
  "fetch_original247.py": "4fa10ca5b2d2622cba763e3a8fcb292319faccf5",
  "original247-spec.json": "ff816dc39c016e2a2674e6a7d3aa1238514080ef",
  "check.py": "48e8785bce732d9ebe61e3f16db6f11eb70aefe3",
  "collect_evidence.py": "f70c88147036b3535f8593a3895de7a31bfd90e0",
  "preflight.py": "13c875968a3c48d0c65d530b427bcdf71148a5ab",
  "run_imported_audits.py": "41b81d14372d8f1bf6640ba02086eb8eb4ed8ae4",
  "Registry.json": "d50adf71c456631fdd17ad57ab93c56072a39f2a",
  "authority/originalVerification.json": "554c37d20e95ddf5ac4635e2a66f38d3783f107e",
  "authority/originalDependencies.json": "45e87a634b92f2d17a4a8ea4b0fd9698c73fdd62",
  "authority/originalBinding.json": "2626dbfa86536a7e23eea7cb4880f6da7f929676",
  "authority/originalTrace.json": "162cc64def60f9d0af4c044734545b28bb230e4f"
}''')
PROTECTED_SOURCE_PINS = {
    **p.SPEC["fixed_files"],
    **{row["path"]: row["git_blob"] for row in legacy.APPLICATION_AUTHORITY_HELPERS.values()},
    **legacy.CONTINUATION_PRODUCER["fixed_source_files"],
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/restore_inputs.py":
        "e36cd329194fd37247323802c77e99751f751b97",
    "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement/target_constants.py":
        "87005d099b76527cd6761045a9ef3cfc1ed6790e",
}
PREPARE_SCHEMA = "p196-native9-original239-and423-preparation-v1"
INTAKE_SCHEMA = "p196-native9-original239-and423-intake-v1"
AFTER_SCHEMA = "p196-native9-original239-and423-after-v1"
ACCEPTANCE_SCHEMA = "p196-native9-original239-and423-acceptance-v1"

def regular_bytes(root, name, max_bytes=64 * 1024 * 1024):
    return c.regular_bytes(root, name, max_bytes=max_bytes)

def require_application_target_pins():
    c.require_target_contract()
    require(len(APPLICATION_ACCEPTED_MODULES) == len(set(APPLICATION_ACCEPTED_MODULES)) == 64
            and APPLICATION_ACCEPTED_MODULES == t.PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS
            and len(APPLICATION_IMPORTED_KEYS) == 12
            and len(APPLICATION_RETAINED_NOT_IMPORTED_MODULES) == 52,
            "Exact64 retained/12 imported/52 retained-only scope changed")
    require(len(APPLICATION_OWNER_PINS) == 25 and set(APPLICATION_ACCEPTED_KEYS) == set(APPLICATION_ACCEPTED_MODULES)
            and set(APPLICATION_ACCEPTED_SOURCE_BLOBS) == set(APPLICATION_ACCEPTED_MODULES),
            "Parent ownership or genuine accepted-key coverage differs")
    require([name for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)]
                == t.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS,
            "The exact448 retained product order differs")
    require(len(t.APPLICATION_FRESH_PRODUCT_PATHS) == 63
            and not set(APPLICATION_ACCEPTED_MODULES) & set(APPLICATION_MODULES),
            "Fresh63 and retained448 scope overlap")
    for row in t.PARENT239_REQUIRED_DEPENDENCY_SOURCES:
        require(APPLICATION_ACCEPTED_SOURCE_BLOBS[row["module"]] == row["source_git_blob"],
                "Actual239 source dependency differs")

def expected_manifest(restorer_blob, base_commit):
    require(re.fullmatch(r"[0-9a-f]{40}", restorer_blob)
            and (base_commit is None or re.fullmatch(r"[0-9a-f]{40}", base_commit)),
            "Invalid exact current CORE/base binding")
    require_application_target_pins()
    return {
        "schema": "p196-ten-four-eighteen-nine-native9-application-v1",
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
        "expected_new_modules": 9, "expected_new_builds": 9, "expected_first_replays": 9,
        "expected_full_endpoints": 11, "expected_explicit_arguments": 120,
        "expected_parent_modules": 63, "expected_parent_products": 441,
        "expected_supplier_modules": 1, "expected_supplier_products": 7,
        "expected_retained_modules": 64, "expected_retained_products": 448,
        "expected_fresh_products": 63, "expected_final_products": 511,
        "expected_installed_files_including_genuine_ledger": 449,
        "expected_imported_modules": 12, "expected_retained_unimported_modules": 52,
        "expected_parent_owner_files": 25,
        "retained_modules": list(APPLICATION_ACCEPTED_MODULES),
        "retained_accepted_keys": copy.deepcopy(APPLICATION_ACCEPTED_KEYS),
        "retained_source_blobs": copy.deepcopy(APPLICATION_ACCEPTED_SOURCE_BLOBS),
        "imported_module_keys": copy.deepcopy(APPLICATION_IMPORTED_KEYS),
        "retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
        "owner_pins": copy.deepcopy(APPLICATION_OWNER_PINS),
        "supplier_central_owner": copy.deepcopy(p.SPEC["central_registry"]),
        "original247": copy.deepcopy(CARRIER),
        "original239_acquisitions": 0, "current247_acquisitions": 1,
        "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0,
        "original239": copy.deepcopy(p.SPEC),
        "original423": copy.deepcopy(t.ORIGINAL423),
        "required_foundation_match": copy.deepcopy(t.REQUIRED_FOUNDATION_MATCH),
        "helper_blobs": copy.deepcopy(HELPER_BLOBS),
        "protected_source_pins": copy.deepcopy(PROTECTED_SOURCE_PINS),
        "protected_control_sha256": copy.deepcopy(CONTROL_PINS),
        "protected_control_paths": list(CONTROLS),
        "source_annex_index": t.SOURCE_ANNEX_INDEX,
        "source_annex_peer": t.SOURCE_ANNEX_PEER,
        "canonical_verifier": copy.deepcopy(t.CANONICAL_VERIFIER),
        "source_validator": copy.deepcopy(t.SOURCE_VALIDATOR),
        "resource_limits": copy.deepcopy(t.RESOURCE_LIMITS),
        "current_runtime_authority": {
            "source_commit": None, "run_id": None, "job_id": None, "attempt": None,
            "receipt": None, "ledger": None, "accepted_keys": None, "ready": False},
        "ledger_policy": "PRESERVE_ORIGINAL239_RAW_BYTES_BEFORE_NATIVE;ADD_ONLY_NINE_ACTUAL_FIRST_KEYS",
        "supplier_ledger_policy": "OBSERVE_ORIGINAL423_KEY_MEMBERSHIP;NO_SYNTHETIC_INSERTION",
        "original_proof_reexecution_allowed": False,
    }

def current_manifest(root):
    raw = regular_bytes(root, APPLICATION_PACKET + "/candidate-inputs.json")
    manifest = parse_json(raw, "Exact native9 candidate manifest")
    base = manifest.get("base_commit")
    require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
            "Current candidate base remains unbound")
    core_blob = git_blob(regular_bytes(root, APPLICATION_PACKET + "/restore_inputs.py"))
    require(manifest == expected_manifest(core_blob, base), "Whole native9 manifest differs")
    return raw, manifest

def validate_packet_sources(root):
    observed = c.validate_packet_sources(root)
    for name, pin in HELPER_BLOBS.items():
        raw = regular_bytes(root, APPLICATION_PACKET + "/" + name)
        require(git_blob(raw) == pin, "Current helper changed: " + name)
        observed[APPLICATION_PACKET + "/" + name] = c.record(raw)
    return observed

def validate_checkout_sources(root):
    observed = c.validate_checkout_sources(root)
    for module, blob in APPLICATION_ACCEPTED_SOURCE_BLOBS.items():
        name = source_path(module)
        raw = regular_bytes(root, name)
        require(git_blob(raw) == blob, "Retained source changed: " + module)
        observed[name] = c.record(raw)
    for name, blob in {**PROTECTED_SOURCE_PINS, **APPLICATION_OWNER_PINS,
                      p.SPEC["central_registry"]["path"]: p.SPEC["central_registry"]["git_blob"]}.items():
        raw = regular_bytes(root, name)
        require(git_blob(raw) == blob, "Current authority/owner changed: " + name)
        observed[name] = c.record(raw)
    for name in CONTROLS:
        observed[name] = c.record(regular_bytes(root, name))
    for name, sha256 in CONTROL_PINS.items():
        raw = regular_bytes(root, name)
        require(hashlib.sha256(raw).hexdigest() == sha256, "Protected control changed: " + name)
        observed[name] = c.record(raw)
    return observed

def write_receipt(path, value):
    path = Path(path)
    require(path.parent.is_dir() and not path.parent.is_symlink() and not path.is_symlink(),
            "Receipt path is not owned and regular")
    pending = path.with_name(path.name + ".pending")
    require(not pending.is_symlink(), "Receipt pending path is a symlink")
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with pending.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    pending.replace(path)
    require(regular_bytes(path.parent, path.name) == raw, "Atomic receipt readback differs")
    return c.record(raw)

def runtime_paths():
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    require(os.environ.get("GITHUB_ACTIONS") == "true" and sys.platform == "linux"
            and os.environ.get("LEAN_NUM_THREADS") == "1"
            and root == Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
            and _PACKET.relative_to(root).as_posix() == APPLICATION_PACKET,
            "Exact owned Linux GitHub runtime required")
    outer = tmp / CARRIER["directory_name"]
    donor = outer.joinpath(*c._relative(CARRIER["original239_prefix"].rstrip("/")))
    supplier = outer.joinpath(*c._relative(CARRIER["original423_zip_member"]))
    return root, tmp, donor, supplier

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
            pins[name] = c.record(regular_bytes(root, name))
        else:
            require(name.endswith("AGENTS.md"), "Required protected source absent: " + name)
            absent.append(name)
    return {"files": pins, "absent_instruction_files": absent}

def compare_protected(root, snapshot):
    require(protect_sources(root) == snapshot, "Current source/control/instruction set changed")

def module_key(root, module):
    stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
    h = hashlib.sha256(TOOLCHAIN.encode())
    h.update(regular_bytes(root, stem + ".olean"))
    h.update(regular_bytes(root, stem + ".trace"))
    return h.hexdigest()

def fingerprint_modules(root, modules):
    result = {name: installed_file_fingerprint(root, name)
              for module in modules for name in build_paths(module)}
    require(len(result) == 7 * len(modules), "Product inventory contains repeated paths")
    return result

def measured_compiler(root):
    result = subprocess.run(["lake", "env", "lean", "--version"], cwd=root / "lean",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30, check=True)
    text = result.stdout.decode("utf-8", errors="strict").strip()
    require(text == t.REQUIRED_FOUNDATION_MATCH["expected_compiler_version"],
            "Live compiler version differs")
    return text

def supplier_summary(verified):
    return {key: copy.deepcopy(value) for key, value in verified.items()
            if key not in ("product_bytes", "published_zip_bytes")}

def validate_acquisition(tmp, donor, supplier):
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Current247 view validation exceeded its unchanged budget")
    outer = tmp / CARRIER["directory_name"]
    require(outer.is_dir() and not outer.is_symlink()
            and donor == outer.joinpath(*c._relative(CARRIER["original239_prefix"].rstrip("/")))
            and supplier == outer.joinpath(*c._relative(CARRIER["original423_zip_member"])),
            "Current247 nested239/423 path identity differs")
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-original247-download.json")
    state = parse_json(raw, "Current one-carrier247 authenticated acquisition")
    require(state["schema"] == "p196-original247-authenticated-download-v1"
            and state["status"] == "EXACT_ORIGINAL247_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
            and state["source_commit"] == os.environ["GITHUB_SHA"]
            and state["original"] == CARRIER["original247"]
            and state["archive_acquisitions"] == state["current247_acquisitions"] == 1
            and state["original239_acquisitions"] == state["original423_provider_acquisitions"]
                == state["original423_git_blob_acquisitions"] == 0
            and state["archive_hash_verified"] is True and state["directory"] == outer.name
            and state["bound_payloads"] == 22818 and state["total_files"] == 22819
            and state["original_binding"] == CARRIER["binding"]
            and state["case_aliases_synthesized"] == state["member_bytes_rewritten"]
                == state["ledger_entries_synthesized"] == state["instruction_files_synthesized"] == 0,
            "The sole current247 acquisition is incomplete or differs")
    metadata_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-original247-artifact-metadata.json")
    require(state["artifact_metadata"] == c.record(metadata_raw), "Current provider metadata bytes differ")
    metadata = parse_json(metadata_raw, "Current exact original247 provider metadata")
    artifact = CARRIER["original247"]["artifact"]
    require(metadata["id"] == artifact["id"] and metadata["name"] == artifact["name"]
            and metadata["size_in_bytes"] == artifact["bytes"]
            and metadata["digest"] == "sha256:" + artifact["sha256"]
            and metadata["expired"] is False
            and metadata["workflow_run"]["id"] == CARRIER["original247"]["run_id"]
            and metadata["workflow_run"]["head_sha"] == CARRIER["original247"]["source_commit"],
            "Current original247 provider metadata identity differs")
    archive = tmp / (APPLICATION_RUNTIME + "-original247.zip")
    require(archive.is_file() and not archive.is_symlink(), "Verified original247 ZIP was not retained")
    st = archive.lstat()
    require(state["verified_zip_stat"] == {
                "dev": st.st_dev, "ino": st.st_ino, "mode": st.st_mode, "size": st.st_size,
                "mtime_ns": st.st_mtime_ns, "ctime_ns": st.st_ctime_ns}
            and state["archive"] == {"path": archive.name, "bytes": artifact["bytes"],
                                      "sha256": artifact["sha256"]},
            "The SAME fully hashed original247 ZIP object changed")
    binding_raw = regular_bytes(outer, "artifact-bindings.json", max_bytes=CARRIER["binding"]["bytes"])
    c.check_record(binding_raw, CARRIER["binding"], "Full current247 original binding")
    binding = parse_json(binding_raw, "Full current247 original binding")
    require(binding["schema"] == CARRIER["expected_binding_schema"]
            and binding["source_commit"] == CARRIER["original247"]["source_commit"]
            and str(binding["run_id"]) == str(CARRIER["original247"]["run_id"])
            and str(binding["run_attempt"]) == str(CARRIER["original247"]["run_attempt"])
            and binding["copied_files"] == len(binding["files"]) == 22818
            and binding["missing"] == CARRIER["expected_missing"]
            and binding["custody_errors"] == [],
            "Current247 complete transport binding differs")
    actual = set()
    for path in outer.rglob("*"):
        remaining()
        require(not path.is_symlink(), "Symlink in current247 transport")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
        else:
            require(path.is_dir(), "Special current247 transport member")
    require(actual == set(binding["files"]) | {"artifact-bindings.json"},
            "Current247 extracted inventory is no longer complete")
    retained = f.validate_retained_inputs(outer, binding, remaining)
    require(state["original239"] == retained["original239"]
            and state["original423"] == retained["original423"]
            and retained["original423"]["published_zip"]
                == t.ORIGINAL423["historical_authority"]["published_zip"],
            "Current247 retained original239/423 views changed")
    return c.record(raw)

def validate_supplier_before_install(root, donor, supplier, parent):
    authorities, authority_pins = s.read_original_authorities(root)
    zip_raw, zip_pin, products = s.read_original_bundle(supplier.parent, supplier.name)
    foundation = t.REQUIRED_FOUNDATION_MATCH
    for row in foundation["expected_products"]:
        require(row["path"] in parent["products"], "Parent lacks a required Foundation product")
        c.check_record(parent["products"][row["path"]], row, "Parent Foundation " + row["suffix"])
    fstem = "lean/.lake/build/lib/lean/" + foundation["module"].replace(".", "/")
    fkey = s._source_bound_key(parent["products"][fstem + ".olean"],
                              parent["products"][fstem + ".trace"], TOOLCHAIN)
    require(fkey == foundation["expected_accepted_key"]
            and APPLICATION_ACCEPTED_KEYS[foundation["module"]] == fkey,
            "Original239 Foundation objects differ from original423's actual dependency")
    sstem = "lean/.lake/build/lib/lean/" + t.ORIGINAL423["module"].replace(".", "/")
    key = s._source_bound_key(products[sstem + ".olean"], products[sstem + ".trace"], TOOLCHAIN)
    require(key == APPLICATION_ACCEPTED_KEYS[t.ORIGINAL423["module"]],
            "Original423 SAME-object accepted key differs")
    require(products[sstem + ".trace"] ==
                regular_bytes(root, s.AUTHORITY_FILES["originalTrace"]["path"]),
            "Published423 trace differs from its original authority")
    require(not (set(APPLICATION_MODULES) & set(parent["ledger"])),
            "A supposedly fresh target already has an accepted ledger entry")
    if t.ORIGINAL423["module"] in parent["ledger"]:
        require(parent["ledger"][t.ORIGINAL423["module"]] == key,
                "Parent ledger conflicts with original423")
    return {"authority_records": authority_pins, "zip": zip_pin,
            "products": products, "key": key}

def prepare_restore_admit():
    root, tmp, donor, supplier = runtime_paths()
    started = time.monotonic()
    manifest_raw, manifest = current_manifest(root)
    require(donor.is_dir() and not donor.is_symlink()
            and supplier.is_file() and not supplier.is_symlink(),
            "Both exact original239 directory and published423 ZIP are required")
    prepare_path = tmp / (APPLICATION_RUNTIME + "-preparation.json")
    intake_path = tmp / (APPLICATION_RUNTIME + "-intake.json")
    require(not prepare_path.exists() and not prepare_path.is_symlink()
            and not intake_path.exists() and not intake_path.is_symlink(),
            "Preparation/intake paths already exist")
    state = {
        "schema": PREPARE_SCHEMA, "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "source_compilations": 0, "kernel_replays": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0,
    }
    write_receipt(prepare_path, state)
    try:
        protected = protect_sources(root)
        acquisition = validate_acquisition(tmp, donor, supplier)
        state.update({"original247": copy.deepcopy(CARRIER["original247"]),
                      "original239_acquisitions": 0, "current247_acquisitions": 1,
                      "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0})
        c.require_fresh_products_absent(root)
        parent = p.authenticate_original239(donor, root)
        require(len(parent["products"]) == 441 and len(parent["ledger_raw"]) == 10148,
                "Complete original239 authority has wrong product/ledger scope")
        supplier_inputs = validate_supplier_before_install(root, donor, supplier, parent)
        install = {**parent["products"], LEDGER: parent["ledger_raw"]}
        require(len(install) == 442 and len(supplier_inputs["products"]) == 7,
                "Exact441+ledger and7 supplier copy plans required")
        state.update({
            "status": "ALL_ORIGINAL_BYTES_VALIDATED_BEFORE_INSTALLATION",
            "original239_authority": parent["compact_authority"],
            "original423_authority_records": supplier_inputs["authority_records"],
            "original423_zip": supplier_inputs["zip"],
            "parent_product_records": {name: record(data) for name, data in parent["products"].items()},
            "supplier_product_records": {name: record(data) for name, data in supplier_inputs["products"].items()},
            "genuine_ledger": c.record(parent["ledger_raw"]),
            "acquisition_receipt": acquisition,
            "protected_sources": protected,
            "fresh_products_absent": list(t.APPLICATION_FRESH_PRODUCT_PATHS),
        })
        write_receipt(prepare_path, state)
        for name, data in install.items():
            legacy.install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Restored original239 bytes differ: " + name)
        compiler = measured_compiler(root)
        supplied = s.validate_original423_inputs(root, supplier.parent, supplier.name, compiler)
        require(supplied["product_bytes"] == supplier_inputs["products"]
                and supplied["original_accepted_key"] == supplier_inputs["key"],
                "Live Foundation/supplier validation differs from the original byte plan")
        for name, data in supplied["product_bytes"].items():
            legacy.install_exact(root, name, data)
        require(regular_bytes(root, LEDGER) == parent["ledger_raw"],
                "Restoration supplemented or rewrote the genuine original239 ledger")
        c.require_fresh_products_absent(root)
        compare_protected(root, protected)
        all_bytes = {**parent["products"], **supplied["product_bytes"]}
        require(len(all_bytes) == 448, "Wrong full448 restored inventory")
        for name, data in all_bytes.items():
            require(regular_bytes(root, name) == data, "Installed retained bytes differ: " + name)
        keys = {m: module_key(root, m) for m in APPLICATION_ACCEPTED_MODULES}
        require(keys == APPLICATION_ACCEPTED_KEYS, "Installed64 original SAME-object keys differ")
        fingerprints = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)
        require(len(fingerprints) == 448, "Incomplete actual current448 before snapshot")
        elapsed = time.monotonic() - started
        require(elapsed <= 300, "Exact300-second restoration budget exceeded")
        intake = {
            "schema": INTAKE_SCHEMA, "status": APPLICATION_SUCCESS,
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "acquisition_receipt": acquisition,
            "original247": copy.deepcopy(CARRIER["original247"]),
            "original239_acquisitions": 0, "current247_acquisitions": 1,
            "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0,
            "target_modules": list(APPLICATION_MODULES),
            "requested_new_audits": list(APPLICATION_AUDITS),
            "explicit_endpoint_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
            "complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
            "public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
            "original239_authority": parent["compact_authority"],
            "original423": supplier_summary(supplied),
            "accepted_module_keys": keys, "imported_module_keys": copy.deepcopy(APPLICATION_IMPORTED_KEYS),
            "retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
            "installed_original_product_records": {name: record(data) for name, data in all_bytes.items()},
            "installed_dependency_fingerprints": fingerprints,
            "genuine_original239_ledger": c.record(parent["ledger_raw"]),
            "original423_key_present_in_genuine_ledger": t.ORIGINAL423["module"] in parent["ledger"],
            "foundation_key_present_in_genuine_ledger": FOUNDATION in parent["ledger"],
            "fresh_products_absent": list(t.APPLICATION_FRESH_PRODUCT_PATHS),
            "protected_sources": protected,
            "compiler_version_observation": compiler,
            "parent_modules": 63, "supplier_modules": 1, "retained_modules": 64,
            "parent_products": 441, "supplier_products": 7, "retained_products": 448,
            "installed_files_including_ledger": 449, "parent_owner_files": 25,
            "supplier_central_owner": copy.deepcopy(p.SPEC["central_registry"]),
            "source_compilations": 0, "kernel_replays": 0, "ledger_entries_synthesized": 0,
            "source_overwrites": 0, "historical_main_calls": 0,
            "elapsed_seconds": elapsed,
        }
        write_receipt(intake_path, intake)
        state["status"] = "COMPLETE448_RESTORATION_AND_SAME_LIVE423_ADMISSION"
        state["intake_receipt"] = c.record(regular_bytes(tmp, intake_path.name))
        state["current_before_product_count"] = 448
        state["elapsed_seconds"] = elapsed
        write_receipt(prepare_path, state)
        print(json.dumps({"status": APPLICATION_SUCCESS, "original239": 441,
                          "original423": 7, "current_before": 448, "final_pending": 511,
                          "genuine_ledger_bytes": 10148, "ledger_insertions": 0,
                          "fresh_builds_pending": 9, "first_replays_pending": 9,
                          "full_endpoints_pending": 11, "explicit_arguments": 120}, sort_keys=True))
        return intake
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["error"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(prepare_path, state)
        except BaseException as receipt_error:
            print("Preparation failure receipt could not be saved: " + str(receipt_error), file=sys.stderr)
        raise

def validate_intake(root, tmp, manifest_raw, manifest, parent, supplied):
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-intake.json")
    intake = parse_json(raw, "Current exact448 original-product intake")
    require(intake["schema"] == INTAKE_SCHEMA and intake["status"] == APPLICATION_SUCCESS
            and intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["base_commit"] == manifest["base_commit"]
            and intake["manifest"] == record(manifest_raw),
            "Current448 intake source/base/manifest identity differs")
    current_root, current_tmp, donor, supplier = runtime_paths()
    require(current_root == root and current_tmp == tmp, "After runtime root differs")
    require(intake["acquisition_receipt"] == validate_acquisition(tmp, donor, supplier),
            "Current acquisition changed between restoration and after validation")
    require(intake["original247"] == CARRIER["original247"]
            and intake["current247_acquisitions"] == 1
            and intake["original239_acquisitions"] == intake["original423_provider_acquisitions"]
                == intake["original423_git_blob_acquisitions"] == 0,
            "Current intake changed the exact single-carrier acquisition accounting")
    require(intake["target_modules"] == APPLICATION_MODULES
            and intake["requested_new_audits"] == APPLICATION_AUDITS
            and intake["explicit_endpoint_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and intake["complete_source_public_types"] == APPLICATION_PUBLIC_TYPES
            and intake["public_result_types"] == APPLICATION_RESULT_TYPES,
            "Current448 intake full interface differs")
    require(intake["original239_authority"] == parent["compact_authority"]
            and intake["accepted_module_keys"] == APPLICATION_ACCEPTED_KEYS
            and intake["imported_module_keys"] == APPLICATION_IMPORTED_KEYS
            and intake["retained_not_imported_modules"] == APPLICATION_RETAINED_NOT_IMPORTED_MODULES,
            "Current intake differs from newly authenticated original authorities")
    comparable = supplier_summary(supplied)
    previous = copy.deepcopy(intake["original423"])
    current = copy.deepcopy(comparable)
    require(set(previous["destinations"]) == set(supplied["product_bytes"]),
            "Original423 before-destination scope differs")
    for name, data in supplied["product_bytes"].items():
        require(previous["destinations"][name]["record"] == c.record(data)
                and type(previous["destinations"][name]["existing"]) is bool,
                "Original423 before-destination identity differs")
    require(previous["parent_ledger_record"] == c.record(parent["ledger_raw"]),
            "Original supplier verification did not retain the genuine parent ledger")
    previous.pop("destinations")
    current.pop("destinations")
    previous.pop("parent_ledger_record")
    current.pop("parent_ledger_record")
    require(previous == current, "Read-only original423 authority or Foundation comparison changed")
    all_bytes = {**parent["products"], **supplied["product_bytes"]}
    require(intake["installed_original_product_records"] ==
                {name: record(data) for name, data in all_bytes.items()}
            and intake["genuine_original239_ledger"] == c.record(parent["ledger_raw"]),
            "Current intake's full original bytes/ledger records differ")
    require(intake["fresh_products_absent"] == t.APPLICATION_FRESH_PRODUCT_PATHS
            and intake["parent_modules"] == 63 and intake["supplier_modules"] == 1
            and intake["retained_modules"] == 64 and intake["parent_products"] == 441
            and intake["supplier_products"] == 7 and intake["retained_products"] == 448
            and intake["installed_files_including_ledger"] == 449 and intake["parent_owner_files"] == 25,
            "Exact current448 admission inventory differs")
    require(intake["supplier_central_owner"] == p.SPEC["central_registry"]
            and intake["source_compilations"] == intake["kernel_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_main_calls"] == 0
            and 0 <= intake["elapsed_seconds"] <= 300,
            "Admission claims execution, mutation, or changed limits")
    require(intake["original423_key_present_in_genuine_ledger"] ==
                (t.ORIGINAL423["module"] in parent["ledger"])
            and intake["foundation_key_present_in_genuine_ledger"] == (FOUNDATION in parent["ledger"]),
            "Genuine ledger membership was changed or inferred")
    compare_protected(root, intake["protected_sources"])
    require(intake["installed_dependency_fingerprints"] ==
                fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES),
            "One of the448 original current byte/stat fingerprints changed")
    require({m: module_key(root, m) for m in APPLICATION_ACCEPTED_MODULES}
                == APPLICATION_ACCEPTED_KEYS,
            "A preserved SAME-object original key changed")
    for name, data in all_bytes.items():
        require(regular_bytes(root, name) == data, "Current preserved original bytes differ: " + name)
    return raw, intake

def validate_current_canonical(root, tmp, manifest, parent):
    report_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.json")
    log_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.log")
    report = parse_json(report_raw, "Current native9 canonical report")
    legacy.validate_report(report, os.environ["GITHUB_SHA"])
    require(report["schema"] == 1 and report["status"] == "passed" and report["errors"] == []
            and report["source_commit"] == os.environ["GITHUB_SHA"]
            and report["base"] == manifest["base_commit"] and report["mode"] == "changed"
            and report["toolchain"] == TOOLCHAIN
            and report["compiler_version"] == t.REQUIRED_FOUNDATION_MATCH["expected_compiler_version"],
            "Current canonical source/base/compiler identity differs")
    require(report["requested_build_modules"] == sorted(APPLICATION_MODULES)
            and report["requested_audit_projects"] == [APPLICATION_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 9
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 11
            and report["kernel_replay_batch_size"] == 1,
            "Exact9-build/11-source-audit canonical scope differs")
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
            and replay["module_count"] == replay["requested_replay_count"] == 9
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == keys,
            "Exact nine FIRST SAME-object replay keys were not accepted")
    require(set(report["endpoint_audits"]) == {APPLICATION_PROJECT},
            "An extra project audit is being claimed")
    audit = report["endpoint_audits"][APPLICATION_PROJECT]
    require(audit["requested"] == APPLICATION_AUDITS
            and set(audit["observed_axioms"]) == set(APPLICATION_AUDITS)
            and all(isinstance(value, list) and set(value) <= AXIOMS
                    for value in audit["observed_axioms"].values()),
            "The complete eleven source endpoints or their axioms differ")
    ledger_raw = regular_bytes(root, LEDGER)
    ledger = parse_json(ledger_raw, "Genuine parent ledger plus current FIRST keys")
    require(not set(parent["ledger"]) & set(APPLICATION_MODULES)
            and ledger == {**parent["ledger"], **keys},
            "Current ledger is not exactly original239 plus nine actual FIRST keys")
    require((t.ORIGINAL423["module"] in ledger) == (t.ORIGINAL423["module"] in parent["ledger"])
            and (FOUNDATION in ledger) == (FOUNDATION in parent["ledger"]),
            "An old absent accepted key was synthesized")
    text = log_raw.decode("utf-8", errors="strict")
    compiled_lines = [line for line in text.splitlines() if "Built " in line or "Building " in line]
    def mentions(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line) is not None
    unexpected = [line for line in compiled_lines
                  if any(mentions(line, m) for m in APPLICATION_ACCEPTED_MODULES)]
    require(unexpected == [], "An accepted old source was compiled")
    require("ALL CHECKS PASSED" in text
            and "[kernel replay] 9 module(s); 0 unchanged since lean4checker last accepted them; 9 to re-check" in text,
            "Current canonical completion/FIRST log is missing")
    final = fingerprint_modules(root, [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES])
    require(len(final) == 511, "The canonical final511 product inventory is incomplete")
    return {
        "report_raw": report_raw, "report": report, "log_raw": log_raw, "audit": audit,
        "keys": keys, "ledger_raw": ledger_raw, "ledger": ledger, "final_fingerprints": final,
        "unexpected_original_compilations": unexpected,
        "observed_new_compilation_modules": [
            m for m in APPLICATION_MODULES if any(mentions(line, m) for line in compiled_lines)],
        "build_authority": "ALL63_FRESH_PRODUCTS_ABSENT_BEFORE_AND_PRESENT_AFTER_SUCCESSFUL_CANONICAL_BUILD",
        "displayed_build_log_may_be_truncated": True,
    }

def validate_full_imported(root, tmp, canonical):
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-full-imported-audits.json")
    receipt = parse_json(raw, "All eleven full imported statements")
    require(receipt["schema"] == "p196-ten-four-eighteen-nine-native9-full-imported-audits-v1"
            and receipt["status"] == "ALL_ELEVEN_FULL_IMPORTED_EXAMPLES_PASSED"
            and receipt["source_commit"] == os.environ["GITHUB_SHA"]
            and receipt["inputs"] == APPLICATION_IMPORTED_AUDIT_INPUTS
            and receipt["full_example_count"] == 11
            and receipt["accepted_input_compilations"] == receipt["kernel_replay_invocations"] == 0,
            "Full imported statement receipt scope/status differs")
    before, after = (receipt["all511_product_fingerprints_before"],
                     receipt["all511_product_fingerprints_after"])
    require(before == after == canonical["final_fingerprints"] and len(after) == 511,
            "A current511 product byte/stat fingerprint changed across full imported examples")
    require(receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"]),
            "Full imported examples changed the genuine canonical ledger")
    rows = receipt["results"]
    require(len(rows) == 9, "Nine complete imported files required")
    work = tmp / (APPLICATION_RUNTIME + "-full-imported-audits")
    wanted = {name for i in range(9) for name in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")}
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
    root, tmp, donor, supplier = runtime_paths()
    started = time.monotonic()
    manifest_raw, manifest = current_manifest(root)
    after_path = tmp / (APPLICATION_RUNTIME + "-after.json")
    acceptance_path = tmp / (APPLICATION_RUNTIME + "-acceptance.json")
    require(not after_path.exists() and not after_path.is_symlink()
            and not acceptance_path.exists() and not acceptance_path.is_symlink(),
            "Final current receipts already exist")
    failure_path = tmp / (APPLICATION_RUNTIME + "-check-failure.json")
    try:
        # A fresh in-memory historical validation; no saved preparation is an authority.
        parent = p.authenticate_original239(donor, root)
        compiler = measured_compiler(root)
        supplied = s.validate_original423_inputs(root, supplier.parent, supplier.name, compiler)
        intake_raw, intake = validate_intake(root, tmp, manifest_raw, manifest, parent, supplied)
        canonical = validate_current_canonical(root, tmp, manifest, parent)
        full_raw, full = validate_full_imported(root, tmp, canonical)
        compare_protected(root, intake["protected_sources"])
        require(time.monotonic() - started <= 300, "Exact300-second after/checker budget exceeded")
        after = {
            "schema": AFTER_SCHEMA, "status": "ALL448_RETAINED_PRODUCTS_PRESERVED_FINAL511_VERIFIED",
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": record(manifest_raw), "intake": record(intake_raw),
            "original247": copy.deepcopy(CARRIER["original247"]),
            "original239_acquisitions": 0, "current247_acquisitions": 1,
            "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0,
            "original239_authority": parent["compact_authority"],
            "original423_published_zip": supplied["published_zip"],
            "original423_key": supplied["original_accepted_key"],
            "original423_parent_ledger_membership": t.ORIGINAL423["module"] in parent["ledger"],
            "genuine_original239_ledger": c.record(parent["ledger_raw"]),
            "current_ledger": c.record(canonical["ledger_raw"]),
            "new_module_keys": canonical["keys"],
            "all448_product_fingerprints_before": intake["installed_dependency_fingerprints"],
            "all448_product_fingerprints_after": {
                name: canonical["final_fingerprints"][name]
                for name in intake["installed_dependency_fingerprints"]},
            "all511_product_fingerprints_after": canonical["final_fingerprints"],
            "protected_sources": intake["protected_sources"],
            "canonical_report": record(canonical["report_raw"]),
            "canonical_log": record(canonical["log_raw"]),
            "full_imported_audits": record(full_raw),
            "unexpected_original_compilations": canonical["unexpected_original_compilations"],
            "observed_new_compilation_modules": canonical["observed_new_compilation_modules"],
            "build_authority": canonical["build_authority"],
            "displayed_build_log_may_be_truncated": True,
            "retained_modules": 64, "retained_products": 448, "final_products": 511,
            "new_builds": 9, "new_first_replays": 9, "full_source_endpoints": 11,
            "full_imported_examples": 11, "explicit_arguments": 120,
            "original_source_compilations": 0, "original_kernel_replays": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
        }
        require(after["all448_product_fingerprints_before"] == after["all448_product_fingerprints_after"],
                "Final retained448 snapshot differs")
        after_pin = write_receipt(after_path, after)
        result = {
            "schema": ACCEPTANCE_SCHEMA, "status": "NINE_FIRST_AND_ELEVEN_FULL_STATEMENTS_ACCEPTED",
            "source_commit": os.environ["GITHUB_SHA"], "base_commit": manifest["base_commit"],
            "manifest": c.record(manifest_raw), "intake": c.record(intake_raw),
            "after": after_pin, "canonical_report": c.record(canonical["report_raw"]),
            "canonical_log": c.record(canonical["log_raw"]), "full_imported_audits": c.record(full_raw),
            "target_modules": list(APPLICATION_MODULES), "target_source_blobs": copy.deepcopy(APPLICATION_BLOBS),
            "accepted_module_keys": canonical["keys"],
            "full_source_endpoints": canonical["audit"],
            "explicit_endpoint_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
            "complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
            "public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
            "original247": copy.deepcopy(CARRIER["original247"]),
            "original239_acquisitions": 0, "current247_acquisitions": 1,
            "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0,
            "original239": parent["compact_authority"], "original423": supplier_summary(supplied),
            "original_accepted_keys_preserved": copy.deepcopy(APPLICATION_ACCEPTED_KEYS),
            "imported_module_keys": copy.deepcopy(APPLICATION_IMPORTED_KEYS),
            "retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
            "owner_pins": copy.deepcopy(APPLICATION_OWNER_PINS),
            "supplier_central_owner": copy.deepcopy(p.SPEC["central_registry"]),
            "genuine_original239_ledger": c.record(parent["ledger_raw"]),
            "current_ledger": c.record(canonical["ledger_raw"]),
            "fresh_product_records": {
                name: record(regular_bytes(root, name)) for name in t.APPLICATION_FRESH_PRODUCT_PATHS},
            "all511_product_fingerprints": canonical["final_fingerprints"],
            "all448_old_bytes_and_stat_fingerprints_unchanged": True,
            "all511_unchanged_across_full_imported_examples": True,
            "new_builds": 9, "first_same_object_replays": 9,
            "full_source_audits": 11, "full_imported_examples": 11, "explicit_arguments": 120,
            "old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0,
            "whole_original239_and_nested_carriers_preserved": True,
            "whole_original423_published_zip_preserved": True,
            "original_acceptance_raw_visibility_before_intake": "ARTIFACT_ONLY_46854685_BYTES",
            "evidence_limit": (
                "Original239's complete pinned acceptance and inherited authorities were validated from "
                "the retained original239 subtree of one authenticated247 carrier. Existing423's "
                "seven products from its retained published ZIP and original accepted key were "
                "matched to all seven current Foundation products, source and live compiler. No old "
                "source was rebuilt and no old key was replayed or inserted. Nine fresh sources received "
                "nine FIRST canonical SAME-object replays and eleven complete source/imported audits. "
                "All448 retained products and genuine parent ledger entries were preserved."),
            "mathematical_scope": (
                "These exact supplied-canonical, SAME-history incoming restrictions, width/time "
                "consequences and finite controls preserve their complete premises and conclusions. "
                "They do not prove occurrence of a control in orbit196 or a resolution of P196."),
        }
        acceptance_pin = write_receipt(acceptance_path, result)
        compact = {
            "schema": "COMPACT_NATIVE9_ACCEPTANCE_V1", "status": result["status"],
            "source_commit": result["source_commit"], "base_commit": result["base_commit"],
            "target_modules": result["target_modules"], "accepted_module_keys": result["accepted_module_keys"],
            "endpoints": list(APPLICATION_AUDITS), "full_arguments": APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
            "observed_axioms": canonical["audit"]["observed_axioms"],
            "acceptance": acceptance_pin, "intake": result["intake"], "after": after_pin,
            "canonical_report": result["canonical_report"], "full_imported_audits": result["full_imported_audits"],
            "current_ledger": result["current_ledger"], "retained448_unchanged": True,
            "final511_unchanged": True, "genuine_parent_ledger_plus_nine_first_keys": True,
            "old_compilations": 0, "old_replays": 0, "synthetic_keys": 0,
            "original239_acquisitions": 0, "current247_acquisitions": 1,
            "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0,
        }
        text = json.dumps(compact, sort_keys=True)
        require(len(text.encode("utf-8")) < 200000, "Compact current acceptance exceeds stdout bound")
        print(text)
        return result
    except BaseException as error:
        failure = {"schema": "p196-native9-after-checker-failure-v1", "status": "FAILED_CLOSED",
                   "source_commit": os.environ.get("GITHUB_SHA"),
                   "error": {"type": type(error).__name__, "message": str(error)},
                   "acceptance_claimed": False}
        try:
            write_receipt(failure_path, failure)
        except BaseException as receipt_error:
            print("Final failure receipt could not be saved: " + str(receipt_error), file=sys.stderr)
        raise

if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("prepare_restore_admit", "after"),
            "Usage: restore_inputs.py prepare_restore_admit|after")
    if sys.argv[1] == "prepare_restore_admit":
        prepare_restore_admit()
    else:
        finish_after_and_check()
