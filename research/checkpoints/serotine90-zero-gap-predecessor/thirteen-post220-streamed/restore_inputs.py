#!/usr/bin/env python3
"""Restore thirteen new targets from immutable original authorities; inactive until reviewed.

Usage:
  restore_inputs.py UNIFORM_DONOR HISTORY_DONOR CENTRALONE_DONOR ACTUAL1359_DONOR RECEIPT
No original main, accepted compilation, replay or ledger union is permitted.
"""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
_LIVE_CONTEXT_TOKEN = object()

_PACKET_DIR = Path(__file__).resolve(strict=True).parent
_LOCAL_HELPERS = {
    "legacy": ("authority_centralone_restore.py", "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1"),
    "actual1359_authority": ("authority_actual1359_restore.py", "d42e22c4810cc75ebe89d204e182019a331dafa9"),
    "actual1359_admission": ("admit_actual1359.py", "41abf702088991b589464ce82e07d11343171f6d"),
    "targets": ("target_constants.py", "e1d65b4bf29c953407b1fbe92306e664f4ba0e68"),
}


def _checked_local_helpers():
    paths = {}
    for label, (filename, expected) in _LOCAL_HELPERS.items():
        path = _PACKET_DIR / filename
        if path.is_symlink() or not path.is_file():
            raise RuntimeError("Missing immutable helper: " + filename)
        raw = path.read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if actual != expected:
            raise RuntimeError("Immutable helper source differs: " + filename)
        paths[label] = path
    return paths


def _import_pinned(path, label):
    spec = importlib.util.spec_from_file_location("serotine90_outer_five_immutable_" + label, path)
    if spec is None or spec.loader is None:
        raise RuntimeError("Immutable helper loader unavailable: " + label)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if module.__name__ == "__main__":
        raise RuntimeError("An original main may not run")
    return module


_LOCAL_PATHS = _checked_local_helpers()
_legacy = _import_pinned(_LOCAL_PATHS["legacy"], "legacy")
_actual1359 = _import_pinned(_LOCAL_PATHS["actual1359_authority"], "actual1359_authority")
_admission = _import_pinned(_LOCAL_PATHS["actual1359_admission"], "actual1359_admission")
_targets = _import_pinned(_LOCAL_PATHS["targets"], "targets")

# Aliases retain each utility's original module globals. No historical
# APPLICATION_* dictionary is assigned to or mutated by this wrapper.
for _name in (
    "require", "sha", "record", "git_blob", "source_path", "object_stem",
    "build_paths", "safe_path", "intern_original_bytes", "share_original_reader",
    "regular_bytes", "check_pin", "check_record", "parse_json", "replay_key",
    "validate_report", "write_receipt", "install_exact", "installed_file_fingerprint",
    "declared_audits", "load_pinned_parser",
):
    globals()[_name] = getattr(_legacy, _name)
for _name in ("TOOLCHAIN", "CONTROLS", "CONTROL_PINS", "LEDGER", "FOUNDATION", "AXIOMS"):
    globals()[_name] = copy.deepcopy(getattr(_legacy, _name))
for _name in vars(_targets):
    if _name.startswith("APPLICATION_"):
        globals()[_name] = copy.deepcopy(getattr(_targets, _name))

LEGACY_PRODUCER_TAGS = list(_legacy.PRODUCER_TAGS)
PRODUCER_TAGS = [*LEGACY_PRODUCER_TAGS, "actual1359"]
PRODUCERS = copy.deepcopy(_legacy.PRODUCERS)
PRODUCERS["actual1359"] = {
    **copy.deepcopy(_admission.ACTUAL1359_PRODUCER),
    "metadata": _admission.actual1359_producer_metadata(),
    "additional_fixed_files": {},
}
APPLICATION_ACCEPTED_MODULES = [
    *_legacy.APPLICATION_ACCEPTED_MODULES, *_admission.ADDITIONAL_MODULES]
APPLICATION_ACCEPTED_KEYS = {
    **_legacy.APPLICATION_ACCEPTED_KEYS, **_admission.ADDITIONAL_KEYS}
APPLICATION_ACCEPTED_SOURCE_BLOBS = {
    **_legacy.APPLICATION_ACCEPTED_SOURCE_BLOBS, **_admission.ADDITIONAL_SOURCE_BLOBS}
APPLICATION_ACCEPTED_IMPORTS = copy.deepcopy({
    **_legacy.APPLICATION_ACCEPTED_IMPORTS, **_admission.ADDITIONAL_IMPORTS})
APPLICATION_MODULE_DONORS = {
    **_legacy.APPLICATION_MODULE_DONORS,
    **{m: "actual1359" for m in _admission.ADDITIONAL_MODULES},
}
APPLICATION_ACCEPTANCE_AUTHORITIES = {
    **copy.deepcopy(_legacy.APPLICATION_ACCEPTANCE_AUTHORITIES),
    **{m: {"donor": "actual1359", "path": path}
       for m, path in _admission.ADDITIONAL_AUTHORITY_PATHS.items()},
}
APPLICATION_OWNER_PINS = {
    **_legacy.APPLICATION_OWNER_PINS, **_admission.ADDITIONAL_OWNER_PINS}
APPLICATION_OWNER_DONORS = {
    **_legacy.APPLICATION_OWNER_DONORS,
    **{name: "actual1359" for name in _admission.ADDITIONAL_OWNER_PINS},
}
APPLICATION_SUPPORT_FILES = dict(_legacy.APPLICATION_SUPPORT_FILES)
APPLICATION_KNOWN_ABSENT_KEYS = dict(_legacy.APPLICATION_KNOWN_ABSENT_KEYS)
APPLICATION_SHARED_MODULES = list(_legacy.APPLICATION_SHARED_MODULES)
APPLICATION_SHARED_DONOR_TAGS = list(LEGACY_PRODUCER_TAGS)
APPLICATION_RETAINED_NOT_IMPORTED_MODULES = [
    m for m in APPLICATION_ACCEPTED_MODULES if m not in APPLICATION_IMPORTED_MODULES]
APPLICATION_PROVENANCE_ONLY_MODULES = list(dict.fromkeys([
    *[m for m in _legacy.APPLICATION_PROVENANCE_ONLY_MODULES
      if m not in APPLICATION_IMPORTED_MODULES],
    *APPLICATION_RETAINED_NOT_IMPORTED_MODULES,
    *[m for m in _admission.ACTUAL1359_PRODUCER["modules"]
      if m not in APPLICATION_ACCEPTED_MODULES],
    *[m for m in _actual1359.GENERIC1359_PRODUCER["modules"]
      if m not in APPLICATION_ACCEPTED_MODULES],
]))
APPLICATION_AUTHORITY_HELPERS = {
    **copy.deepcopy(_legacy.APPLICATION_AUTHORITY_HELPERS),
    **{label: {"path": APPLICATION_PACKET + "/" + filename, "git_blob": blob}
       for label, (filename, blob) in _LOCAL_HELPERS.items()},
}


def producer_metadata(tag):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    if tag == "actual1359":
        return _admission.actual1359_producer_metadata()
    return _legacy.producer_metadata(tag)


def producer_receipt(tag):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    if tag == "actual1359":
        return _admission.actual1359_producer_receipt()
    return _legacy.producer_receipt(tag)


def require_producer_pins(tag):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    if tag == "actual1359":
        _admission.require_actual1359_authority(_actual1359)
    else:
        _legacy.require_producer_pins(tag)


def load_authorities(root):
    for row in APPLICATION_AUTHORITY_HELPERS.values():
        require(git_blob(regular_bytes(root, row["path"])) == row["git_blob"],
                "Immutable authority helper differs: " + row["path"])
    authorities = _legacy.load_authorities(root)
    # The reviewed extra layer explicitly supports this checked bytes interner.
    _actual1359.regular_bytes = share_original_reader(_actual1359.regular_bytes)
    _admission.require_actual1359_authority(_actual1359)
    authorities["actual1359_authority"] = _actual1359
    authorities["actual1359_admission"] = _admission
    return authorities


def read_original_producer(tag, directory, root, authorities, parser, state):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    if tag != "actual1359":
        return _legacy.read_original_producer(tag, directory, root, authorities, parser, state)
    authority = authorities["actual1359_authority"]
    reader = authority.regular_bytes
    directory = Path(directory)
    require(not directory.is_symlink() and directory.is_dir(),
            "Exact extracted actual1359 donor required")
    directory = directory.resolve(strict=True)

    def tracked_reader(base, relative):
        data = reader(base, relative)
        path = safe_path(Path(base), relative).resolve(strict=True)
        name = path.relative_to(directory).as_posix()
        state["used_original_files"][tag][name] = record(data)
        return data

    authority.regular_bytes = tracked_reader
    try:
        bundle = _admission.read_actual1359_producer_packet(directory, authority)
    finally:
        authority.regular_bytes = reader
    require(state["used_original_files"][tag] == {
                name: record(data) for name, data in bundle["payload"].items()},
            "Complete actual1359 consumed-file tracking differs")
    for name in CONTROLS:
        require(bundle["payload"][name] == regular_bytes(root, name),
                "Actual1359/current canonical control differs: " + name)
    return bundle


def validate_original_producer(tag, bundle, authorities, parser):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    if tag != "actual1359":
        result = _legacy.validate_original_producer(tag, bundle, authorities, parser)
        if tag == "centralone":
            authorities["_current_centralone_bundle"] = bundle
            authorities["_current_centralone_result"] = result
        return result
    require("_current_centralone_bundle" in authorities
            and "_current_centralone_result" in authorities,
            "Validate the genuine central-one live baseline before extra admission")
    live_raw = authorities["_current_centralone_bundle"]["payload"][LEDGER]
    value = _admission.validate_actual1359_producer(
        bundle, parser, authorities["actual1359_authority"], live_raw)
    receipt = value["receipt"]
    expected_authorities = {
        m: {"donor": "actual1359", "path": path}
        for m, path in _admission.ADDITIONAL_AUTHORITY_PATHS.items()}
    history = {
        "accepted_producer": producer_receipt(tag),
        "read_only_admission": receipt,
        "original_intake": value["intake"],
        "original_acceptance": value["acceptance"],
        "original_binding_history": receipt["original_bindings"],
        "archived_ledger": receipt["archived_ledger"],
        "current_live_ledger_baseline": receipt["live_ledger_baseline"],
        "observed_live_ledger_membership": receipt["observed_live_ledger_membership"],
    }
    return {"report": value["report"], "acceptance": value["acceptance"],
            "intake": value["intake"], "ledger": value["archived_ledger"],
            "authorities": expected_authorities, "history": history,
            "admission": value}


def require_application_target_pins():
    require(PRODUCER_TAGS == ["uniform", "history", "centralone", "actual1359"]
            and len(APPLICATION_MODULES) == 13 and len(APPLICATION_AUDITS) == 20
            and APPLICATION_AUDITS == [
                e for m in APPLICATION_MODULES for e in APPLICATION_ENDPOINTS[m]]
            and list(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12]
            and set(APPLICATION_PUBLIC_TYPES) == set(APPLICATION_RESULT_TYPES)
                == set(APPLICATION_AUDITS),
            "Fresh complete13-module/20-audit/373-argument scope differs")
    require(set(APPLICATION_MODULES) == set(APPLICATION_BLOBS)
            == set(APPLICATION_IMPORTS) == set(APPLICATION_ENDPOINTS)
                == set(APPLICATION_SOURCE_AUDITS) == set(APPLICATION_FRESH_DEPENDENCIES),
            "Fresh source/import/endpoint maps differ")
    require(len(APPLICATION_ACCEPTED_MODULES) == len(set(APPLICATION_ACCEPTED_MODULES)) == 38
            and set(APPLICATION_ACCEPTED_MODULES) == set(APPLICATION_ACCEPTED_KEYS)
                == set(APPLICATION_ACCEPTED_SOURCE_BLOBS) == set(APPLICATION_ACCEPTED_IMPORTS)
                == set(APPLICATION_MODULE_DONORS) == set(APPLICATION_ACCEPTANCE_AUTHORITIES)
            and len(APPLICATION_IMPORTED_MODULES) == 29
            and APPLICATION_IMPORTED_KEYS == {
                m: APPLICATION_ACCEPTED_KEYS[m] for m in APPLICATION_IMPORTED_MODULES}
            and APPLICATION_RETAINED_NOT_IMPORTED_MODULES == [
                m for m in APPLICATION_ACCEPTED_MODULES if m not in APPLICATION_IMPORTED_MODULES]
            and len(APPLICATION_RETAINED_NOT_IMPORTED_MODULES) == 9,
            "Exact imported29/restored38 source scope differs")
    require(APPLICATION_STANDARD_IMPORTS == ["Std", "Lean"]
            and APPLICATION_FRESH_DEPENDENCIES == {
                m: [d for d in APPLICATION_IMPORTS[m] if d in APPLICATION_MODULES]
                for m in APPLICATION_MODULES}
            and all(all(APPLICATION_MODULES.index(d) < i
                        for d in APPLICATION_FRESH_DEPENDENCIES[m])
                    for i, m in enumerate(APPLICATION_MODULES)),
            "Pinned standard imports or ordered fresh dependency DAG differs")
    require(all(len(APPLICATION_SOURCE_AUDITS[m])
                    == len(set(APPLICATION_SOURCE_AUDITS[m]))
                and all(e.startswith(m + ".") for e in APPLICATION_SOURCE_AUDITS[m])
                and [e for e in APPLICATION_SOURCE_AUDITS[m] if e in APPLICATION_AUDITS]
                    == APPLICATION_ENDPOINTS[m]
                for m in APPLICATION_MODULES),
            "Exact source print declarations and selected full audits differ")
    closure, visited, todo = set(), set(), list(APPLICATION_MODULES)
    imports = {**APPLICATION_ACCEPTED_IMPORTS, **APPLICATION_IMPORTS}
    while todo:
        module = todo.pop()
        if module in visited:
            continue
        visited.add(module)
        for name in imports[module]:
            if name in APPLICATION_STANDARD_IMPORTS:
                continue
            require(name in imports, "Unresolved actual import: " + name)
            if name in APPLICATION_ACCEPTED_MODULES:
                closure.add(name)
            todo.append(name)
    require(closure == set(APPLICATION_IMPORTED_MODULES)
            and set(APPLICATION_MODULES).isdisjoint(APPLICATION_ACCEPTED_MODULES)
            and set(APPLICATION_PROVENANCE_ONLY_MODULES).isdisjoint(APPLICATION_IMPORTED_MODULES),
            "Actual recursive import closure differs")
    require(sum(d == "uniform" for d in APPLICATION_MODULE_DONORS.values()) == 15
            and sum(d == "history" for d in APPLICATION_MODULE_DONORS.values()) == 15
            and sum(d == "centralone" for d in APPLICATION_MODULE_DONORS.values()) == 4
            and sum(d == "actual1359" for d in APPLICATION_MODULE_DONORS.values()) == 4
            and APPLICATION_MODULE_DONORS[FOUNDATION] == "uniform"
            and len(APPLICATION_OWNER_PINS) == 23
            and set(APPLICATION_OWNER_DONORS) == set(APPLICATION_OWNER_PINS)
            and len(APPLICATION_SHARED_MODULES) == 3
            and APPLICATION_KNOWN_ABSENT_KEYS == {FOUNDATION: APPLICATION_ACCEPTED_KEYS[FOUNDATION]},
            "Selected original delivery/ownership/known-absence scope differs")
    for blob in [*APPLICATION_BLOBS.values(), *APPLICATION_ACCEPTED_SOURCE_BLOBS.values(),
                 *APPLICATION_OWNER_PINS.values(),
                 *[row["git_blob"] for row in APPLICATION_AUTHORITY_HELPERS.values()]]:
        require(re.fullmatch(r"[0-9a-f]{40}", blob), "Unresolved source or authority pin")
    for key in APPLICATION_ACCEPTED_KEYS.values():
        require(re.fullmatch(r"[0-9a-f]{64}", key), "Unresolved accepted replay key")
    require(sum(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 373
            and [row["module"] for row in APPLICATION_IMPORTED_AUDIT_INPUTS] == APPLICATION_MODULES
            and [e for row in APPLICATION_IMPORTED_AUDIT_INPUTS for e in row["endpoints"]] == APPLICATION_AUDITS
            and [n for row in APPLICATION_IMPORTED_AUDIT_INPUTS for n in row["explicit_arguments"]]
                == list(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()),
            "All twenty complete imported example contracts are required")
    require(APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]
            and _legacy.APPLICATION_ACCEPTED_MODULES == APPLICATION_ACCEPTED_MODULES[:34]
            and all(APPLICATION_ACCEPTED_KEYS[m] == key
                    for m, key in _legacy.APPLICATION_ACCEPTED_KEYS.items())
            and all(APPLICATION_ACCEPTED_SOURCE_BLOBS[m] == blob
                    for m, blob in _legacy.APPLICATION_ACCEPTED_SOURCE_BLOBS.items())
            and all(APPLICATION_ACCEPTED_IMPORTS[m] == names
                    for m, names in _legacy.APPLICATION_ACCEPTED_IMPORTS.items())
            and all(APPLICATION_OWNER_PINS[name] == blob
                    for name, blob in _legacy.APPLICATION_OWNER_PINS.items()),
            "Every historical34 source/key/import and21 owner must remain exact")
    for tag in PRODUCER_TAGS:
        require_producer_pins(tag)


def require_application_audit_contract(manifest, module, raw):
    require(module in APPLICATION_MODULES
            and manifest["audit_explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and manifest["audit_public_types"] == APPLICATION_PUBLIC_TYPES
            and manifest["audit_result_types"] == APPLICATION_RESULT_TYPES
            and manifest["source_audit_declarations"] == APPLICATION_SOURCE_AUDITS,
            "Unspecialized audit contract differs")
    text = raw.decode("utf-8")
    for endpoint in APPLICATION_ENDPOINTS[module]:
        public_type = APPLICATION_PUBLIC_TYPES[endpoint]
        require(text.count(public_type + " := by") == 1 and public_type.rstrip().endswith(APPLICATION_RESULT_TYPES[endpoint].rstrip()),
                "Complete original theorem header is absent or specialized: " + endpoint)
    require(declared_audits(module, raw) == APPLICATION_SOURCE_AUDITS[module],
            "Complete ordered source audit declarations differ")


def application_input_path(module, name):
    require(module in APPLICATION_ACCEPTED_MODULES
            and name in [source_path(module), *build_paths(module)],
            "Invalid selected original input path")
    return name


def observed_ledger_membership(ledger):
    require(isinstance(ledger, dict), "Original replay ledger is not an object")
    result = {}
    for module in APPLICATION_ACCEPTED_MODULES:
        present = module in ledger
        require(not present or ledger[module] == APPLICATION_ACCEPTED_KEYS[module],
                "Original genuine ledger conflicts with accepted key: " + module)
        result[module] = {"present": present, "accepted_key": APPLICATION_ACCEPTED_KEYS[module]}
    for module in APPLICATION_KNOWN_ABSENT_KEYS:
        require(module not in ledger, "A proved-absent key was inserted into the original ledger")
    return result


def validate_selected_inputs(bundles, results, parser):
    selected = {}
    for module in APPLICATION_ACCEPTED_MODULES:
        tag = APPLICATION_MODULE_DONORS[module]
        payload = bundles[tag]["payload"]
        authority = results[tag]["authorities"][module]
        require(authority == APPLICATION_ACCEPTANCE_AUTHORITIES[module],
                "Selected original accepted authority path differs: " + module)
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"], payload[object_stem(module) + ".trace"])
        require(git_blob(source) == APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == APPLICATION_ACCEPTED_IMPORTS[module]
                and key == APPLICATION_ACCEPTED_KEYS[module],
                "Selected accepted source/object/trace/import identity differs: " + module)
        original_report = parse_json(payload[authority["path"]], "Original accepted source report: " + module)
        require(original_report["status"] == "passed"
                and original_report["source_modules_sha256"][module] == sha(source)
                and original_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key,
                "Selected original report does not accept the exact source/object pair: " + module)
        selected[module] = {name: payload[name] for name in [source_path(module), *build_paths(module)]}
    for module in _legacy.APPLICATION_ACCEPTED_MODULES:
        for name, data in selected[module].items():
            require(data == bundles["centralone"]["payload"][name],
                    "Accepted current complete archive differs from selected historical bytes: " + name)
            check_record(data, bundles["centralone"]["binding"]["files"][name],
                         "Current complete archive selected member: " + name)
    for module in APPLICATION_SHARED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            left, right = bundles["uniform"]["payload"][name], bundles["history"]["payload"][name]
            require(left == right, "Original donors disagree on shared source/product: " + name)
            for tag, data in (("uniform", left), ("history", right), ("centralone", left)):
                check_record(data, bundles[tag]["binding"]["files"][name], "Shared original bound member: " + name)
    admitted = results["actual1359"]["admission"]
    for module in _admission.ADDITIONAL_MODULES:
        name = source_path(module)
        require(selected[module][name] == admitted["selected_sources"][name],
                "Current extra source differs from authenticated admission: " + module)
        for name in build_paths(module):
            require(selected[module][name] == admitted["selected_products"][name],
                    "Current extra product differs from authenticated admission: " + name)
    require(len(selected) == 38 and sum(len(row) - 1 for row in selected.values()) == 266,
            "Current38 accepted source/product selection is incomplete")
    return selected


def expected_manifest(restorer_blob, base_commit):
    return {
        "base_commit": base_commit,
        "targets": [{
            "module": m, "source_path": source_path(m), "source_git_blob": APPLICATION_BLOBS[m],
            "source_checkpoint_path": APPLICATION_PACKET + "/" + m.rsplit(".", 1)[1] + ".lean.txt",
            "imports": APPLICATION_IMPORTS[m], "endpoints": APPLICATION_ENDPOINTS[m],
        } for m in APPLICATION_MODULES],
        "registry_path": "lean/registry.d/" + APPLICATION_PROJECT + ".json",
        "registry_key": APPLICATION_PROJECT, "workflow_path": APPLICATION_WORKFLOW,
        "endpoints": list(APPLICATION_AUDITS),
        "imported_audit_inputs": list(APPLICATION_IMPORTED_AUDIT_INPUTS),
        "audit_explicit_argument_counts": dict(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "audit_public_types": dict(APPLICATION_PUBLIC_TYPES),
        "audit_result_types": dict(APPLICATION_RESULT_TYPES),
        "source_audit_declarations": dict(APPLICATION_SOURCE_AUDITS),
        "allowed_standard_imports": list(APPLICATION_STANDARD_IMPORTS),
        "fresh_module_dependencies": dict(APPLICATION_FRESH_DEPENDENCIES),
        "expected_fresh_modules": 13, "expected_fresh_replays": 13,
        "expected_audited_endpoints": 20, "expected_imported_project_modules": 29,
        "expected_restored_project_modules": 38,
        "expected_original_product_count": 266, "expected_installed_file_count": 267,
        "accepted_dependencies": dict(APPLICATION_ACCEPTED_KEYS),
        "imported_dependencies": dict(APPLICATION_IMPORTED_KEYS),
        "dependency_donors": dict(APPLICATION_MODULE_DONORS),
        "retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
        "acceptance_authorities": dict(APPLICATION_ACCEPTANCE_AUTHORITIES),
        "ownership_files": list(APPLICATION_OWNER_PINS),
        "ownership_file_blobs": dict(APPLICATION_OWNER_PINS),
        "ownership_file_donors": dict(APPLICATION_OWNER_DONORS),
        "support_file_blobs": dict(APPLICATION_SUPPORT_FILES),
        "authority_helper_blobs": {
            row["path"]: row["git_blob"] for row in APPLICATION_AUTHORITY_HELPERS.values()},
        "donors": [producer_metadata(tag) for tag in PRODUCER_TAGS],
        "live_ledger_donor": "centralone",
        "known_absent_accepted_ledger_keys": dict(APPLICATION_KNOWN_ABSENT_KEYS),
        "additional_ledger_membership": "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
        "provenance_only_modules": list(APPLICATION_PROVENANCE_ONLY_MODULES),
        "resource_limits": {"restore_wall_seconds": 300, "native_wall_seconds": 1800,
                            "native_cpu_seconds": 1800, "virtual_memory_kib": 8388608,
                            "imported_audit_wall_seconds": 900, "audit_file_wall_seconds": 60,
                            "lean_num_threads": 1},
        "restorer_source_git_blob": restorer_blob,
    }


def main(verified_context=None):
    require(isinstance(verified_context, dict)
            and verified_context.get("live_context_token") is _LIVE_CONTEXT_TOKEN,
            "Only the same live fully authenticated restoration context may install inputs")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == APPLICATION_PACKET, "Wrong fixed application packet")
    directories = {}
    for tag, argument in zip(PRODUCER_TAGS, [verified_context["directories"][tag] for tag in PRODUCER_TAGS]):
        original = Path(argument)
        require(not original.is_symlink(), "Original donor directory is a symlink: " + tag)
        directory = original.resolve(strict=True)
        require(directory.is_dir(), "Extracted original donor required: " + tag)
        directories[tag] = directory
    require(len(set(directories.values())) == 4, "Original donor views coincide")
    require(directories["uniform"] == directories["centralone"] / "original" / "uniform"
            and directories["history"] == directories["centralone"] / "original" / "history",
            "Old donor views must be the exact nested current original archive")
    receipt = Path(verified_context["receipt_path"]).absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-thirteen-post220-streamed-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS", "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "used_original_files": {tag: {} for tag in PRODUCER_TAGS},
    }
    write_receipt(receipt, state)
    try:
        require_application_target_pins()
        require(isinstance(state["carrier_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", state["carrier_commit"]),
                "Actual candidate identity is unavailable")
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "application candidate manifest")
        base = manifest["base_commit"]
        require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
                "Fresh application base remains unresolved")
        runner_raw = regular_bytes(packet, "restore_inputs.py")
        require(manifest == expected_manifest(git_blob(runner_raw), base),
                "Fixed application manifest/source/authority/scope differs")
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = base
        state["target_modules"] = list(APPLICATION_MODULES)
        state["requested_new_audits"] = list(APPLICATION_AUDITS)
        state["explicit_endpoint_argument_counts"] = dict(APPLICATION_EXPLICIT_ARGUMENT_COUNTS)
        state["complete_source_public_types"] = dict(APPLICATION_PUBLIC_TYPES)
        state["public_result_types"] = dict(APPLICATION_RESULT_TYPES)
        # All original validators have already run in this same invocation.
        # A receipt or status flag is never accepted as an installation authority.
        authorities, parser = verified_context["authorities"], verified_context["parser"]
        bundles, results = verified_context["bundles"], verified_context["results"]
        selected = verified_context["selected_old"]
        require(set(bundles) == set(results) == set(PRODUCER_TAGS)
                and set(selected) == set(APPLICATION_ACCEPTED_MODULES),
                "Live authenticated input scope differs")
        state["used_original_files"] = copy.deepcopy(verified_context["used_original_files"])
        require(set(state["used_original_files"]) == set(PRODUCER_TAGS),
                "Live original read coverage is absent")
        for tag in PRODUCER_TAGS:
            require(isinstance(bundles[tag]["payload"]["artifact-bindings.json"], bytes)
                    and all(isinstance(raw, bytes) for raw in selected[next(iter(selected))].values()),
                    "Serialized or mismatched donor context cannot restore inputs")
        original_ledger_raw = bundles["centralone"]["payload"][LEDGER]
        original_ledger = results["centralone"]["ledger"]
        membership = observed_ledger_membership(original_ledger)
        absent = [m for m in APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]
        require(all(m not in original_ledger for m in APPLICATION_MODULES),
                "A fresh application replay key already exists in the genuine original ledger")
        protected = {name: regular_bytes(root, name) for name in CONTROLS}
        for tag in PRODUCER_TAGS:
            for name in CONTROLS:
                require(protected[name] == bundles[tag]["payload"][name],
                        "Original/current canonical controls differ: " + tag + "/" + name)
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        for module in APPLICATION_ACCEPTED_MODULES:
            name = source_path(module)
            data = selected[module][name]
            require(regular_bytes(root, name) == data,
                    "Checkout does not contain the exact accepted source: " + module)
            protected[name] = data
        for name, pin in APPLICATION_OWNER_PINS.items():
            data = bundles[APPLICATION_OWNER_DONORS[name]]["payload"][name]
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Original ownership/custody source differs: " + name)
            protected[name] = data
        for name, pin in APPLICATION_SUPPORT_FILES.items():
            data = bundles["uniform"]["payload"][name]
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Unchanged original growth authority helper differs: " + name)
            protected[name] = data
        for row in APPLICATION_AUTHORITY_HELPERS.values():
            data = regular_bytes(root, row["path"])
            require(git_blob(data) == row["git_blob"], "Original authority helper changed")
            protected[row["path"]] = data
        for target in manifest["targets"]:
            module = target["module"]
            data = regular_bytes(root, target["source_path"])
            require(git_blob(data) == APPLICATION_BLOBS[module]
                    and regular_bytes(root, target["source_checkpoint_path"]) == data
                    and parser.imports(data.decode()) == APPLICATION_IMPORTS[module]
                    and declared_audits(module, data) == APPLICATION_SOURCE_AUDITS[module],
                    "Fresh application source/import/full-endpoint binding differs")
            require_application_audit_contract(manifest, module, data)
            protected[target["source_path"]] = data
            protected[target["source_checkpoint_path"]] = data
        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "Fresh application registry")
        require(list(registry) == [APPLICATION_PROJECT], "Unexpected fresh registry owner")
        entry = registry[APPLICATION_PROJECT]
        require(entry["roots"] == entry["modules"] == APPLICATION_MODULES
                and entry["endpoints"] == APPLICATION_AUDITS
                and entry["endpoint_modules"] == {
                    e: m for m in APPLICATION_MODULES for e in APPLICATION_ENDPOINTS[m]},
                "Fresh registry source/endpoint ownership differs")
        protected[registry_name] = registry_raw
        protected[APPLICATION_WORKFLOW] = regular_bytes(root, APPLICATION_WORKFLOW)
        present_agents, absent_agents = authorities["uniform"].agent_snapshots(
            root, list(protected))
        protected.update(present_agents)
        target_products = [name for m in APPLICATION_MODULES for name in build_paths(m)]
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target product already exists: " + name)
        install = {name: selected[m][name] for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(install) == 266, "Wrong original266-product scope")
        install[LEDGER] = original_ledger_raw
        require(len(install) == 267, "Wrong original267-file plan")
        for name, data in install.items():
            destination = safe_path(root, name)
            if destination.exists():
                require(destination.is_file() and regular_bytes(root, name) == data,
                        "Different preexisting original destination: " + name)
        state["accepted_module_keys"] = dict(APPLICATION_ACCEPTED_KEYS)
        state["imported_module_keys"] = dict(APPLICATION_IMPORTED_KEYS)
        state["retained_not_imported_modules"] = list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES)
        state["dependency_donors"] = dict(APPLICATION_MODULE_DONORS)
        state["acceptance_authorities"] = dict(APPLICATION_ACCEPTANCE_AUTHORITIES)
        state["producers"] = {tag: producer_receipt(tag) for tag in PRODUCER_TAGS}
        state["original_producer_histories"] = {
            tag: results[tag]["history"] for tag in PRODUCER_TAGS}
        state["original_bindings"] = {
            tag: record(bundles[tag]["payload"]["artifact-bindings.json"]) for tag in PRODUCER_TAGS}
        state["original_raw_receipts"] = {
            tag: {name: record(bundles[tag]["payload"][name])
                  for name in PRODUCERS[tag]["raw_receipt_pins"]} for tag in PRODUCER_TAGS}
        state["authority_helpers"] = {
            tag: {"path": row["path"], "git_blob": row["git_blob"],
                  **record(regular_bytes(root, row["path"]))}
            for tag, row in APPLICATION_AUTHORITY_HELPERS.items()}
        state["dependency_original_files"] = {
            m: {name: application_input_path(m, name) for name in [source_path(m), *build_paths(m)]}
            for m in APPLICATION_ACCEPTED_MODULES}
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "centralone", "path": LEDGER, **record(original_ledger_raw), "entries_synthesized": 0}
        state["known_absent_accepted_ledger_keys"] = dict(APPLICATION_KNOWN_ABSENT_KEYS)
        state["observed_ledger_membership"] = membership
        state["absent_accepted_ledger_keys"] = absent
        state["separately_accepted_keys_absent_from_live_ledger"] = {
            m: APPLICATION_ACCEPTED_KEYS[m] for m in absent}
        state["shared_original_source_product_sets"] = {
            m: {"donors": list(APPLICATION_SHARED_DONOR_TAGS), "files": {
                name: record(bundles["uniform"]["payload"][name])
                for name in [source_path(m), *build_paths(m)]}}
            for m in APPLICATION_SHARED_MODULES}
        state["preserved_original_ledgers"] = {
            tag: {"path": LEDGER, **record(bundles[tag]["payload"][LEDGER]),
                  "installed_live": tag == "centralone"}
            for tag in PRODUCER_TAGS}
        state["foundation_entry_present_in_original_ledger"] = FOUNDATION in original_ledger
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(APPLICATION_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "One exact accepted central-one archive retains the complete uniform and history originals, "
            "including original518620 compilation and prior2 replay keys plus original518675 new2 "
            "FIRST replays and all4 full23/17/26/13 audits. One additional actual1359 archive is "
            "authenticated completely: original2/2/5 and nested generic4/4/8 remain separate, "
            "with1976 payloads plus binding, selected4 sources/28 products/two owners. "
            "Only the genuine6535-byte central-one ledger is installed. Original5937/3888 and "
            "archived actual1359 6517 ledgers remain separate; no entries are synthesized or merged. "
            "This extracted-directory reader does not claim to rehash unavailable ZIP bytes.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Original installed bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(), "Intake created an instruction file: " + name)
        require(regular_bytes(root, LEDGER) == original_ledger_raw
                and parse_json(regular_bytes(root, LEDGER), "Installed genuine ledger") == original_ledger,
                "Original live ledger bytes changed or were supplemented")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(state["installed_dependency_fingerprints"]) == 266,
                "Wrong original266-product fingerprint coverage")
        state["status"] = APPLICATION_SUCCESS
        write_receipt(receipt, state)
        verified_context["current_intake"] = state
        verified_context["current_intake_raw"] = regular_bytes(receipt.parent, receipt.name)
        print(json.dumps({
            "status": APPLICATION_SUCCESS, "receipt": str(receipt), "target_modules": APPLICATION_MODULES,
            "accepted_dependency_modules": 38, "imported_dependency_modules": 29,
            "installed_build_products": 266, "installed_original_files": 267,
            "ownership_files": 23, "registry_files": 23,
            "original_producer_modules": {"uniform": 2, "history": 2, "centralone": 4, "actual1359": 2},
            "original_producer_audits": {"uniform": 2, "history": 2, "centralone": 4, "actual1359": 5},
            "known_absent_keys": len(APPLICATION_KNOWN_ABSENT_KEYS),
            "observed_absent_selected_keys": len(absent),
            "live_ledger_donor": "centralone",
            "fresh_modules_pending": 13, "fresh_first_replays_pending": 13, "fresh_audits_pending": 20,
            "compiler_invocations": 0, "lake_build_invocations": 0, "kernel_replay_invocations": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
