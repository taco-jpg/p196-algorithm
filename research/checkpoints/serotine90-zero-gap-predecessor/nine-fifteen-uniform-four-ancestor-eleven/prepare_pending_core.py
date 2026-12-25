#!/usr/bin/env python3
"""Authenticate the failed Budget02 original, stage its accepted bc77 donor,
then admit only the seven compiled core products for their first official replay.

Usage:
  prepare_pending_core.py prepare PENDING_DONOR BC77_STAGE PREPARE_RECEIPT
  prepare_pending_core.py admit PENDING_DONOR PREPARE_RECEIPT INTAKE_RECEIPT ADMIT_RECEIPT

This helper performs no compiler, kernel replay, audit, network, source or
ledger write. The ordinary reviewed intake runs between prepare and admit.
The final reviewed checker must still require both FIRST replays, both full
23/26 audits, and unchanged bytes/stat for all seven admitted core products.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys

sys.dont_write_bytecode = True
ROOT = Path.cwd().resolve(strict=True)
PACKET = Path(__file__).resolve(strict=True).parent
TMP = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
AUTHORITY_GIT = "334519f1f7d59aa3a6d62e01468044d39176100d"
authority_path = PACKET / "pending_original_authority.py"
if authority_path.is_symlink() or not authority_path.is_file():
    raise RuntimeError("Pinned original authority file is unavailable")
authority_raw = authority_path.read_bytes()
authority_git = hashlib.sha1(
    b"blob " + str(len(authority_raw)).encode() + b"\0" + authority_raw).hexdigest()
if authority_git != AUTHORITY_GIT:
    raise RuntimeError("Pinned original authority identity differs")
spec = importlib.util.spec_from_file_location(
    "pending_uniform_original_authority", authority_path)
if spec is None or spec.loader is None:
    raise RuntimeError("Pinned original authority cannot be imported")
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)

RUNTIME = "serotine90-nine-fifteen-uniform-four-ancestor-eleven"
CORE_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven"
BRIDGE_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven"
CORE_SOURCE = "842e06c07f5cc7ab421318c9d1d9e0e19f90a07f"
FAILED_BRIDGE_SOURCE = "16ec05dbc4dd7bb1ca5d87f35ae468eb84a17693"
REPAIRED_BRIDGE_SOURCE = "754e448f22b261eb984f7fae7e93ad15d84a8da3"
ORIGINAL = {
    "source_commit": "0376b9351265062e344cc529da37c08290dccf77",
    "source_tree": "318a71502b5c696b2427ac1df376c1d2045ea3b5",
    "base_commit": "4a23c375bd6163597fc88912482e693204268bec",
    "run_id": 51841571765, "job_id": 160273335663, "run_attempt": 1,
    "artifact_id": 17869789714,
    "artifact_name": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-evidence-51841571765-1",
    "zip_bytes": 140459510,
    "zip_sha256": "f31dd913e74eea92f4c899aaf375214d08430db63fc485d51347130e8bcd406a",
}
BINDING_PIN = (553061, "26b26026b83cfe624ba25af05e979c5b8a737373c7a85aa91d96b087cbfa68a1")
BINDING_GIT = "e0c42a7ba3747c20e09818dd9f3b8fc7bf0b4f15"
REPORT_PIN = (825699, "3b8d7bc5c2d4751e45fb5e2406505df21cd1154b9cb31e6946ca99451e4ca061")
REPORT_GIT = "2f809c591173c7c71df10c4e0da29ed292d2e67f"
LEDGER_PIN = (5645, "771b97d1d652bc004afa2098cec202f45ff30639b60a340bb7783736416b15de")
BC77_PREFIX = "original/bc77/"
BINDING_COUNT = 1729
PREPARED = "EXACT_ORIGINAL_PENDING_CORE_BC77_DONOR_READY"
ADMITTED = "EXACT_ORIGINAL_PENDING_CORE_SEVEN_ADMITTED"
SCHEMA = "serotine90-original-pending-uniform-core-v1"
FAILED_FILE_PINS = {
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/restore_inputs.py": "334519f1f7d59aa3a6d62e01468044d39176100d",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/candidate-inputs.json": "e619a3c08c3ac503a3180376b4360b72e419bef0",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/preflight.py": "60d042fee84ced059ead5fead489d4e75aadc8e8",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/check_result.py": "8eee04a405a87279a2bd4acc1dcc7b375eabd5e2",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/collect_evidence.py": "d941d409bdb3b8bd20c5d72ea83f6f5693b703c9",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/workflow.yml": "8ccde8c06c8834d60b609684c868e244bec0ff07",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/registry.json": "2c905e698f7c5355d2ed6a0cbd35f01c8e2985e7",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformFourAncestorEleven.lean": "842e06c07f5cc7ab421318c9d1d9e0e19f90a07f",
    "lean/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenUniformAncestryEleven.lean": "16ec05dbc4dd7bb1ca5d87f35ae468eb84a17693",
    ".github/workflows/research-serotine90-nine-fifteen-uniform-four-ancestor-eleven.yml": "8ccde8c06c8834d60b609684c868e244bec0ff07",
    "lean/registry.d/Actual196ZeroGapNineFifteenUniformFourAncestorEleven.json": "2c905e698f7c5355d2ed6a0cbd35f01c8e2985e7"
}
CORE_PRODUCTS = t.build_paths(CORE_MODULE)
BRIDGE_PRODUCTS = t.build_paths(BRIDGE_MODULE)
ALL_FRESH_PRODUCTS = CORE_PRODUCTS + BRIDGE_PRODUCTS
FAILED_MISSING = set(BRIDGE_PRODUCTS) - {t.object_stem(BRIDGE_MODULE) + ".ilean"}
FAILED_MISSING.add(RUNTIME + "-acceptance.json")


def fixed_tmp_path(argument, suffix, exists):
    path = Path(argument).absolute()
    expected = TMP / (RUNTIME + suffix)
    t.require(path == expected and not path.is_symlink(), "Wrong runtime path: " + suffix)
    t.require(path.exists() == exists, "Unexpected runtime path presence: " + suffix)
    if exists:
        t.require(path.is_dir() if suffix in ("-pending-original", "-donor") else path.is_file(),
                  "Wrong runtime path type: " + suffix)
    return path


def normalized_member(name):
    t.require(isinstance(name, str) and name != "" and "\\" not in name
              and "\0" not in name and not Path(name).is_absolute()
              and Path(name).as_posix() == name
              and all(part not in ("", ".", "..") for part in name.split("/")),
              "Noncanonical original member path")
    return name


def directory_members(directory):
    names = set()
    seen_directories = set()
    for current, directories, files in os.walk(directory, followlinks=False):
        for name in directories + files:
            path = Path(current) / name
            t.require(not path.is_symlink(), "Symlink in original donor")
            mode = path.lstat().st_mode
            t.require(stat.S_ISDIR(mode) or stat.S_ISREG(mode),
                      "Nonregular original donor member")
            if stat.S_ISDIR(mode):
                seen_directories.add(path.relative_to(directory).as_posix())
        for name in files:
            relative = (Path(current) / name).relative_to(directory).as_posix()
            normalized_member(relative)
            names.add(relative)
    expected_directories = {
        parent.as_posix() for name in names for parent in Path(name).parents
        if parent.as_posix() != "."
    }
    t.require(seen_directories == expected_directories,
              "Unbound or empty extra original directory")
    return names


def current_context():
    t.require(PACKET.relative_to(ROOT).as_posix() == t.UNIFORM_PACKET
              and RUNTIME == t.UNIFORM_RUNTIME, "Wrong pending-core packet")
    t.require_bc77_producer_pins()
    t.require_uniform_target_pins()
    t.require(isinstance(REPAIRED_BRIDGE_SOURCE, str)
              and re.fullmatch(r"[0-9a-f]{40}", REPAIRED_BRIDGE_SOURCE) is not None
              and REPAIRED_BRIDGE_SOURCE != FAILED_BRIDGE_SOURCE,
              "The independently reviewed repaired bridge source is not bound")
    carrier = os.environ.get("GITHUB_SHA")
    t.require(isinstance(carrier, str) and re.fullmatch(r"[0-9a-f]{40}", carrier),
              "Current candidate identity is missing")
    raw = t.regular_bytes(PACKET, "candidate-inputs.json")
    manifest = t.parse_json(raw, "Current candidate manifest")
    t.require(isinstance(manifest["base_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
              and manifest["restorer_source_git_blob"] ==
                  t.git_blob(t.regular_bytes(PACKET, "restore_inputs.py")),
              "Current manifest base or restorer self-pin differs")
    t.require(manifest["registry_key"] == t.UNIFORM_PROJECT
              and manifest["registry_path"] == "lean/registry.d/" + t.UNIFORM_PROJECT + ".json"
              and manifest["workflow_path"] == t.UNIFORM_WORKFLOW
              and manifest["endpoints"] == t.UNIFORM_AUDITS
              and manifest["accepted_dependencies"] == t.UNIFORM_ACCEPTED_KEYS
              and manifest["imported_dependencies"] == t.UNIFORM_IMPORTED_KEYS
              and manifest["ownership_file_blobs"] == t.UNIFORM_OWNER_PINS
              and manifest["donors"] == [t.bc77_producer_metadata()]
              and manifest["live_ledger_donor"] == "bc77",
              "Current original authority or fresh audit scope differs")
    for key, value in (("expected_fresh_modules", 2), ("expected_fresh_replays", 2),
                       ("expected_audited_endpoints", 2),
                       ("expected_imported_project_modules", 5),
                       ("expected_restored_project_modules", 13)):
        t.require(manifest[key] == value, "Current scope differs: " + key)
    t.require([row["module"] for row in manifest["targets"]] == [CORE_MODULE, BRIDGE_MODULE],
              "Current target order differs")
    expected_sources = {CORE_MODULE: CORE_SOURCE, BRIDGE_MODULE: REPAIRED_BRIDGE_SOURCE}
    for row in manifest["targets"]:
        module = row["module"]
        t.require(row == {
            "module": module, "source_path": t.source_path(module),
            "source_git_blob": expected_sources[module],
            "source_checkpoint_path": t.UNIFORM_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
            "imports": t.UNIFORM_IMPORTS[module], "endpoints": t.UNIFORM_ENDPOINTS[module],
        }, "Current target declaration differs: " + module)
        source = t.regular_bytes(ROOT, row["source_path"])
        t.require(t.git_blob(source) == expected_sources[module]
                  and t.regular_bytes(ROOT, row["source_checkpoint_path"]) == source,
                  "Current source/checkpoint differs: " + module)
        t.require_uniform_audit_contract(manifest, module, source)
    return manifest, raw, {
        "carrier_commit": carrier, "candidate_base_commit": manifest["base_commit"],
        "candidate_manifest": t.record(raw),
        "helper_git_blob": t.git_blob(Path(__file__).read_bytes()),
        "authority_git_blob": AUTHORITY_GIT,
        "current_source_git_blobs": expected_sources,
    }

def authenticate_original(donor, state):
    raw_binding = t.regular_bytes(donor, "artifact-bindings.json")
    t.check_pin(raw_binding, BINDING_PIN, "Original failed binding")
    t.require(t.git_blob(raw_binding) == BINDING_GIT, "Original binding Git identity differs")
    binding = t.parse_json(raw_binding, "Original failed binding")
    t.require(binding["source_commit"] == ORIGINAL["source_commit"]
              and str(binding["run_id"]) == str(ORIGINAL["run_id"])
              and str(binding["run_attempt"]) == str(ORIGINAL["run_attempt"])
              and isinstance(binding["files"], dict)
              and len(binding["files"]) == BINDING_COUNT
              and len(binding["missing"]) == 7
              and set(binding["missing"]) == FAILED_MISSING,
              "Wrong original failed producer or missing-product scope")
    state["used_original_files"]["artifact-bindings.json"] = t.record(raw_binding)
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        normalized_member(name)
        t.require(name != "artifact-bindings.json" and name not in FAILED_MISSING,
                  "Self-reference or failed member in original binding")
        data = t.regular_bytes(donor, name)
        t.check_record(data, identity, "Original bound member: " + name)
        payload[name] = data
        state["used_original_files"][name] = t.record(data)
    t.require(directory_members(donor) == set(payload),
              "Unbound or missing original donor files")
    for name, pin in FAILED_FILE_PINS.items():
        t.require(name in payload and t.git_blob(payload[name]) == pin,
                  "Original source/controller binding differs: " + name)

    manifest_raw = payload[t.UNIFORM_PACKET + "/candidate-inputs.json"]
    manifest = t.parse_json(manifest_raw, "Original failed manifest")
    t.require(manifest["base_commit"] == ORIGINAL["base_commit"]
              and manifest["restorer_source_git_blob"] == AUTHORITY_GIT
              and manifest["accepted_dependencies"] == t.UNIFORM_ACCEPTED_KEYS
              and manifest["imported_dependencies"] == t.UNIFORM_IMPORTED_KEYS
              and manifest["donors"] == [t.bc77_producer_metadata()]
              and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 2
              and manifest["expected_audited_endpoints"] == 2
              and manifest["expected_imported_project_modules"] == 5
              and manifest["expected_restored_project_modules"] == 13
              and manifest["endpoints"] == t.UNIFORM_AUDITS,
              "Original failed manifest authority differs")
    t.require(manifest["targets"] == [{
        "module": module, "source_path": t.source_path(module),
        "source_git_blob": source,
        "source_checkpoint_path": t.UNIFORM_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
        "imports": t.UNIFORM_IMPORTS[module], "endpoints": t.UNIFORM_ENDPOINTS[module],
    } for module, source in ((CORE_MODULE, CORE_SOURCE), (BRIDGE_MODULE, FAILED_BRIDGE_SOURCE))],
              "Original failed target records differ")
    for row in manifest["targets"]:
        source = payload[row["source_path"]]
        t.require(t.git_blob(source) == row["source_git_blob"]
                  and payload[row["source_checkpoint_path"]] == source,
                  "Original source/checkpoint differs")
        t.require_uniform_audit_contract(manifest, row["module"], source)
    t.require(payload["lean/lean-toolchain"].decode().strip() == t.TOOLCHAIN,
              "Original toolchain differs")
    for name, identity in t.CONTROL_PINS.items():
        t.require(t.sha(payload[name]) == identity,
                  "Original canonical control differs: " + name)

    report_raw = payload[RUNTIME + "-verification.json"]
    t.check_pin(report_raw, REPORT_PIN, "Original failed report")
    t.require(t.git_blob(report_raw) == REPORT_GIT, "Original report Git identity differs")
    report = t.parse_json(report_raw, "Original failed report")
    t.require(report["schema"] == 1 and report["status"] == "failed"
              and report["source_commit"] == ORIGINAL["source_commit"]
              and report["mode"] == "changed" and report["base"] == ORIGINAL["base_commit"]
              and report["toolchain"] == t.TOOLCHAIN
              and report["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
              and report["verification_support_sha256"]["lean_source.py"]
                  == t.CONTROL_PINS["tools/lean_source.py"]
              and set(report["phases"]) == {"rules", "build"}
              and report["phases"]["rules"]["status"] == "passed"
              and report["phases"]["build"]["status"] == "failed"
              and report["phases"]["build"]["returncode"] == 1
              and report["requested_build_modules"] == sorted([CORE_MODULE, BRIDGE_MODULE])
              and report["requested_audit_projects"] == [t.UNIFORM_PROJECT]
              and "endpoint_audits" not in report,
              "Original failure must precede official replay and audit")
    diagnostic = report["phases"]["build"]["diagnostic_tail"]
    t.require(isinstance(diagnostic, str)
              and "Built " + CORE_MODULE in diagnostic
              and "ZeroGapNineFifteenUniformAncestryEleven.lean:77:43:" in diagnostic
              and "unknown identifier 'W'" in diagnostic,
              "Original failed report lacks the recorded build result")
    for module, source in ((CORE_MODULE, CORE_SOURCE), (BRIDGE_MODULE, FAILED_BRIDGE_SOURCE)):
        t.require(report["source_modules_sha256"][module] == t.sha(payload[t.source_path(module)]),
                  "Original report source identity differs: " + module)
    t.require(RUNTIME + "-acceptance.json" not in payload,
              "Original failed producer unexpectedly has acceptance")

    nested_raw = payload[BC77_PREFIX + "artifact-bindings.json"]
    metadata = t.bc77_producer_metadata()
    t.check_record(nested_raw, metadata["binding_pin"], "Original nested bc77 binding")
    nested_binding = t.parse_json(nested_raw, "Original nested bc77 binding")
    t.require(nested_binding["source_commit"] == metadata["source_commit"]
              and str(nested_binding["run_id"]) == str(metadata["run_id"])
              and str(nested_binding["run_attempt"]) == str(metadata["run_attempt"])
              and nested_binding["missing"] == []
              and isinstance(nested_binding["files"], dict)
              and len(nested_binding["files"]) == metadata["binding_count"] == 1511,
              "Nested original bc77 scope differs")
    nested = {"artifact-bindings.json": nested_raw}
    for name, identity in nested_binding["files"].items():
        normalized_member(name)
        t.require(name != "artifact-bindings.json" and BC77_PREFIX + name in payload,
                  "Nested original bc77 member is absent")
        data = payload[BC77_PREFIX + name]
        t.check_record(data, identity, "Nested bound bc77 member: " + name)
        nested[name] = data
    t.require({name for name in payload if name.startswith(BC77_PREFIX)}
              == {BC77_PREFIX + name for name in nested},
              "Nested original bc77 has extra or missing files")
    for name, field in ((t.UNIFORM_BC77_PRODUCER["report"], "report_pin"),
                        (t.UNIFORM_BC77_PRODUCER["acceptance"], "acceptance_pin"),
                        (t.LEDGER, "ledger_pin")):
        t.check_record(nested[name], metadata[field], "Original bc77 raw receipt: " + name)
    for name, pin in t.UNIFORM_BC77_PRODUCER["fixed_files"].items():
        t.require(t.git_blob(nested[name]) == pin, "Original bc77 wrapper differs: " + name)

    ledger_raw = payload[t.LEDGER]
    t.check_pin(ledger_raw, LEDGER_PIN, "Original genuine live ledger")
    t.require(ledger_raw == nested[t.LEDGER], "Failed run changed the genuine bc77 ledger")
    ledger = t.parse_json(ledger_raw, "Original genuine live ledger")
    t.require(t.FOUNDATION not in ledger
              and all(module not in ledger for module in (CORE_MODULE, BRIDGE_MODULE)),
              "A fresh key or synthetic Foundation entry already exists")
    for module, key in t.UNIFORM_ACCEPTED_KEYS.items():
        if module != t.FOUNDATION:
            t.require(ledger.get(module) == key, "Original accepted key differs: " + module)

    old_intake = t.parse_json(payload[RUNTIME + "-intake.json"], "Original failed-run intake")
    old_names = {name for module in t.UNIFORM_ACCEPTED_MODULES for name in t.build_paths(module)}
    t.require(old_intake["status"] == t.UNIFORM_SUCCESS
              and old_intake["carrier_commit"] == ORIGINAL["source_commit"]
              and old_intake["candidate_base_commit"] == ORIGINAL["base_commit"]
              and old_intake["candidate_manifest"] == t.record(manifest_raw)
              and old_intake["producer"] == t.bc77_producer_receipt()
              and old_intake["accepted_module_keys"] == t.UNIFORM_ACCEPTED_KEYS
              and old_intake["imported_module_keys"] == t.UNIFORM_IMPORTED_KEYS
              and old_intake["target_modules"] == [CORE_MODULE, BRIDGE_MODULE]
              and old_intake["requested_new_audits"] == t.UNIFORM_AUDITS
              and old_intake["target_ledger_entry_absent"] is True
              and set(old_intake["target_products_absent"]) == set(ALL_FRESH_PRODUCTS)
              and len(old_intake["target_products_absent"]) == 14
              and set(old_intake["installed_original_files"]) == old_names | {t.LEDGER}
              and len(old_names) == 91,
              "Original successful restoration receipt differs")
    t.require(old_intake["used_original_files"] ==
              {name: t.record(data) for name, data in nested.items()},
              "Original failed-run receipt lost complete bc77 custody")
    for name in old_names | {t.LEDGER}:
        t.check_record(nested[name], old_intake["installed_original_files"][name],
                       "Original restored input identity: " + name)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        t.require(old_intake[counter] == 0, "Original restoration performed an unauthorized action")
    t.require(all(name in payload for name in CORE_PRODUCTS)
              and all(name not in payload for name in FAILED_MISSING),
              "Original seven-core/failed-bridge product scope differs")
    state.update({
        "original_binding": t.record(raw_binding),
        "original_failure_report": t.record(report_raw),
        "original_live_ledger": t.record(ledger_raw),
        "nested_original_binding": t.record(nested_raw),
        "nested_original_producer": t.bc77_producer_metadata(),
        "original_pending_product_identities": {
            name: t.record(payload[name]) for name in CORE_PRODUCTS},
        "original_source_git_blobs": {CORE_MODULE: CORE_SOURCE, BRIDGE_MODULE: FAILED_BRIDGE_SOURCE},
    })
    return payload, nested, old_intake, ledger_raw


def prepare(donor, stage, output, state):
    manifest, manifest_raw, context = current_context()
    state.update(context)
    ledger_path = t.safe_path(ROOT, t.LEDGER)
    before_ledger = t.regular_bytes(ROOT, t.LEDGER) if ledger_path.exists() else None
    payload, nested, old_intake, ledger_raw = authenticate_original(donor, state)
    state["status"] = "ALL_ORIGINAL_MEMBERS_AUTHENTICATED"
    state["staged_donor_directory"] = str(stage)
    state["staged_original_files"] = {}
    t.write_receipt(output, state)
    stage.mkdir()
    for name, data in nested.items():
        t.install_exact(stage, name, data)
        state["staged_original_files"][name] = t.record(data)
    t.require(directory_members(stage) == set(nested), "Staged original donor coverage differs")
    after_ledger = t.regular_bytes(ROOT, t.LEDGER) if ledger_path.exists() else None
    t.require(after_ledger == before_ledger, "Prepare changed the live ledger")
    t.require(current_context()[2] == context, "Current protected context changed during prepare")
    state["pending_first_replay_key"] = None
    state["staged_original_member_count"] = len(nested)
    state["authenticated_original_member_count"] = len(payload)
    state["status"] = PREPARED

def admit(donor, prepare_path, intake_path, output, state):
    manifest, manifest_raw, context = current_context()
    state.update(context)
    prepare_raw = t.regular_bytes(TMP, prepare_path.name)
    before = t.parse_json(prepare_raw, "Completed pending donor preparation")
    t.require(before["schema"] == SCHEMA and before["mode"] == "prepare"
              and before["status"] == PREPARED
              and before["original_producer"] == ORIGINAL
              and before["original_donor_directory"] == str(donor)
              and before["staged_donor_directory"] == str(TMP / (RUNTIME + "-donor")),
              "Original donor preparation did not complete")
    for key, value in context.items():
        t.require(before[key] == value, "Prepared current context differs: " + key)

    raw_binding = t.regular_bytes(donor, "artifact-bindings.json")
    t.check_pin(raw_binding, BINDING_PIN, "Prepared original binding")
    t.require(t.git_blob(raw_binding) == BINDING_GIT, "Prepared original binding Git differs")
    binding = t.parse_json(raw_binding, "Prepared original binding")
    t.require(binding["source_commit"] == ORIGINAL["source_commit"]
              and str(binding["run_id"]) == str(ORIGINAL["run_id"])
              and str(binding["run_attempt"]) == str(ORIGINAL["run_attempt"])
              and isinstance(binding["files"], dict) and len(binding["files"]) == BINDING_COUNT
              and len(binding["missing"]) == 7 and set(binding["missing"]) == FAILED_MISSING
              and before["used_original_files"] ==
                  {**binding["files"], "artifact-bindings.json": t.record(raw_binding)}
              and before["authenticated_original_member_count"] == BINDING_COUNT + 1
              and before["staged_original_member_count"] == 1512,
              "Prepared complete binding or consumed-file record differs")
    state["used_original_files"]["artifact-bindings.json"] = t.record(raw_binding)

    def read_original(name):
        normalized_member(name)
        t.require(name in binding["files"] and name not in FAILED_MISSING,
                  "Unbound original admission member: " + name)
        data = t.regular_bytes(donor, name)
        t.check_record(data, binding["files"][name], "Original admission member: " + name)
        state["used_original_files"][name] = t.record(data)
        return data

    source = read_original(t.source_path(CORE_MODULE))
    t.require(t.git_blob(source) == CORE_SOURCE
              and source == t.regular_bytes(ROOT, t.source_path(CORE_MODULE)),
              "Pending compiled core source differs")
    ledger_raw = read_original(t.LEDGER)
    t.check_pin(ledger_raw, LEDGER_PIN, "Genuine admission ledger")
    old_intake = t.parse_json(read_original(RUNTIME + "-intake.json"), "Original failed-run intake")
    original_products = {name: read_original(name) for name in CORE_PRODUCTS}
    identities = {name: t.record(data) for name, data in original_products.items()}
    t.require(identities == before["original_pending_product_identities"]
              and before["original_binding"] == t.record(raw_binding)
              and before["original_live_ledger"] == t.record(ledger_raw),
              "Prepared original core or ledger identities changed")
    t.require(before["staged_original_files"] == {
        name[len(BC77_PREFIX):]: identity for name, identity in binding["files"].items()
        if name.startswith(BC77_PREFIX)},
              "Prepared staged bc77 file identities differ")
    intake_raw = t.regular_bytes(TMP, intake_path.name)
    intake = t.parse_json(intake_raw, "Completed accepted-import intake")
    t.require(intake["status"] == t.UNIFORM_SUCCESS
              and intake["carrier_commit"] == context["carrier_commit"]
              and intake["candidate_base_commit"] == manifest["base_commit"]
              and intake["candidate_manifest"] == t.record(manifest_raw)
              and intake["target_modules"] == [CORE_MODULE, BRIDGE_MODULE]
              and intake["requested_new_audits"] == t.UNIFORM_AUDITS
              and intake["target_ledger_entry_absent"] is True
              and set(intake["target_products_absent"]) == set(ALL_FRESH_PRODUCTS)
              and len(intake["target_products_absent"]) == 14,
              "The ordinary intake must first validate all fourteen fresh paths absent")
    equal_fields = (
        "producer", "accepted_module_keys", "imported_module_keys", "dependency_donors",
        "acceptance_authorities", "dependency_original_files", "original_bindings",
        "used_original_files", "installed_original_files", "validated_install_plan",
        "live_ledger", "foundation_entry_present_in_original_ledger",
        "absent_accepted_ledger_keys", "provenance_only_modules",
        "original_nine15_control_producer", "original_zero_control_producer",
        "original_exit_producer", "original_sixth_producer",
        "original_continuation_producer", "original_profiles_producer",
        "original_ng_history_producer", "original_control_producer",
        "original_growth_producer", "original_neighbour_producer",
        "original_early_acceptance_authorities", "original_foundation_authority",
    )
    for key in equal_fields:
        t.require(intake[key] == old_intake[key], "Accepted original authority changed: " + key)
    t.require(intake["producer"] == t.bc77_producer_receipt()
              and intake["accepted_module_keys"] == t.UNIFORM_ACCEPTED_KEYS
              and intake["imported_module_keys"] == t.UNIFORM_IMPORTED_KEYS
              and intake["used_original_files"] == before["staged_original_files"],
              "The ordinary intake did not consume the exact staged original bc77 donor")
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        t.require(intake[counter] == 0, "Ordinary intake performed an unauthorized action")
    old_names = {name for module in t.UNIFORM_ACCEPTED_MODULES for name in t.build_paths(module)}
    t.require(len(old_names) == 91
              and set(intake["installed_original_files"]) == old_names | {t.LEDGER}
              and len(intake["installed_original_files"]) == 92
              and set(intake["installed_dependency_fingerprints"]) == old_names,
              "Ordinary intake has incomplete thirteen-module custody")

    def check_accepted_inputs():
        for name in old_names:
            t.require(t.installed_file_fingerprint(ROOT, name)
                      == intake["installed_dependency_fingerprints"][name],
                      "Accepted original product bytes/stat changed: " + name)
        for name, identity in intake["protected_checkout_files"].items():
            t.check_record(t.regular_bytes(ROOT, name), identity,
                           "Protected current checkout changed: " + name)
        for name in intake["protected_absent_agents_files"]:
            t.require(not t.safe_path(ROOT, name).exists(),
                      "Protected absent instruction path appeared: " + name)
        t.require(t.regular_bytes(ROOT, t.LEDGER) == ledger_raw,
                  "Genuine live ledger changed before official replay")

    check_accepted_inputs()
    for name in ALL_FRESH_PRODUCTS:
        t.require(not t.safe_path(ROOT, name).exists(), "Fresh product already exists: " + name)
    ledger = t.parse_json(ledger_raw, "Genuine pre-replay ledger")
    t.require(t.FOUNDATION not in ledger
              and all(module not in ledger for module in (CORE_MODULE, BRIDGE_MODULE)),
              "A pending module already has a ledger key")
    stem = t.object_stem(CORE_MODULE)
    pending_key = t.replay_key(original_products[stem + ".olean"],
                               original_products[stem + ".trace"])
    state.update({
        "prepare_receipt": t.record(prepare_raw),
        "accepted_import_intake": t.record(intake_raw),
        "original_binding": t.record(raw_binding),
        "original_failure_report": before["original_failure_report"],
        "original_live_ledger": t.record(ledger_raw),
        "nested_original_binding": before["nested_original_binding"],
        "original_pending_product_identities": identities,
        "pending_core_source_git_blob": CORE_SOURCE,
        "pending_first_replay_key": pending_key,
        "destinations_absent_before_copy": list(ALL_FRESH_PRODUCTS),
        "installed_pending_files": {},
        "original_accepted_product_count": 91,
        "status": "ALL_PENDING_CORE_INPUTS_VALIDATED",
    })
    t.write_receipt(output, state)
    for name, data in original_products.items():
        t.install_exact(ROOT, name, data)
        state["installed_pending_files"][name] = t.installed_file_fingerprint(ROOT, name)
    t.require(set(state["installed_pending_files"]) == set(CORE_PRODUCTS)
              and len(state["installed_pending_files"]) == 7,
              "Pending core installation coverage differs")
    for name in BRIDGE_PRODUCTS:
        t.require(not t.safe_path(ROOT, name).exists(), "Failed bridge product was admitted")
    check_accepted_inputs()
    t.require(current_context()[2] == context, "Current context changed during admission")
    state["bridge_products_still_absent"] = list(BRIDGE_PRODUCTS)
    state["status"] = ADMITTED


def main():
    t.require(len(sys.argv) in (5, 6), "Wrong pending-core argument count")
    mode = sys.argv[1]
    t.require((mode == "prepare" and len(sys.argv) == 5)
              or (mode == "admit" and len(sys.argv) == 6),
              "Usage: prepare_pending_core.py prepare PENDING_DONOR BC77_STAGE PREPARE_RECEIPT; "
              "or admit PENDING_DONOR PREPARE_RECEIPT INTAKE_RECEIPT ADMIT_RECEIPT")
    donor = fixed_tmp_path(sys.argv[2], "-pending-original", True)
    if mode == "prepare":
        stage = fixed_tmp_path(sys.argv[3], "-donor", False)
        output = fixed_tmp_path(sys.argv[4], "-pending-core-prepare.json", False)
    else:
        prepare_path = fixed_tmp_path(sys.argv[3], "-pending-core-prepare.json", True)
        intake_path = fixed_tmp_path(sys.argv[4], "-intake.json", True)
        output = fixed_tmp_path(sys.argv[5], "-pending-core-admit.json", False)
    state = {
        "schema": SCHEMA, "mode": mode, "status": "VALIDATING",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "original_producer": ORIGINAL, "original_donor_directory": str(donor),
        "accepted_before_replay": False,
        "source_writes": 0, "ledger_writes": 0, "compiler_invocations": 0,
        "kernel_replay_invocations": 0, "new_acceptance_keys_synthesized": 0,
        "used_original_files": {},
    }
    t.write_receipt(output, state)
    try:
        if mode == "prepare":
            prepare(donor, stage, output, state)
        else:
            admit(donor, prepare_path, intake_path, output, state)
        t.write_receipt(output, state)
        if mode == "prepare":
            print(json.dumps({
                "schema": SCHEMA, "mode": mode, "status": state["status"],
                "carrier_commit": state["carrier_commit"], "receipt": str(output),
                "original_binding": state["original_binding"],
                "nested_original_binding": state["nested_original_binding"],
                "original_live_ledger": state["original_live_ledger"],
                "authenticated_original_member_count": state["authenticated_original_member_count"],
                "staged_original_member_count": state["staged_original_member_count"],
                "source_writes": 0, "ledger_writes": 0, "compiler_invocations": 0,
                "kernel_replay_invocations": 0,
            }, sort_keys=True))
        else:
            print(json.dumps(state, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            t.write_receipt(output, state)
        except BaseException as receipt_error:
            print("Could not preserve pending-core failure receipt: " + str(receipt_error),
                  file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
