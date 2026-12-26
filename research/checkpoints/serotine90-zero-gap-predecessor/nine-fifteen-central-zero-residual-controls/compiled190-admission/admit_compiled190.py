#!/usr/bin/env python3
"""Read-only admission of six compiled modules from the exact failed original190.

The original seven-module build failed on Geometry. None of its seven FIRST
official replays or nine full endpoint audits ran. This module exposes only the
six complete original source/product sets and their trace-derived pending keys.
It never installs files, synthesizes a ledger, runs a compiler/replay, or imports
an original main. The host owns copying and subsequent official verification.

The host supplies the byte-exact a4ba authority under a non-main import name.
Historical uniform/history/centralone validators and globals stay unchanged.
All JSON integers, including nanosecond fingerprints, are parsed losslessly by
Python. Extracted archive bytes are authenticated; unavailable ZIP bytes are not
claimed to have been rehashed.
"""
import json
from pathlib import Path
import re

SPEC = json.loads(r'''{
  "schema": "serotine90-original190-compiled-six-authority-v1",
  "original_core_git_blob": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
  "original_core_path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/restore_inputs.py",
  "source_commit": "078ac61aa70fd0436d6a5a442301d5fb4e6ffde0",
  "tree": "486d93b5e0e3356e02338b712007284ccfd86fca",
  "base_commit": "91a6d5d0ca9fc9e70fcf39b8dd71839accd4fba9",
  "run_id": 51875879691,
  "job_id": 160383586878,
  "run_attempt": 1,
  "artifact": {
    "id": 17882863798,
    "name": "serotine90-nine-fifteen-central-zero-residual-controls-evidence-51875879691-1",
    "bytes": 1367456372,
    "sha256": "9a526e6956d9502efa661ed28cde0c8248e6db579dae7ffdab9682776aa38748"
  },
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls",
  "runtime": "serotine90-nine-fifteen-central-zero-residual-controls",
  "project": "Actual196ZeroGapNineFifteenCentralZeroResidualAndControls",
  "workflow": ".github/workflows/research-serotine90-nine-fifteen-central-zero-residual-controls.yml",
  "report": "serotine90-nine-fifteen-central-zero-residual-controls-verification.json",
  "intake": "serotine90-nine-fifteen-central-zero-residual-controls-intake.json",
  "acceptance": "serotine90-nine-fifteen-central-zero-residual-controls-acceptance.json",
  "full_imported_audits": "serotine90-nine-fifteen-central-zero-residual-controls-full-imported-audits.json",
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 5555944,
      "computed_git_blob": "e4eba17c7f0569d26eb9fc02e5848e50341d1b0f",
      "sha256": "68c4e118eb540459485897a30d743e0dc34c71e2994f95e56bba0369ebaf1913"
    },
    "lean/.lake/kernel-replay-ok.json": {
      "bytes": 6535,
      "computed_git_blob": "4e6549d572829c80184a6505df0ac37a6a87938a",
      "sha256": "42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972"
    },
    "serotine90-nine-fifteen-central-zero-residual-controls-intake.json": {
      "bytes": 16419946,
      "computed_git_blob": "fac4536a323cfcfb24c50c8954117e9e85ea8be7",
      "sha256": "cdb0668c1e1832064baa558be3fcad703b836767aac5aa115e8a7e67c5e629d3"
    },
    "serotine90-nine-fifteen-central-zero-residual-controls-verification.json": {
      "bytes": 829094,
      "computed_git_blob": "80a07e4e6bc2846d26f36fcf1bf1687effbb8fdb",
      "sha256": "a09a32c549ec183f73446c35c7c56cfe6372916895424a236282bdde0e8ac8c2"
    }
  },
  "fixed_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/restore_inputs.py": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/candidate-inputs.json": "d26a52b7783b50a787655a6456387e2e6982ac1c",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/preflight.py": "d050a19961a3e38558f6c76ba2305d23d6097241",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/check_result.py": "6701522c9a58c2122be4838e3b40b8c3c6465985",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/collect_evidence.py": "372ed443c58dbb9ea9938f1982b4e6b9c94904a0",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/workflow.yml": "5cd474aae1563158b4336f2e24f3ff2edd285746",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/registry.json": "830b9ecc9ea5bb1d2cb9a9fb38df0c6deb526be2",
    "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/run_imported_audits.py": "b0c8c9c6f719f7bef4685b0c5cd66d08e44f6995",
    ".github/workflows/research-serotine90-nine-fifteen-central-zero-residual-controls.yml": "5cd474aae1563158b4336f2e24f3ff2edd285746",
    "lean/registry.d/Actual196ZeroGapNineFifteenCentralZeroResidualAndControls.json": "830b9ecc9ea5bb1d2cb9a9fb38df0c6deb526be2"
  },
  "modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry"
  ],
  "source_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes": "d00d4dd338c89e4832f76d3c8c7e4f423bf8dfc6",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero": "9dfc373a04b86266dbc97c7d2f8b84f247fdca39",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero": "4e856a81294d0a0b7044431ddd2e83f3a0a28d07",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero": "eb458e4c00c9251bba7b956d6cd849b7fd2bde9f",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual": "a22b06089d81f64ae5acdc43bf3ca2f14151c3c9",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl": "c89b58670c4dffde1eb8fb9db0cd2d60e7ccd671",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry": "dde616c801b17d115d4cb6065dc1495658a30552"
  },
  "selected_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl"
  ],
  "failed_module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry",
  "repaired_geometry_blob": "f42416ecd66d3c2e84d69c1ebe4d1a411d850d75",
  "failed_build": {
    "status": "failed",
    "returncode": 1,
    "diagnostic_tail_utf8_bytes": 8066,
    "diagnostic_tail_git_blob": "f5ffe29614a12617874e2e91bc9faa1a352a8378"
  },
  "view_prefixes": {
    "centralone": "original/centralone/",
    "uniform": "original/centralone/original/uniform/",
    "history": "original/centralone/original/history/"
  },
  "provenance": {
    "failure_receipt": "ef494c589002b4107ddd30470557c3175a5debd0",
    "metadata": "efe66f6ec0e19be51d0a59d65b329fbb7162f8ae",
    "rawpins": "a750ec07a8f51d9c213cf86c954e5e2fc30899e5",
    "build_phase": "178afb780fd1823f6cbadeeb3adc6016065e5fe6",
    "saved_log": "745e28334db26b8060a82fb2fadf558e72b0f286",
    "geometry_repair_inverse": "59b2ca6bd4349d4bcedd70c0cf775e15a02a288c"
  }
}''')

RECEIPT_SCHEMA = "serotine90-original190-compiled-six-intake-v1"
RECEIPT_STATUS = "SIX_ORIGINAL_COMPILED_MODULES_AUTHENTICATED_FIRST_REPLAYS_PENDING"
SNAPSHOT_SCHEMA = "serotine90-original190-compiled-six-preservation-v1"


def require_original190_core(t):
    path = Path(t.__file__)
    t.require(path.is_file() and not path.is_symlink()
              and t.git_blob(path.read_bytes()) == SPEC["original_core_git_blob"],
              "Original190 authority source is not the immutable a4ba body")
    t.require(t.APPLICATION_PACKET == SPEC["packet"]
              and t.APPLICATION_RUNTIME == SPEC["runtime"]
              and t.APPLICATION_PROJECT == SPEC["project"]
              and t.APPLICATION_MODULES == SPEC["modules"]
              and t.APPLICATION_BLOBS == SPEC["source_blobs"]
              and t.PRODUCER_TAGS == ["uniform", "history", "centralone"]
              and len(t.APPLICATION_ACCEPTED_MODULES) == 34
              and len(t.APPLICATION_IMPORTED_MODULES) == 26
              and len(t.APPLICATION_OWNER_PINS) == 21
              and len(t.APPLICATION_AUDITS) == 9,
              "Original190 authority globals or scope were retargeted")


def check_original190_pin(t, data, pin, label):
    t.check_record(data, pin, label)
    t.require(t.git_blob(data) == pin["computed_git_blob"],
              "Original190 raw Git identity differs: " + label)


def check_original190_fingerprint(t, data, fingerprint, label):
    t.require(isinstance(fingerprint, dict)
              and set(fingerprint) == {
                  "bytes", "sha256", "inode", "device", "size", "mtime_ns", "ctime_ns"},
              "Original/current fingerprint schema differs: " + label)
    t.check_record(data, fingerprint, label)
    t.require(fingerprint["size"] == len(data)
              and all(type(fingerprint[k]) is int and fingerprint[k] >= 0
                      for k in ("bytes", "inode", "device", "size", "mtime_ns", "ctime_ns")),
              "Fingerprint integer or size differs: " + label)


def read_compiled190_original(directory, root, original_core):
    """Authenticate the entire extracted original; return bytes, never install."""
    t = original_core
    require_original190_core(t)
    directory, root = Path(directory), Path(root)
    t.require(directory.is_dir() and not directory.is_symlink(),
              "Original190 extracted directory is unavailable or a symlink")
    raw = t.regular_bytes(directory, "artifact-bindings.json")
    check_original190_pin(t, raw, SPEC["raw_receipt_pins"]["artifact-bindings.json"],
                         "Original190 complete raw binding")
    binding = t.parse_json(raw, "Original190 complete binding")
    files, missing = binding["files"], binding["missing"]
    t.require(binding["source_commit"] == SPEC["source_commit"]
              and str(binding["run_id"]) == str(SPEC["run_id"])
              and str(binding["run_attempt"]) == "1"
              and binding.get("custody_errors") == []
              and binding["preserved_original_view_prefixes"] == SPEC["view_prefixes"]
              and isinstance(files, dict) and isinstance(missing, list)
              and missing == sorted(set(missing)),
              "Original190 failed archive identity or custody differs")
    allowed_missing = set(t.build_paths(SPEC["failed_module"])) | {
        SPEC["acceptance"], SPEC["full_imported_audits"]}
    t.require(set(missing) <= allowed_missing
              and SPEC["acceptance"] in missing
              and SPEC["full_imported_audits"] in missing
              and not (set(files) & set(missing))
              and "artifact-bindings.json" not in files,
              "Original190 missing-member scope is not the authenticated failure scope")
    payload = {"artifact-bindings.json": raw}
    for name, pin in sorted(files.items()):
        t.require(isinstance(name, str) and name == Path(name).as_posix(),
                  "Noncanonical original190 member path")
        data = t.regular_bytes(directory, name)
        t.check_record(data, pin, "Original190 member: " + name)
        payload[name] = data
    disk = set()
    for path in directory.rglob("*"):
        t.require(not path.is_symlink(), "Symlink in original190 archive")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            t.require(path.is_dir(), "Special file in original190 archive")
    t.require(disk == set(payload), "Original190 contains an unbound or absent file")
    for name, pin in SPEC["raw_receipt_pins"].items():
        check_original190_pin(t, payload[name], pin, name)
    for name, pin in SPEC["fixed_files"].items():
        t.require(t.git_blob(payload[name]) == pin,
                  "Original190 immutable wrapper differs: " + name)
    for name in t.CONTROLS:
        t.require(payload[name] == t.regular_bytes(root, name),
                  "Original190/current canonical control differs: " + name)
    t.require(SPEC["acceptance"] not in payload
              and SPEC["full_imported_audits"] not in payload,
              "A failed original was relabeled as accepted")
    return {"directory": directory, "root": root, "payload": payload,
            "binding": binding, "raw_binding": raw}


def validate_original190_failure_report(t, report, payload):
    """Recognize the actual failed build phase; do not assume success-only fields."""
    phases = report["phases"]
    build = phases["build"]
    tail = build["diagnostic_tail"]
    t.require(report["schema"] == 1 and report["status"] == "failed"
              and report["source_commit"] == SPEC["source_commit"]
              and report["mode"] == "changed" and report["base"] == SPEC["base_commit"]
              and report["toolchain"] == t.TOOLCHAIN
              and report["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
              and report["verification_support_sha256"]["lean_source.py"]
                  == t.CONTROL_PINS["tools/lean_source.py"]
              and set(report["allowed_axioms"]) == t.AXIOMS
              and report["requested_build_modules"] == sorted(SPEC["modules"])
              and report["requested_audit_projects"] == [SPEC["project"]]
              and set(phases) == {"rules", "build"}
              and phases["rules"]["status"] == "passed"
              and phases["rules"].get("errors", []) == []
              and set(build) == {"status", "returncode", "diagnostic_tail"}
              and build["status"] == "failed" and build["returncode"] == 1
              and isinstance(tail, str)
              and len(tail.encode("utf-8")) == SPEC["failed_build"]["diagnostic_tail_utf8_bytes"]
              and t.git_blob(tail.encode("utf-8")) == SPEC["failed_build"]["diagnostic_tail_git_blob"]
              and "lake build failed" in report["errors"]
              and not report.get("endpoint_audits"),
              "Original190 is not the exact pre-replay Geometry build failure")
    for module in SPEC["modules"] + t.APPLICATION_IMPORTED_MODULES:
        t.require(report["source_modules_sha256"][module]
                  == t.sha(payload[t.source_path(module)]),
                  "Original190 canonical source binding differs: " + module)
    observed = {}
    for module in SPEC["selected_modules"]:
        for endpoint in t.APPLICATION_ENDPOINTS[module]:
            matches = re.findall(re.escape("'" + endpoint + "'")
                                 + r" depends on axioms: \[(.*?)\]", tail, re.S)
            t.require(len(matches) == 1, "Original compiled endpoint print is absent: " + endpoint)
            axioms = [name.strip() for name in matches[0].split(",") if name.strip()]
            t.require(len(axioms) == len(set(axioms)) and set(axioms) <= t.AXIOMS,
                      "Original compiled endpoint uses an unapproved axiom: " + endpoint)
            observed[endpoint] = axioms
    bad_endpoint = SPEC["failed_module"] + ".actual_six_cell_and_next"
    failed_print = re.findall(re.escape("'" + bad_endpoint + "'")
                             + r" depends on axioms: \[(.*?)\]", tail, re.S)
    t.require(len(failed_print) == 1 and "sorryAx" in failed_print[0]
              and SPEC["failed_module"].split(".")[-1] + ".lean:199:2" in tail,
              "Original Geometry failure diagnostics were not preserved")
    return {"status": "COMPILED_ONLY_NO_FIRST_REPLAY_OR_FULL_AUDIT",
            "selected_build_axiom_prints": observed,
            "failed_module": SPEC["failed_module"],
            "failed_build_phase": dict(build),
            "official_first_replays": 0, "full_endpoint_audits": 0,
            "full_imported_audits": 0,
            "diagnostic_scope": "Exact pinned canonical 8000-character tail; no earlier diagnostic completeness claim."}


def validate_original190_intake(t, payload, manifest, intake, bundles, results,
                                consumed, selected):
    """Validate the historical successful restoration, not its later failed build."""
    fields = {
        "schema": SPEC["runtime"] + "-intake-v1",
        "status": t.APPLICATION_SUCCESS,
        "carrier_commit": SPEC["source_commit"],
        "candidate_base_commit": SPEC["base_commit"],
        "candidate_manifest": t.record(payload[SPEC["packet"] + "/candidate-inputs.json"]),
        "target_modules": t.APPLICATION_MODULES,
        "requested_new_audits": t.APPLICATION_AUDITS,
        "explicit_endpoint_argument_counts": t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
        "complete_source_public_types": t.APPLICATION_PUBLIC_TYPES,
        "public_result_types": t.APPLICATION_RESULT_TYPES,
        "accepted_module_keys": t.APPLICATION_ACCEPTED_KEYS,
        "imported_module_keys": t.APPLICATION_IMPORTED_KEYS,
        "retained_not_imported_modules": t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,
        "dependency_donors": t.APPLICATION_MODULE_DONORS,
        "acceptance_authorities": t.APPLICATION_ACCEPTANCE_AUTHORITIES,
        "producers": {tag: t.producer_receipt(tag) for tag in t.PRODUCER_TAGS},
        "used_original_files": consumed,
        "original_producer_histories": {tag: results[tag]["history"] for tag in t.PRODUCER_TAGS},
        "original_bindings": {
            tag: t.record(bundles[tag]["payload"]["artifact-bindings.json"])
            for tag in t.PRODUCER_TAGS},
        "original_raw_receipts": {
            tag: {name: t.record(bundles[tag]["payload"][name])
                  for name in t.PRODUCERS[tag]["raw_receipt_pins"]}
            for tag in t.PRODUCER_TAGS},
        "authority_helpers": {
            tag: {**row, **t.record(payload[row["path"]])}
            for tag, row in t.APPLICATION_AUTHORITY_HELPERS.items()},
        "dependency_original_files": {
            module: {name: t.application_input_path(module, name)
                     for name in [t.source_path(module), *t.build_paths(module)]}
            for module in t.APPLICATION_ACCEPTED_MODULES},
        "known_absent_accepted_ledger_keys": t.APPLICATION_KNOWN_ABSENT_KEYS,
        "provenance_only_modules": t.APPLICATION_PROVENANCE_ONLY_MODULES,
        "target_products_absent": [
            name for module in t.APPLICATION_MODULES for name in t.build_paths(module)],
        "target_ledger_entry_absent": True,
    }
    for name, value in fields.items():
        t.require(intake[name] == value, "Original190 restoration receipt differs: " + name)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        t.require(intake[counter] == 0, "Original190 restoration performed forbidden work: " + counter)
    baseline_raw = bundles["centralone"]["payload"][t.LEDGER]
    baseline = results["centralone"]["ledger"]
    t.require(payload[t.LEDGER] == baseline_raw
              and t.parse_json(payload[t.LEDGER], "Original190 unchanged ledger") == baseline
              and all(module not in baseline for module in SPEC["modules"]),
              "Original190 ledger changed or contains a fresh accepted key")
    install = {
        name: t.record(selected[module][name])
        for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
    install[t.LEDGER] = t.record(baseline_raw)
    t.require(len(install) == 239
              and intake["validated_install_plan"] == intake["installed_original_files"] == install
              and set(intake["installed_dependency_fingerprints"]) == set(install) - {t.LEDGER},
              "Original190 restored238/239 scope differs")
    for module in t.APPLICATION_ACCEPTED_MODULES:
        for name in [t.source_path(module), *t.build_paths(module)]:
            t.require(payload[name] == selected[module][name],
                      "Original190 changed an accepted source/product: " + name)
        for name in t.build_paths(module):
            check_original190_fingerprint(
                t, payload[name], intake["installed_dependency_fingerprints"][name], name)
    membership = t.observed_ledger_membership(baseline)
    absent = [module for module in t.APPLICATION_ACCEPTED_MODULES if not membership[module]["present"]]
    t.require(intake["observed_ledger_membership"] == membership
              and intake["absent_accepted_ledger_keys"] == absent
              and intake["separately_accepted_keys_absent_from_live_ledger"]
                  == {module: t.APPLICATION_ACCEPTED_KEYS[module] for module in absent}
              and intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in baseline)
              and intake["live_ledger"] == {
                  "donor": "centralone", "path": t.LEDGER, **t.record(baseline_raw),
                  "entries_synthesized": 0}
              and intake["preserved_original_ledgers"] == {
                  tag: {"path": t.LEDGER, **t.record(bundles[tag]["payload"][t.LEDGER]),
                        "installed_live": tag == "centralone"} for tag in t.PRODUCER_TAGS},
              "Original190 genuine-ledger or membership observations differ")
    shared = {
        module: {"donors": list(t.PRODUCER_TAGS), "files": {
            name: t.record(bundles["uniform"]["payload"][name])
            for name in [t.source_path(module), *t.build_paths(module)]}}
        for module in t.APPLICATION_SHARED_MODULES}
    t.require(intake["shared_original_source_product_sets"] == shared,
              "Original190 shared donor sources/products differ")
    protected = intake["protected_checkout_files"]
    mandatory = set(t.CONTROLS) | set(t.APPLICATION_OWNER_PINS) | set(t.APPLICATION_SUPPORT_FILES)
    mandatory |= {row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()}
    mandatory |= {t.source_path(module) for module in t.APPLICATION_ACCEPTED_MODULES}
    mandatory |= set(SPEC["fixed_files"])
    mandatory |= {row["path"] for row in manifest["imported_audit_inputs"]}
    mandatory |= {row["source_path"] for row in manifest["targets"]}
    mandatory |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    t.require(mandatory <= set(protected), "Original190 protected-source coverage is incomplete")
    for name, identity in protected.items():
        if name in payload:
            t.check_record(payload[name], identity, "Original protected bytes: " + name)
        else:
            t.require(Path(name).name == "AGENTS.md",
                      "Original190 protected non-instruction file is absent: " + name)
    t.require(isinstance(intake["protected_absent_agents_files"], list),
              "Original190 absent-instruction record differs")
    return baseline


def validate_compiled190_original(bundle, parser, original_core):
    """Authenticate nested accepted histories and expose exactly six pending sets."""
    t = original_core
    require_original190_core(t)
    payload, root, directory = bundle["payload"], bundle["root"], bundle["directory"]
    manifest_raw = payload[SPEC["packet"] + "/candidate-inputs.json"]
    manifest = t.parse_json(manifest_raw, "Original190 bound manifest")
    t.require(manifest == t.expected_manifest(SPEC["original_core_git_blob"], SPEC["base_commit"]),
              "Original190 complete bound manifest differs")
    t.require(payload[SPEC["workflow"]] == payload[SPEC["packet"] + "/workflow.yml"]
              and payload[manifest["registry_path"]] == payload[SPEC["packet"] + "/registry.json"],
              "Original190 actual workflow/registry routes differ")
    authorities = t.load_authorities(root)
    state = {"used_original_files": {tag: {} for tag in t.PRODUCER_TAGS}}
    bundles, results = {}, {}
    for tag in t.PRODUCER_TAGS:
        nested_directory = directory / SPEC["view_prefixes"][tag]
        bundles[tag] = t.read_original_producer(
            tag, nested_directory, root, authorities, parser, state)
        results[tag] = t.validate_original_producer(tag, bundles[tag], authorities, parser)
        prefix, nested = SPEC["view_prefixes"][tag], bundles[tag]["payload"]
        t.require({name for name in payload if name.startswith(prefix)}
                  == {prefix + name for name in nested},
                  "Original190 incomplete nested authority archive: " + tag)
        for name, data in nested.items():
            t.require(payload[prefix + name] == data,
                      "Original190 changed nested authority bytes: " + tag + "/" + name)
    selected_old = t.validate_selected_inputs(bundles, results, parser)
    intake = t.parse_json(payload[SPEC["intake"]], "Original190 restoration receipt")
    baseline = validate_original190_intake(
        t, payload, manifest, intake, bundles, results, state["used_original_files"], selected_old)
    sources = {}
    for target in manifest["targets"]:
        module, name = target["module"], target["source_path"]
        raw = payload[name]
        t.require(t.git_blob(raw) == SPEC["source_blobs"][module]
                  and raw == payload[target["source_checkpoint_path"]]
                  and parser.imports(raw.decode("utf-8")) == t.APPLICATION_IMPORTS[module],
                  "Original190 source/checkpoint/import differs: " + module)
        t.require_application_audit_contract(manifest, module, raw)
        if module in SPEC["selected_modules"]:
            sources[name] = raw
    for row in manifest["imported_audit_inputs"]:
        t.require(t.git_blob(payload[row["path"]]) == row["git_blob"],
                  "Original190 full imported-example input differs")
    for name, pin in t.APPLICATION_OWNER_PINS.items():
        t.require(t.git_blob(payload[name]) == pin
                  and payload[name] == bundles[t.APPLICATION_OWNER_DONORS[name]]["payload"][name],
                  "Original190 ownership file differs: " + name)
    for name, pin in t.APPLICATION_SUPPORT_FILES.items():
        t.require(t.git_blob(payload[name]) == pin
                  and payload[name] == bundles["uniform"]["payload"][name],
                  "Original190 historical support file differs: " + name)
    for row in t.APPLICATION_AUTHORITY_HELPERS.values():
        t.require(t.git_blob(payload[row["path"]]) == row["git_blob"],
                  "Original190 authority helper differs")
    report = t.parse_json(payload[SPEC["report"]], "Original190 failed canonical report")
    failure = validate_original190_failure_report(t, report, payload)
    products, keys = {}, {}
    for module in SPEC["selected_modules"]:
        for name in t.build_paths(module):
            data = payload[name]
            t.check_record(data, bundle["binding"]["files"][name],
                           "Original190 compiled pending product: " + name)
            products[name] = data
        stem = t.object_stem(module)
        keys[module] = t.replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
    t.require(len(sources) == 6 and len(products) == 42 and len(keys) == 6
              and set(keys) == set(SPEC["selected_modules"])
              and not (set(products) & set(t.build_paths(SPEC["failed_module"])))
              and all(module not in baseline for module in keys),
              "Original190 selected pending product/key scope differs")
    receipt = {
        "schema": RECEIPT_SCHEMA, "status": RECEIPT_STATUS,
        "original_producer": {name: SPEC[name] for name in (
            "source_commit", "tree", "base_commit", "run_id", "job_id", "run_attempt", "artifact")},
        "original_receipt_pins": SPEC["raw_receipt_pins"],
        "original_binding": t.record(payload["artifact-bindings.json"]),
        "original_bound_member_count": len(bundle["binding"]["files"]),
        "original_missing": list(bundle["binding"]["missing"]),
        "original_custody_errors": list(bundle["binding"]["custody_errors"]),
        "original_fixed_files": SPEC["fixed_files"],
        "original_failure": failure,
        "original_restore_receipt": t.record(payload[SPEC["intake"]]),
        "original_nested_bindings": intake["original_bindings"],
        "original_nested_raw_receipts": intake["original_raw_receipts"],
        "original_producer_histories": intake["original_producer_histories"],
        "selected_modules": list(SPEC["selected_modules"]),
        "selected_source_git_blobs": {module: SPEC["source_blobs"][module]
                                      for module in SPEC["selected_modules"]},
        "selected_source_records": {name: t.record(data) for name, data in sources.items()},
        "original_product_records": {name: t.record(data) for name, data in products.items()},
        "original_pending_module_keys": keys,
        "accepted_module_keys_added": {},
        "first_replay_required_modules": list(SPEC["modules"]),
        "original_genuine_ledger": {"path": t.LEDGER, **t.record(payload[t.LEDGER]),
                                    "entries_added": 0, "entries_synthesized": 0},
        "rejected_geometry_products": {
            name: t.record(payload[name]) for name in t.build_paths(SPEC["failed_module"])
            if name in payload},
        "preserved_accepted_modules": 34, "preserved_accepted_products": 238,
        "original_files_authenticated": len(payload),
        "archived_stat_scope": "Historical receipt stats authenticated; archive inodes/timestamps are not compared to original runtime stats.",
        "download_integrity_scope": "Whole pinned binding and all member bytes authenticated; recorded ZIP identity is not a new ZIP rehash.",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    return {"receipt": receipt, "payload": payload, "binding": bundle["binding"],
            "report": report, "intake": intake, "manifest": manifest,
            "ledger": baseline, "ledger_raw": payload[t.LEDGER],
            "selected_sources": sources, "selected_products": products,
            "selected_old": selected_old, "bundles": bundles, "results": results,
            "authorities": authorities, "parser": parser}


def check_original190_current_restore(root, validated, current_intake, current_manifest, t):
    """Check the current seven-target restore while retaining original globals."""
    require_original190_core(t)
    t.require(current_intake["status"] == t.APPLICATION_SUCCESS
              and current_intake["schema"] == SPEC["runtime"] + "-intake-v1"
              and current_intake["candidate_manifest"]
                  == t.record(t.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json"))
              and current_intake["candidate_base_commit"] == current_manifest["base_commit"]
              and current_intake["target_modules"] == SPEC["modules"]
              and current_intake["accepted_module_keys"] == t.APPLICATION_ACCEPTED_KEYS
              and current_intake["imported_module_keys"] == t.APPLICATION_IMPORTED_KEYS
              and current_intake["acceptance_authorities"] == t.APPLICATION_ACCEPTANCE_AUTHORITIES
              and current_intake["producers"] == validated["intake"]["producers"],
              "Current restoration does not retain original accepted authority")
    for name in ("original_bindings", "original_raw_receipts", "original_producer_histories",
                 "used_original_files", "dependency_original_files", "authority_helpers",
                 "known_absent_accepted_ledger_keys", "observed_ledger_membership",
                 "absent_accepted_ledger_keys", "separately_accepted_keys_absent_from_live_ledger",
                 "shared_original_source_product_sets", "preserved_original_ledgers"):
        t.require(current_intake[name] == validated["intake"][name],
                  "Current restoration changed original authority: " + name)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        t.require(current_intake[counter] == 0, "Current restoration performed forbidden work")
    for field in ("targets", "registry_path", "registry_key", "endpoints", "imported_audit_inputs",
                  "audit_explicit_argument_counts", "audit_public_types", "audit_result_types",
                  "source_audit_declarations", "fresh_module_dependencies", "expected_fresh_modules",
                  "expected_fresh_replays", "expected_audited_endpoints", "expected_imported_project_modules",
                  "expected_restored_project_modules", "expected_original_product_count",
                  "expected_installed_file_count", "accepted_dependencies", "imported_dependencies",
                  "dependency_donors", "acceptance_authorities", "ownership_file_blobs",
                  "authority_helper_blobs", "donors", "live_ledger_donor"):
        expected = validated["manifest"][field]
        if field == "targets":
            expected = [dict(row) for row in expected]
            for row in expected:
                if row["module"] == SPEC["failed_module"]:
                    row["source_git_blob"] = SPEC["repaired_geometry_blob"]
        t.require(current_manifest[field] == expected,
                  "Current continuation changed the seven-target authority contract: " + field)
    t.require(current_intake["installed_original_files"]
                  == validated["intake"]["installed_original_files"]
              and current_intake["validated_install_plan"] == current_intake["installed_original_files"]
              and set(current_intake["installed_dependency_fingerprints"])
                  == set(validated["intake"]["installed_dependency_fingerprints"])
              and t.regular_bytes(root, t.LEDGER) == validated["ledger_raw"],
              "Current original238/6535 restoration differs")
    for name, fingerprint in current_intake["installed_dependency_fingerprints"].items():
        t.require(t.installed_file_fingerprint(root, name) == fingerprint,
                  "A current accepted product changed: " + name)
        t.check_record(t.regular_bytes(root, name),
                       validated["intake"]["installed_original_files"][name], name)
    for name, identity in current_intake["protected_checkout_files"].items():
        t.check_record(t.regular_bytes(root, name), identity, "Current protected source: " + name)
    for name in current_intake["protected_absent_agents_files"]:
        t.require(not t.safe_path(root, name).exists(), "Current instruction absence changed")
    for target in current_manifest["targets"]:
        module, name = target["module"], target["source_path"]
        raw = t.regular_bytes(root, name)
        expected = SPEC["repaired_geometry_blob"] if module == SPEC["failed_module"] else SPEC["source_blobs"][module]
        t.require(t.git_blob(raw) == expected and raw == t.regular_bytes(root, target["source_checkpoint_path"])
                  and validated["parser"].imports(raw.decode("utf-8")) == t.APPLICATION_IMPORTS[module],
                  "Current source/checkpoint/import identity differs: " + module)
        t.require_application_audit_contract(current_manifest, module, raw)
    return True


def validate_compiled190_copy_plan(root, validated, current_intake, current_manifest, original_core):
    """Call before the host copies42 bytes; this function writes nothing."""
    t, root = original_core, Path(root)
    check_original190_current_restore(root, validated, current_intake, current_manifest, t)
    for module in SPEC["modules"]:
        for name in t.build_paths(module):
            t.require(not t.safe_path(root, name).exists(),
                      "A fresh product exists before original42 admission: " + name)
    return {"status": "EXACT42_COPY_PLAN_READY_NO_FILES_WRITTEN",
            "files": dict(validated["selected_products"]),
            "records": dict(validated["receipt"]["original_product_records"]),
            "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
            "rejected_module": SPEC["failed_module"], "ledger_write_permitted": False,
            "first_replays_pending": list(SPEC["modules"])}


def snapshot_compiled190_preservation(root, validated, current_intake, current_manifest, original_core):
    """Call after the host's42 copies and before Lean; return lossless real stats."""
    t, root = original_core, Path(root)
    check_original190_current_restore(root, validated, current_intake, current_manifest, t)
    fingerprints = dict(current_intake["installed_dependency_fingerprints"])
    for name, raw in validated["selected_products"].items():
        t.require(t.regular_bytes(root, name) == raw, "Original190 pending copy differs: " + name)
        fingerprints[name] = t.installed_file_fingerprint(root, name)
    t.require(len(fingerprints) == 280, "Accepted238 plus pending42 fingerprint scope differs")
    for name in t.build_paths(SPEC["failed_module"]):
        t.require(not t.safe_path(root, name).exists(), "A failed Geometry product was installed")
    protected = dict(current_intake["protected_checkout_files"])
    for path in (root / SPEC["packet"]).rglob("*"):
        t.require(not path.is_symlink(), "Current packet contains a symlink")
        if path.is_file():
            name = path.relative_to(root).as_posix()
            protected[name] = t.record(t.regular_bytes(root, name))
    for path in (Path(__file__), Path(t.__file__)):
        name = path.resolve(strict=True).relative_to(root.resolve(strict=True)).as_posix()
        protected[name] = t.record(t.regular_bytes(root, name))
    for row in current_manifest["imported_audit_inputs"]:
        raw = t.regular_bytes(root, row["path"])
        t.require(t.git_blob(raw) == row["git_blob"], "Current imported-example audit changed")
        protected[row["path"]] = t.record(raw)
    return {
        "schema": SNAPSHOT_SCHEMA, "status": "EXACT280_FINGERPRINTS_BEFORE_NATIVE",
        "original_binding": validated["receipt"]["original_binding"],
        "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
        "original_product_records": dict(validated["receipt"]["original_product_records"]),
        "accepted_product_fingerprints": dict(current_intake["installed_dependency_fingerprints"]),
        "installed_pending_fingerprints": {
            name: fingerprints[name] for name in validated["selected_products"]},
        "protected_checkout_files": protected,
        "protected_absent_agents_files": list(current_intake["protected_absent_agents_files"]),
        "genuine_ledger": t.record(validated["ledger_raw"]),
        "expected_final_new_modules": list(SPEC["modules"]),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }


def validate_compiled190_preservation(root, validated, snapshot, original_core, after=False):
    """Read-only before/after check. Final ledger alone does not establish acceptance."""
    t, root = original_core, Path(root)
    require_original190_core(t)
    accepted = snapshot["accepted_product_fingerprints"]
    pending = snapshot["installed_pending_fingerprints"]
    expected_old = set(validated["intake"]["installed_dependency_fingerprints"])
    expected_pending = set(validated["selected_products"])
    t.require(snapshot["schema"] == SNAPSHOT_SCHEMA
              and snapshot["status"] == "EXACT280_FINGERPRINTS_BEFORE_NATIVE"
              and snapshot["original_binding"] == validated["receipt"]["original_binding"]
              and snapshot["original_pending_module_keys"] == validated["receipt"]["original_pending_module_keys"]
              and snapshot["original_product_records"] == validated["receipt"]["original_product_records"]
              and snapshot["genuine_ledger"] == t.record(validated["ledger_raw"])
              and set(accepted) == expected_old and len(accepted) == 238
              and set(pending) == expected_pending and len(pending) == 42
              and not (set(accepted) & set(pending))
              and snapshot["expected_final_new_modules"] == SPEC["modules"],
              "Original190 preservation snapshot scope differs")
    for name, fingerprint in {**accepted, **pending}.items():
        t.require(t.installed_file_fingerprint(root, name) == fingerprint,
                  "An accepted or reused original product was regenerated: " + name)
        identity = (validated["receipt"]["original_product_records"][name] if name in pending
                    else validated["intake"]["installed_original_files"][name])
        t.check_record(t.regular_bytes(root, name), identity, "Preserved exact product: " + name)
    for name, identity in snapshot["protected_checkout_files"].items():
        t.check_record(t.regular_bytes(root, name), identity, "Preserved exact source/control: " + name)
    for name in snapshot["protected_absent_agents_files"]:
        t.require(not t.safe_path(root, name).exists(), "Continuation created an instruction file")
    baseline = validated["ledger"]
    raw = t.regular_bytes(root, t.LEDGER)
    final = t.parse_json(raw, "Continuation genuine ledger")
    if not after:
        t.require(raw == validated["ledger_raw"] and final == baseline,
                  "Pre-native continuation ledger was altered")
        for name in t.build_paths(SPEC["failed_module"]):
            t.require(not t.safe_path(root, name).exists(), "Failed Geometry product appeared before Lean")
        new_keys = {}
    else:
        new_keys = {
            module: t.replay_key(t.regular_bytes(root, t.object_stem(module) + ".olean"),
                                 t.regular_bytes(root, t.object_stem(module) + ".trace"))
            for module in SPEC["modules"]}
        for module, key in validated["receipt"]["original_pending_module_keys"].items():
            t.require(new_keys[module] == key, "A pending original object/trace key changed")
        t.require(set(final) == set(baseline) | set(new_keys)
                  and not (set(baseline) & set(new_keys))
                  and all(final[module] == key for module, key in baseline.items())
                  and all(final[module] == key for module, key in new_keys.items()),
                  "Final ledger is not genuine6535 plus exactly seven FIRST replay keys")
    return {
        "status": "ORIGINAL280_PRESERVATION_PASSED_AFTER" if after else "ORIGINAL280_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 238, "preserved_compiled_pending_products": 42,
        "original_pending_module_keys": dict(validated["receipt"]["original_pending_module_keys"]),
        "final_new_module_keys": new_keys,
        "genuine_baseline_ledger": t.record(validated["ledger_raw"]),
        "current_ledger": t.record(raw),
        "first_replay_and_full_audit_acceptance": "HOST_CANONICAL_REPORT_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
