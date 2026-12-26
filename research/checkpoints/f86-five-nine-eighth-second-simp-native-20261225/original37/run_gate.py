#!/usr/bin/env python3
"""One new FiveNine seventh-support target; accepted37 are restored strictly as original data."""
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import time
import zipfile

sys.dont_write_bytecode = True
SCHEMA = "p196-r64-five-nine-seventh-native-v1"
EXACT_TARGETS = (('P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport', '6b3393c4689d0007ead2fb9500e0b1aa4c72e881d800f4b077437b102afa3b4b', '83040f531a997512de1d63a0d102e748a81199361f82cb7744d3405fbecb803c'),)
EXACT_ENDPOINTS = {EXACT_TARGETS[0][0]: 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport.actual196_0001000_eleven_five_nine_seventh_support'}
TASK = 'p196-r64-five-nine-seventh-native-37-1-1'
BRANCH = 'research/f86-five-nine-seventh-retry2-native-20261225'
SCOPE = {'accepted_inputs': 37, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original36/run_gate.py', 'original36/original35/run_gate.py')
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ORIGINAL36_CONTROLLER_SHA = 'a9a83c2f82da7c537343cf3fee6a836f40ad0ab13abeee85b559ac3ecc67aef0'
ORIGINAL35_CONTROLLER_SHA = '337d2e937b168c8872f8a1c632391b1979e90fdb2fb2224cf8ae47f701f0a2a4'
MIDDLE = 'P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport'
FIVE_NINE = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture'
FIVE_NINE_ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture.actual196_0001000_eleven_five_nine_future'
FIVE_NINE_BOOTSTRAP = '8c553bab649c740ababfb2f12e310d9d290fb2bb'
FIVE_NINE_EVIDENCE = "fb8a11dd5cdbe527c61443521406fd5b93115bd2"
FIVE_NINE_SOURCE_SHA = '71b3948aa4f99f52d542328affd0017edc21c33ec778d95ba544258e8b701e50'
FIVE_NINE_AUDIT_SHA = '106d99bbcd54c85370bf9be08e6a8251ad67af9f08eb87b12ef1e3c980b5962e'
FIVE_NINE_OBJECT_SHA = 'a39ef3e07538c300779e2986d4c1c5cbdba376e862179dd1a3e71add9345d7cf'
FIVE_NINE_OBJECT_BYTES = 1369944
FIVE_NINE_RUN_SHA = '241c46b725dd5e505d6f52f8ca0313210a2870e2f545284a3255b86d26907610'
FIVE_NINE_OUTCOME_SHA = 'a1bf347fe1b128b1477a55550cc2ad52fe4acff531c79019b0cea7fe285d8e45'
FIVE_NINE_EXPORT_SHA = '01defbf4897b1d22698244946de0fe10b21a8a4f3841838e72b3129e20dc95e5'
FIVE_NINE_INTAKE_SHA = 'dbbade36b1f8b5ade7f8ae8a60b1ca2b963ef80b3f1a29db9d9b7de1fcbc2b12'
FIVE_NINE_OLD_INTAKE_SHA = 'efa5cdbf20b54fe32b579f840d50d80ca9175e69e6c5a4a4e380c13ec0b0756f'
SOURCE_REVIEW_SHA = 'aad50628596b1728c8d3aa6dca867fb13e1ac46b857c6c74b6e4fe954ef205d2'
SOURCE_BINDINGS_SHA = 'f611ec714e316a90bcb1014455b927c439a30f77494ba5cc2f213bf7aaf55b74'


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid relative path")
    path = Path(name)
    need(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
         "Unsafe or noncanonical relative path")
    return path


def load_helper(packet, name):
    spec = importlib.util.spec_from_file_location("r64_eleven_boundary_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def load_original36(packet):
    path = packet / "original36/run_gate.py"
    need(regular(path) and digest(path) == ORIGINAL36_CONTROLLER_SHA,
         "Original thirty-six-input validator differs")
    spec = importlib.util.spec_from_file_location("r64_seventh_original36", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    need(module.SCOPE == {"accepted_inputs": 36, "new_modules": 1,
                          "new_endpoints": 1, "native_stages": 3}
         and module.EXACT_TARGETS == ((FIVE_NINE, FIVE_NINE_SOURCE_SHA, FIVE_NINE_AUDIT_SHA),)
         and module.LIMITS == LIMITS and module.RUNTIME_SHA == RUNTIME_SHA
         and module.RUNTIME_RECORD_SHA == RUNTIME_RECORD_SHA
         and module.ORIGINAL35_CONTROLLER_SHA == ORIGINAL35_CONTROLLER_SHA,
         "Historical accepted36 validator constants differ")
    return module


def validate_five_nine_component(packet, pins, helper, old_pins, old_manifest, old_modules, old_graph):
    root = packet / "accepted_five_nine"
    run = read_json(root / "run.json")
    outcome = read_json(root / "OUTCOME.json")
    export = read_json(root / "EXPORT_MANIFEST.json")
    intake = read_json(root / "intake.json")
    old_intake = read_json(root / "original35-intake.json")
    target = {"module": FIVE_NINE, "status": "passed", "source_sha256": FIVE_NINE_SOURCE_SHA,
              "audit_sha256": FIVE_NINE_AUDIT_SHA, "object_sha256": FIVE_NINE_OBJECT_SHA,
              "trace_sha256": None, "canonical_replay_key": None,
              "endpoint_axioms": {FIVE_NINE_ENDPOINT: ["propext", "Classical.choice", "Quot.sound"]}}
    need(digest(root / "run.json") == FIVE_NINE_RUN_SHA
         and digest(root / "OUTCOME.json") == FIVE_NINE_OUTCOME_SHA
         and digest(root / "EXPORT_MANIFEST.json") == FIVE_NINE_EXPORT_SHA
         and digest(root / "intake.json") == FIVE_NINE_INTAKE_SHA
         and digest(root / "original35-intake.json") == FIVE_NINE_OLD_INTAKE_SHA
         and run["schema"] == "p196-r64-five-nine-scalar-repair-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == FIVE_NINE_BOOTSTRAP
         and run["pins_sha256"] == digest(packet / "original36/gate_pins.json")
         and run["scope"] == old_pins["new_scope"] and run["targets"] == [target]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == 0
         and run["old_middle_source_compilations"] == run["old_middle_replays"] == 0
         and run["canonical_activation"] is False,
         "Original accepted FiveNine run or component identity differs")
    need(outcome["status"] == "ACCEPTED_EXACT_ONE_ENDPOINT"
         and outcome["original"]["run_id"] == 51848233433
         and outcome["original"]["job_id"] == 160294702591
         and outcome["original"]["run_attempt"] == 1
         and outcome["original"]["head_sha"] == FIVE_NINE_BOOTSTRAP
         and outcome["scope"] == old_pins["new_scope"]
         and outcome["endpoint"] == FIVE_NINE_ENDPOINT
         and outcome["original_binders"] == 19 and outcome["original_premises"] == 16
         and outcome["source"] == {"bytes": 19544, "sha256": FIVE_NINE_SOURCE_SHA}
         and outcome["audit"] == {"bytes": 1869, "sha256": FIVE_NINE_AUDIT_SHA}
         and outcome["object"]["bytes"] == FIVE_NINE_OBJECT_BYTES
         and outcome["object"]["sha256"] == FIVE_NINE_OBJECT_SHA
         and outcome["object"]["hosted_git_blob"] == "159e5318b437c4e6d2bde82836c76c0c242f5117"
         and outcome["axioms"] == target["endpoint_axioms"]
         and outcome["original_trace_sha256"] is None
         and outcome["original_canonical_replay_key"] is None,
         "Original FiveNine outcome identity differs")
    need(run["runtime"] == old_pins["runtime"] == pins["runtime"]
         and run["accepted_import_count"] == 36 and run["original35_count"] == 35
         and run["accepted_middle_count"] == 1 and run["accepted91_count"] == 0
         and run["original_acceptance_authority"] == old_manifest["authority"]
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True and run["version_probes"] == 0
         and run["source_graph"] == {**old_graph, FIVE_NINE: [MIDDLE]},
         "Original36 source graph, runtime or unknown-field authority differs")
    expected_old = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                    for n, r in old_modules.items()}
    need(run["accepted_import_snapshot"] == expected_old
         and {n: r["object_sha256"] for n, r in run["accepted_import_links"].items()} == expected_old
         and run["intake_sha256"] == FIVE_NINE_INTAKE_SHA
         and intake["schema"] == "p196-r64-five-nine-accepted36-intake-v1"
         and intake["status"] == "passed" and intake["object_snapshot"] == expected_old
         and intake["manifest_sha256"] == digest(packet / "original36/accepted_imports.json")
         and intake["native_commands_run"] == intake["middle_compilations"] == intake["middle_replays"] == 0
         and intake["canonical_key_updates"] == 0 and intake["original_trace_key_fields_preserved"] is True
         and intake["original35_intake_sha256"] == FIVE_NINE_OLD_INTAKE_SHA
         and old_intake["status"] == "passed" and old_intake["native_commands_run"] == 0,
         "Original FiveNine did not use the exact unchanged accepted36 intake")
    intake_rows = {r["module"]: r for r in intake["modules"]}
    need(len(intake["modules"]) == len(intake_rows) == 36 and set(intake_rows) == set(old_modules),
         "Original36 intake module inventory differs")
    for name, row in old_modules.items():
        actual = intake_rows[name]
        need(actual["imports"] == row["imports"]
             and actual["source_sha256"] == row["source"]["sha256"]
             and actual["source_bytes"] == row["source"]["bytes"]
             and actual["object_sha256"] == row["object"]["sha256"]
             and actual["object_bytes"] == row["object"]["bytes"]
             and actual["source_provider"] == row["source"]
             and actual["object_provider"] == row["object"]
             and actual["original_acceptance"] == row["original_acceptance"],
             "Original accepted source/object/provider/key boundary differs: " + name)
    original35 = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                  for n, r in old_modules.items() if n != MIDDLE}
    need(intake["original35_object_snapshot"] == run["original35_import_snapshot"] ==
         old_intake["object_snapshot"] == original35,
         "Original35 full-root identity differs")
    object_rel = helper.module_path(FIVE_NINE, ".olean").as_posix()
    flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    need([(s["module"], s["stage"], s["returncode"]) for s in run["stages"]] ==
         [(FIVE_NINE, stage, 0) for stage in ("compile", "official_replay", "imported_audit")],
         "Original accepted three-stage order differs")
    for row in run["stages"]:
        log = root / "logs" / row["log"]
        need(regular(log) and digest(log) == row["log_sha256"] and row["status"] == "passed"
             and isinstance(row["seconds"], (int, float)) and 0 <= row["seconds"] <= 1201,
             "Original complete log, result or resource receipt differs")
        if row["stage"] == "compile":
            need(row["command"] == [compiler, *flags, "-o",
                 "/home/runner/work/_temp/r64-five-nine-scalar-native/objects/" + object_rel,
                 helper.module_path(FIVE_NINE, ".lean").as_posix()],
                 "Original compile command differs")
        elif row["stage"] == "official_replay":
            need(row["command"] == [checker, FIVE_NINE], "Original same-object replay differs")
        else:
            need(row["command"] == [compiler, *flags, "Audits/OuterElevenFiveNineFuture.lean"],
                 "Original full-type audit command differs")
    for pc in [s["postcheck"] for s in run["stages"]] + [run["latest_postcheck"]]:
        runtime = pc["runtime"]
        need(pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 36
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 36}
             and pc["original35_objects"] == {"status": "passed", "count": 35}
             and pc["new_object_hashes"] == {object_rel: FIVE_NINE_OBJECT_SHA}
             and runtime["status"] == "passed" and runtime["manifest_sha256"] == RUNTIME_SHA
             and runtime["actual_entries"] == 5151 and runtime["declared_records"] == 5145
             and runtime["declared_regular_files"] == 4672
             and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and runtime["missing"] == runtime["extra"] == runtime["changed"] == [],
             "Original same-object, both-root, mode or full-runtime postcheck failed")
    need(helper.parse_axioms((root / "logs/OuterElevenFiveNineFuture.imported_audit.log").read_text(),
                             old_pins["targets"][0]) == target["endpoint_axioms"],
         "Actual accepted FiveNine standard axioms differ")
    expected_files = {
        "OuterElevenFiveNineFuture.lean": (19544, FIVE_NINE_SOURCE_SHA,
            "r64-five-nine-scalar-native/lean/" + helper.module_path(FIVE_NINE, ".lean").as_posix()),
        "ImportedAudit.lean": (1869, FIVE_NINE_AUDIT_SHA,
            "r64-five-nine-scalar-native/lean/Audits/OuterElevenFiveNineFuture.lean"),
        "OuterElevenFiveNineFuture.olean": (FIVE_NINE_OBJECT_BYTES, FIVE_NINE_OBJECT_SHA,
            "r64-five-nine-scalar-native/objects/" + object_rel),
        "run.json": (44302, FIVE_NINE_RUN_SHA, "r64-five-nine-scalar-native/evidence/run.json"),
        "intake.json": (157681, FIVE_NINE_INTAKE_SHA,
            "r64-five-nine-scalar-native/evidence/imports/intake.json"),
        "original35-intake.json": (166424, FIVE_NINE_OLD_INTAKE_SHA,
            "r64-five-nine-scalar-native/evidence/imports/original35/intake.json")}
    for name, (size, sha, member) in expected_files.items():
        need(regular(root / name) and (root / name).stat().st_size == size
             and digest(root / name) == sha and export["members"][member] == {"bytes": size, "sha256": sha},
             "Original accepted payload or export identity differs: " + name)
    for name in ("OuterElevenFiveNineFuture.lean", "ImportedAudit.lean"):
        role = "source" if name.endswith("Future.lean") else "audit"
        need((root / name).read_bytes() == (packet / "original36" / old_pins["targets"][0][role + "_file"]).read_bytes(),
             "Accepted source/audit differs from actual bootstrap")
    raw_object = (root / "OuterElevenFiveNineFuture.olean").read_bytes()
    need(hashlib.sha1(b"blob " + str(len(raw_object)).encode() + b"\0" + raw_object).hexdigest() ==
         "159e5318b437c4e6d2bde82836c76c0c242f5117"
         and helper.imports((root / "OuterElevenFiveNineFuture.lean").read_text()) == [MIDDLE],
         "Hosted accepted object Git identity or source imports differ")
    return target


def validate_accepted37(packet, pins, helper, restore, baseline):
    original = packet / "original36"
    old_pins = read_json(original / "gate_pins.json")
    actual = {p.relative_to(original).as_posix() for p in original.rglob("*") if p.is_file()}
    need(actual == set(old_pins["files"]) | {"gate_pins.json"}, "Archived accepted36 inventory differs")
    for name, sha in old_pins["files"].items():
        need(pins["files"].get("original36/" + name) == sha
             and regular(original / relative(name)) and digest(original / name) == sha,
             "Archived actual36 bootstrap pin differs: " + name)
    old_review = read_json(original / "INDEPENDENT_CONTROL_REVIEW.json")
    need(old_pins["enabled"] is True and old_pins["new_scope"] == baseline.SCOPE
         and old_pins["limits"] == LIMITS and old_pins["runtime"] == pins["runtime"]
         and old_review["status"] == "PASS_FIVE_NINE_SCALAR_REPAIR36_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == baseline.SCOPE and old_review["approved_limits"] == LIMITS
         and old_review["approved_code_sha256"] == {n: old_pins["files"][n] for n in baseline.CODE}
         and old_review["approved_immutable_input_sha256"] ==
             {n: s for n, s in old_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_review["approved_workflow_sha256"] == old_pins["files"]["WORKFLOW.yml"]
         and old_review["approved_input_handoff_sha256"] == old_pins["files"]["INPUTS36_HANDOFF.json"]
         and old_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
             "sha256": old_pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]}
         and old_pins["closure"] == {"file": "accepted_imports.json", "sha256": old_pins["files"]["accepted_imports.json"],
             "expected_import_count": 36}, "Genuine accepted36 control/input authority changed")
    original35 = baseline.load_original35(original)
    old_handoff, old_manifest, old_modules, old_graph = baseline.validate_accepted36(
        original, old_pins, helper, restore, original35)
    accepted = validate_five_nine_component(packet, pins, helper, old_pins, old_manifest, old_modules, old_graph)
    handoff = read_json(packet / "INPUTS37_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    expected_five_nine = {
        "module": FIVE_NINE, "imports": [MIDDLE],
        "source": {"kind": "packet_file", "file": "accepted_five_nine/OuterElevenFiveNineFuture.lean",
                   "bytes": 19544, "sha256": FIVE_NINE_SOURCE_SHA, "original_mode": None},
        "object": {"kind": "packet_file", "file": "accepted_five_nine/OuterElevenFiveNineFuture.olean",
                   "bytes": FIVE_NINE_OBJECT_BYTES, "sha256": FIVE_NINE_OBJECT_SHA,
                   "hosted_git_blob": "159e5318b437c4e6d2bde82836c76c0c242f5117", "original_mode": None},
        "original_acceptance": {
            "cohort": "ORIGINAL_FIVE_NINE_ACCEPTED_51848233433_1", "evidence_commit": FIVE_NINE_EVIDENCE,
            "source_commit": FIVE_NINE_BOOTSTRAP, "run": 51848233433, "attempt": 1,
            "run_receipt_sha256": FIVE_NINE_RUN_SHA, "accepted_target": accepted,
            "original_batch_status": "passed", "trace_provider": None,
            "original_provider_replay_key": None, "canonical_acceptance_key": None,
            "new_ledger_membership": False, "current_install_mode": 292,
            "mode_qualification": "Original mode is not asserted from the export manifest;0444 is current normalization only."}}
    expected_rows = sorted(old_manifest["imports"] + [expected_five_nine], key=lambda r: r["module"])
    expected_authority = {
        "handoff_sha256": digest(packet / "INPUTS37_HANDOFF.json"),
        "original36_manifest_sha256": digest(original / "accepted_imports.json"),
        "original36_handoff_sha256": digest(original / "INPUTS36_HANDOFF.json"),
        "five_nine_run_sha256": FIVE_NINE_RUN_SHA, "five_nine_outcome_sha256": FIVE_NINE_OUTCOME_SHA,
        "five_nine_export_sha256": FIVE_NINE_EXPORT_SHA, "five_nine_intake_sha256": FIVE_NINE_INTAKE_SHA,
        "restoration": "Unchanged archived accepted36 validator/restoration, then exact readonly current37 data copies; no old proof execution."}
    need(handoff["schema"] == "p196-r64-five-nine-seventh-accepted37-handoff-v1"
         and handoff["scope"] == SCOPE
         and handoff["original36_manifest_sha256"] == digest(original / "accepted_imports.json")
         and handoff["original36_handoff_sha256"] == digest(original / "INPUTS36_HANDOFF.json")
         and handoff["original36_authority"] == old_manifest["authority"]
         and handoff["accepted_five_nine"] == expected_five_nine
         and handoff["five_nine_reexecution"] is False
         and manifest["schema"] == "p196-r64-five-nine-seventh-accepted37-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == expected_rows
         and manifest["providers"] == old_manifest["providers"]
         and manifest["records"] == old_manifest["records"] == []
         and manifest["project_prefixes"] == old_manifest["project_prefixes"]
         and manifest["standard_imports"] == old_manifest["standard_imports"]
         and manifest["accepted_roots"] == [FIVE_NINE]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["old_source_compilations"] == manifest["old_replays"] == manifest["canonical_key_updates"] == 0
         and manifest["authority"] == expected_authority,
         "Exact accepted36-plus-FiveNine data boundary differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(modules) == 37 and set(modules) == set(old_modules) | {FIVE_NINE}
         and graph == {**old_graph, FIVE_NINE: [MIDDLE]}
         and closure["scope"] == SCOPE and closure["accepted_graph"] == graph
         and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["total_nodes"] == 38 and closure["accepted_project_edges"] == 66
         and closure["total_project_edges"] == 67 and closure["standard_edges"] == 5
         and sum(helper.project(d) for ds in graph.values() for d in ds) == 66
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 67
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact accepted37-plus-one source graph differs")
    seen, active = set(), set()
    def visit(name):
        if not helper.project(name):
            need(name == "Std", "Unexpected external import")
            return
        need(name in full_graph and name not in active, "Missing or cyclic project import")
        if name in seen:
            return
        active.add(name)
        for dep in full_graph[name]:
            visit(dep)
        active.remove(name)
        seen.add(name)
    visit(EXACT_TARGETS[0][0])
    need(seen == set(full_graph) and closure["all_reachable"] is True
         and closure["acyclic"] is True and closure["missing"] == [], "Unreachable input or target")
    return handoff, manifest, modules, graph


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [], "Disabled or changed native scope/resources")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
         "Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS37_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json", "source_provenance/PUBLIC_API_TYPES.json",
        "accepted_five_nine/OuterElevenFiveNineFuture.lean", "accepted_five_nine/ImportedAudit.lean",
        "accepted_five_nine/OuterElevenFiveNineFuture.olean", "accepted_five_nine/run.json",
        "accepted_five_nine/OUTCOME.json", "accepted_five_nine/EXPORT_MANIFEST.json",
        "accepted_five_nine/intake.json", "accepted_five_nine/original35-intake.json", "original36/gate_pins.json"}
    need(required.issubset(files), "Missing frozen immutable authorities")
    actual = set()
    for path in packet.rglob("*"):
        need(not path.is_symlink(), "Linked packet entry")
        if path.is_file():
            actual.add(path.relative_to(packet).as_posix())
    need(actual == set(files) | {"gate_pins.json"}, "Unlisted or missing packet file")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(re.fullmatch("[0-9a-f]{64}", expected) is not None and regular(path)
             and digest(path) == expected, "Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name, value in EXACT_HELPERS.items())
         and files["original36/run_gate.py"] == ORIGINAL36_CONTROLLER_SHA
         and files["original36/original35/run_gate.py"] == ORIGINAL35_CONTROLLER_SHA,
         "Previously accepted validators changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1 and review.get("status") ==
         "PASS_FIVE_NINE_SEVENTH37_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS37_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
              "sha256": files["accepted_imports.json"], "expected_import_count": 37},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen" and claim.get("fence") == 3
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and pins.get("native_task_fence") == 3, "Exact owned task/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS)
         and len(targets) == 1, "Exact one new source/audit pair differs")
    target = targets[0]
    endpoint = EXACT_ENDPOINTS[target["module"]]
    need(target["endpoints"] == [endpoint] and target["audit_print_names"] == {endpoint: endpoint}
         and target["source_imports"] == [FIVE_NINE] and target["audit_imports"] == [target["module"]],
         "Selected single endpoint/dependency mapping differs")
    for role in ("source", "audit"):
        path = packet / relative(target[role + "_file"])
        need(files[target[role + "_file"]] == target[role + "_sha256"]
             and helper.imports(path.read_text()) == target[role + "_imports"],
             "Selected source/audit bytes or imports differ")
    source = (packet / target["source_file"]).read_text()
    audit = (packet / target["audit_file"]).read_text()
    source_review = read_json(packet / "source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json")
    source_bindings = read_json(packet / "source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json")
    need(files["source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json"] == SOURCE_REVIEW_SHA
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == "526cf36166337259f0cc64c71f959fdff0282453"
         and source_review["source"]["sha256"] == target["source_sha256"]
         and source_review["audit"]["sha256"] == target["audit_sha256"]
         and source_review["endpoint"] == endpoint
         and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and source_review["static_verification"]["companion"]["sha256"] == SOURCE_BINDINGS_SHA,
         "Genuine complete current source review differs")
    need(files["source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json"] == SOURCE_BINDINGS_SHA
         and isinstance(source_bindings, dict)
         and source_bindings["candidate"] == source_review["candidate"]
         and source_bindings["complete_candidate_source"] == source
         and source_bindings["complete_literal_audit"] == audit
         and source_review["full_type_preservation"]["public_binders"] == 19
         and source_review["full_type_preservation"]["public_premises"] == 16
         and source_review["full_type_preservation"]["literal_audit_bytes"] == len(audit.encode())
         and source_review["full_type_preservation"]["literal_audit_sha256"] == target["audit_sha256"],
         "Genuine independent binding body differs")
    api = read_json(packet / "source_provenance/PUBLIC_API_TYPES.json")
    short = endpoint.split(".")[-1]
    start = source.index("theorem " + short + "\n") + len("theorem " + short + "\n")
    literal = source[start:source.index(":= by", start)].rstrip()
    audit_literal = audit[audit.index("example\n") + len("example\n"):audit.index(" :=\n")].rstrip()
    predicate_header = "def FiveNineSeventhSupport (p x q : Nat) : Prop :=\n"
    predicate = source.split(predicate_header, 1)[1].split("\n\n", 1)[0]
    expansions = {"p": "(Q (columnSum d L) L 5)", "x": "(columnSum d L 6)",
                  "q": "(Q (columnSum d L) L 6)"}
    expanded = re.sub(r"\b(p|x|q)\b", lambda m: expansions[m.group(0)], predicate)
    prior = (packet / "accepted_five_nine/OuterElevenFiveNineFuture.lean").read_text()
    prior_short = FIVE_NINE_ENDPOINT.split(".")[-1]
    prior_start = prior.index("theorem " + prior_short + "\n") + len("theorem " + prior_short + "\n")
    prior_binders = prior[prior_start:prior.index(" :\n", prior_start) + 2]
    endpoint_rows = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(api["module"] == target["module"] and api["endpoint"] == endpoint
         and api["binders"] == 19 and api["premises"] == 16
         and api["original_binders"] == prior_binders == source_bindings["extracted_preserved_contract"]["public_binder_text"] + " :"
         and literal == api["source_type"].replace(
             "    FiveNineSeventhSupport (", "    FiveNineSeventhSupport\n      (", 1)
         and predicate == api["conclusion_predicate"]
         and audit_literal == api["literal_expanded_type"] == prior_binders + "\n" + expanded
         and audit_literal == source_bindings["extracted_preserved_contract"]["audit_literal_type"]
         and len(endpoint_rows) == 1 and endpoint_rows[0]["endpoint"] == endpoint
         and endpoint_rows[0]["source_type"] == literal
         and endpoint_rows[0]["literal_type"] == audit_literal
         and endpoint_rows[0]["full_literal_audit"] == audit
         and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == [endpoint]
         and len(re.findall(r"(?m)^theorem ", source)) == 1
         and not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac", source),
         "Original19/16 contract, exact predicate expansion or full audit differs")
    baseline = load_original36(packet)
    handoff, manifest, modules, graph = validate_accepted37(packet, pins, helper, restore, baseline)
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and files["runtime_manifest.json"] == RUNTIME_SHA, "Exact full runtime differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def restore_and_bind37(packet, cache_root, import_root, original36_root, old_import_root,
                       evidence_root, handoff, manifest, modules, helper, restore, frozen):
    baseline = load_original36(packet)
    old_packet = packet / "original36"
    old_pins = read_json(old_packet / "gate_pins.json")
    original35 = baseline.load_original35(old_packet)
    old_handoff, old_manifest, old_modules, _ = baseline.validate_accepted36(
        old_packet, old_pins, helper, restore, original35)
    old_evidence = evidence_root / "original36"
    original36_snapshot, _, old_intake, original35_snapshot = baseline.restore_and_bind36(
        old_packet, cache_root, original36_root, old_import_root, old_evidence,
        old_handoff, old_manifest, old_modules, helper, restore, frozen)
    need(not import_root.exists() and not import_root.is_symlink(), "Current37 import root must be fresh")
    import_root.mkdir(parents=True, exist_ok=False)
    snapshot, plan, intake_rows = {}, {}, []
    old_by_name = {r["module"]: r for r in old_intake["modules"]}
    for name, row in old_modules.items():
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        restore.copy_exact(old_evidence / helper.module_path(name, ".lean"), source,
                           row["source"]["sha256"], row["source"]["bytes"])
        restore.copy_exact(original36_root / helper.module_path(name, ".olean"), obj,
                           row["object"]["sha256"], row["object"]["bytes"])
        intake_rows.append(dict(old_by_name[name], source_path=str(source), object_path=str(obj)))
        frozen[str(source)] = row["source"]["sha256"]
        frozen[str(original36_root / helper.module_path(name, ".olean"))] = row["object"]["sha256"]
        key = helper.module_path(name, ".olean").as_posix()
        snapshot[key] = row["object"]["sha256"]
        plan[key] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
    row = modules[FIVE_NINE]
    source = evidence_root / helper.module_path(FIVE_NINE, ".lean")
    obj = import_root / helper.module_path(FIVE_NINE, ".olean")
    restore.copy_exact(packet / row["source"]["file"], source, FIVE_NINE_SOURCE_SHA, 19544)
    restore.copy_exact(packet / row["object"]["file"], obj, FIVE_NINE_OBJECT_SHA, FIVE_NINE_OBJECT_BYTES)
    need(stat.S_IMODE(obj.stat().st_mode) == stat.S_IMODE(source.stat().st_mode) == 0o444
         and helper.imports(source.read_text()) == row["imports"],
         "Current FiveNine readonly mode or source import differs")
    key = helper.module_path(FIVE_NINE, ".olean").as_posix()
    snapshot[key] = FIVE_NINE_OBJECT_SHA
    plan[key] = {"target": str(obj), "object_sha256": FIVE_NINE_OBJECT_SHA}
    frozen[str(source)] = FIVE_NINE_SOURCE_SHA
    intake_rows.append({"module": FIVE_NINE, "imports": row["imports"],
        "source_path": str(source), "source_sha256": FIVE_NINE_SOURCE_SHA, "source_bytes": 19544,
        "object_path": str(obj), "object_sha256": FIVE_NINE_OBJECT_SHA, "object_bytes": FIVE_NINE_OBJECT_BYTES,
        "source_provider": row["source"], "object_provider": row["object"],
        "original_acceptance": row["original_acceptance"],
        "original_source_mode": None, "original_object_mode": None, "current_normalized_mode": 292})
    need(len(snapshot) == len(plan) == len(intake_rows) == 37
         and set(snapshot) == set(helper.module_path(n, ".olean").as_posix() for n in modules),
         "Exact current37 intake inventory differs")
    restore.freeze_imports(import_root)
    need(restore.verify_unchanged(import_root, snapshot)
         and restore.verify_unchanged(original36_root, original36_snapshot)
         and restore.verify_unchanged(old_import_root, original35_snapshot),
         "Current37 or either original object root/mode changed during data copy")
    intake = {"schema": "p196-r64-five-nine-seventh-accepted37-intake-v1", "status": "passed",
        "native_commands_run": 0, "old_source_compilations": 0, "old_replays": 0,
        "five_nine_compilations": 0, "five_nine_replays": 0,
        "modules": sorted(intake_rows, key=lambda r: r["module"]), "object_snapshot": snapshot,
        "original36_intake_sha256": digest(old_evidence / "intake.json"),
        "original36_object_snapshot": original36_snapshot, "original35_object_snapshot": original35_snapshot,
        "manifest_sha256": digest(packet / "accepted_imports.json"),
        "five_nine_object_sha256": FIVE_NINE_OBJECT_SHA, "five_nine_object_bytes": FIVE_NINE_OBJECT_BYTES,
        "five_nine_original_modes": None, "five_nine_current_mode": 292,
        "original_trace_key_fields_preserved": True, "canonical_key_updates": 0}
    restore.write_json(evidence_root / "intake.json", intake)
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return snapshot, plan, intake, original36_snapshot, original35_snapshot


def main():
    need(len(sys.argv) in (3, 4), "Usage: run_gate.py PACKET NEW_WORK_DIRECTORY [--check]")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = read_json(packet / "gate_pins.json")
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)
    if len(sys.argv) == 4:
        need(sys.argv[3] == "--check", "Unknown preflight-only argument")
        print(json.dumps({"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0}), flush=True)
        return 0
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
    old_import_root = import_root.with_name(import_root.name + "-original35")
    original36_root = import_root.with_name(import_root.name + "-original36")
    roots = (work, import_root, original36_root, old_import_root, cache_root, packet, runtime_root)
    need(all(p.resolve() == p for p in roots), "Physical roots must be canonical")
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]), "Input/runtime/work roots must be disjoint")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"schema": SCHEMA + "-receipt", "status": "running",
              "source_commit": os.environ.get("GITHUB_SHA"), "pins_sha256": digest(packet / "gate_pins.json"),
              "targets": [], "stages": [], "native_processes_started": 0,
              "old_source_compilations": 0, "old_replays": 0, "canonical_key_updates": 0,
              "canonical_activation": False, "scope": SCOPE}
    plan, objects, runtime_context, frozen_modes = None, {}, None, {}
    old_snapshot = None
    original36_snapshot = None

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        result["original35_objects"] = {"status": "passed" if restore.verify_unchanged(old_import_root, old_snapshot) else "failed", "count": len(old_snapshot)}
        result["original36_objects"] = {"status": "passed" if restore.verify_unchanged(original36_root, original36_snapshot) else "failed", "count": len(original36_snapshot)}
        if (result["restored_objects"]["status"] != "passed"
                or result["original35_objects"]["status"] != "passed"
                or result["original36_objects"]["status"] != "passed"):
            result["status"] = "failed"
        result["mode_failures"] = [name for name, mode in frozen_modes.items()
                                  if not Path(name).is_file() or stat.S_IMODE(Path(name).stat().st_mode) != mode]
        if result["mode_failures"]:
            result["status"] = "failed"
        if runtime_context is not None:
            result["runtime"] = helper.verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
        record["latest_postcheck"] = result
        save()
        need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")
        return result

    save()
    try:
        evidence_root = output / "imports"
        snapshot, plan, intake, original36_snapshot, old_snapshot = restore_and_bind37(
            packet, cache_root, import_root, original36_root, old_import_root, evidence_root,
            handoff, manifest, modules, helper, restore, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), original35_count=35, original36_count=36,
                      accepted91_count=0, accepted_middle_count=1, accepted_five_nine_count=1,
                      original35_import_root=str(old_import_root), original35_import_snapshot=old_snapshot,
                      original36_import_root=str(original36_root), original36_import_snapshot=original36_snapshot,
                      old_middle_source_compilations=0, old_middle_replays=0,
                      old_five_nine_source_compilations=0, old_five_nine_replays=0,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(evidence_root / "intake.json"),
                      original_acceptance_authority=manifest["authority"],
                      original_compiler_binary_sha256=None, original_full_std_inventory=None,
                      original_unknown_runtime_fields_preserved=True)
        helper.install_links(object_root, plan)
        for target in targets:
            source = source_root / helper.module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / target["source_file"], source)
            shutil.copyfile(packet / target["audit_file"], audit)
            frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_GLOBAL39_CHECKER"]).resolve(strict=True)
        runtime = pins["runtime"]
        need(sysroot == runtime_root / "toolchain"
             and checker == runtime_root / "checker/.lake/build/bin/lean4checker",
             "Compiler/checker are outside the exact exported runtime")
        for path, expected in ((compiler, runtime["compiler_sha256"]),
                               (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
                               (checker, runtime["checker_binary_sha256"])):
            need(regular(path) and digest(path) == expected, "Pinned compiler/library/checker differs")
            frozen[str(path)] = expected
        runtime_context = helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)
        record["runtime_inventory_before_native"] = helper.verify_runtime_inventory(*runtime_context)
        need(record["runtime_inventory_before_native"]["status"] == "passed",
             "Full runtime inventory failed before any native process")
        frozen_modes = {name: stat.S_IMODE(Path(name).stat().st_mode) for name in frozen}
        frozen_modes.update({str(import_root / helper.module_path(n, ".olean")): 0o444 for n in modules})
        project_path = str(object_root)
        env = dict(os.environ, LEAN_PATH=project_path, LEAN_NUM_THREADS="1")
        record.update(lean_path=project_path, project_lean_roots=[project_path],
                      runtime=runtime, version_probes=0)
        postcheck()
        limits = helper.limits
        WALL_SECONDS = helper.WALL_SECONDS
        rel = helper.rel

        def stage(target, stage_name, command, new_object=None):
            label = target["module"].split(".")[-1] + "." + stage_name
            log = output / (label + ".log")
            row = {"module": target["module"], "stage": stage_name, "command": command,
                   "cwd": str(source_root), "log": log.name, "status": "running"}
            record["stages"].append(row)
            record["native_launch_attempts"] = record.get("native_launch_attempts", 0) + 1
            save()
            started = time.monotonic()
            try:
                with log.open("wb") as stream:
                    proc = subprocess.Popen(command, cwd=source_root, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, preexec_fn=limits)
                    record["native_processes_started"] += 1
                    save()
                    try:
                        row["returncode"] = proc.wait(timeout=WALL_SECONDS)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        row["returncode"] = 124
                        row["timeout"] = True
            except OSError as exc:
                row["status"], row["returncode"] = "launch_failed", None
                row["launch_error"] = str(exc)
                row["seconds"] = time.monotonic() - started
                row["log_sha256"] = digest(log)
                save()
                postcheck()
                raise
            row["seconds"] = time.monotonic() - started
            row["log_sha256"] = digest(log)
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            if new_object is not None and row["returncode"] == 0:
                path = object_root / rel(new_object)
                if not regular(path):
                    raise RuntimeError("Compiler succeeded without the required regular object")
                objects[new_object] = digest(path)
            row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)
            save()
            print(json.dumps(row), flush=True)
            if row["returncode"] != 0:
                raise RuntimeError("Actual stage failure: " + label)
            return log

        flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for target in targets:
            name = target["module"]
            relative_object = helper.module_path(name, ".olean").as_posix()
            obj = object_root / relative(relative_object)
            obj.parent.mkdir(parents=True, exist_ok=True)
            need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")
            stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                     helper.module_path(name, ".lean").as_posix()], relative_object)
            same_hash = objects[relative_object]
            stage(target, "official_replay", [str(checker), name])
            need(digest(obj) == same_hash, "Same-object replay identity changed")
            log = stage(target, "imported_audit", [str(compiler), *flags, "Audits/" + name.split(".")[-1] + ".lean"])
            axioms = helper.parse_axioms(log.read_text(), target)
            need(len(axioms) == 1, "Exact one-endpoint target audit differs")
            need(digest(obj) == same_hash, "Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed", "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"], "object_sha256": same_hash,
                                      "trace_sha256": None, "canonical_replay_key": None,
                                      "endpoint_axioms": axioms})
            postcheck()
        need(len(record["targets"]) == 1 and len(record["stages"]) == 3
             and record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3
             and len(objects) == 1 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 1
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact one-module/one-endpoint/three-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the one new FiveNine seventh-support full-type endpoint; original35, accepted Middle and accepted FiveNine objects are unchanged inputs, with no old proof execution, canonical ledger/key or main publication."
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = helper.check_state(object_root, plan, objects, frozen)
                record["failure_import_modes"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed"}
                record["failure_original35_modes"] = {"status": "passed" if restore.verify_unchanged(old_import_root, old_snapshot) else "failed"}
                record["failure_original36_modes"] = {"status": "passed" if restore.verify_unchanged(original36_root, original36_snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
