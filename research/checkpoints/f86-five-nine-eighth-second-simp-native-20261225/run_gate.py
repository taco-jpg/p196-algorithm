#!/usr/bin/env python3
"""One new FiveNine eighth-column target; accepted38 are restored strictly as original data."""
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
SCHEMA = "p196-r64-five-nine-eighth-native-v1"
EXACT_TARGETS = (("P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthSecondSupport", "f076fb1d3fd3ac6a575832e3d872d12a454c4df631ee4e1b728b630f8c4f1d35", "8f82357f5d351179d7ba1426f0d887803ff5066eeecc4b97ce5ce1c4a2f1cad3"),)
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthSecondSupport":"P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthSecondSupport.actual196_0001000_eleven_five_nine_eighth_second_support"}
TASK = "p196-r64-five-nine-eighth-second-native-38-1-1"
BRANCH = "research/f86-five-nine-eighth-second-simp-native-20261225"
SCOPE = {"accepted_inputs":38,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original37/run_gate.py", "original37/original36/run_gate.py", "original37/original36/original35/run_gate.py")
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
SOURCE_REVIEW_SHA = "6f5f14cbb5e3ff473c566cc053cfd872535956ce830422581c29192b0cf57778"
SOURCE_BINDINGS_SHA = "2a01c032f4becd5f0270ae39810ee1d7788d0f41a6359ead6709e133c585d457"

ORIGINAL37_CONTROLLER_SHA = "752b2857588aa9d380e0cb6e35a253981340486a210fd33d0ce753c031a58fc5"
SEVENTH = "P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport"
SEVENTH_ENDPOINT = "P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport.actual196_0001000_eleven_five_nine_seventh_support"
SEVENTH_SOURCE_SHA = "6b3393c4689d0007ead2fb9500e0b1aa4c72e881d800f4b077437b102afa3b4b"
SEVENTH_AUDIT_SHA = "83040f531a997512de1d63a0d102e748a81199361f82cb7744d3405fbecb803c"
SEVENTH_OBJECT_SHA = "5334999956f407c3c0d48694b38b89d34018a75f5ef01fa0c3b4359027b873e2"
SEVENTH_OBJECT_BYTES = 2254064
SEVENTH_OBJECT_GIT = "f32a0ba719ad996bc44aa3040080d768dd159bd6"
SEVENTH_BOOTSTRAP = "ee7eed670dbf3a207bb4f0a8bac183c84365f040"
SEVENTH_EVIDENCE = "435e84209b4311a1f77a254e258ea1d94f17fa50"
SEVENTH_EVIDENCE_ROOT = "original37/actual_51865480080_1"
SEVENTH_ORIGINAL_FILES = {"OBJECT_HOSTING.json":{"bytes":739,"sha256":"87f610a4b658798d534aa7bdc8c2e3736abd88d10ecb20585df329b61d994e89"},"OBJECT_TRANSPORT_INITIAL_FAILURE.json":{"bytes":309,"sha256":"172c50df4729f02fbcd0d51852f76df53fe58fe8de65de3e7d7d196b42012459"},"ORIGINAL_JOB.log":{"bytes":3454608,"sha256":"8c710f6cdbf4a117d721d10c4f2c1c40ef7ea1238a42926ea52d4100e269abd3"},"ORIGINAL_METADATA.json":{"bytes":17274,"sha256":"92e97bb6fe74fafbd716149e2dbdb0e7355608be8b2d382dda53abff1d9e6d2e"},"OUTCOME.json":{"bytes":8776,"sha256":"ba7ff529ec0ef75044aff43eea347c5e823de2107922c71d669a0800f81ba658"},"PROJECTION_BINDINGS.json":{"bytes":6909,"sha256":"1b18ac419f9930c52eeb352db6032a3da7a2261a012b9274dd3843660dd5013f"},"ROOT_CHECKS.json":{"bytes":639575,"sha256":"3d97afb4637a59ab65ae13cf426b472e9222dff99fe1c1f455fe61a4258de487"},"original/r64-five-nine-seventh-bootstrap.log":{"bytes":154,"sha256":"c49b69504e414bc3ff06cfe072e3271d583bf833fc1bc3df3a1faed925d85d21"},"original/r64-five-nine-seventh-native-controller.log":{"bytes":6946,"sha256":"8c7d54bfe9f65b11c9ea66cd723caaf9f61f8b4ddfa434a94b2a898114beb654"},"original/r64-five-nine-seventh-native-export-manifest.json":{"bytes":198655,"sha256":"5ffc2068fd09f46a10355b5df070e896443c9e13ff07c96d415b1a3283b70781"},"original/r64-five-nine-seventh-native/evidence/OuterElevenFiveNineSeventhSupport.compile.log":{"bytes":181,"sha256":"c2672b68ec1ef56980b11411903bd51f661379f22adf2061af3f7bd1159e1dd2"},"original/r64-five-nine-seventh-native/evidence/OuterElevenFiveNineSeventhSupport.imported_audit.log":{"bytes":181,"sha256":"c2672b68ec1ef56980b11411903bd51f661379f22adf2061af3f7bd1159e1dd2"},"original/r64-five-nine-seventh-native/evidence/OuterElevenFiveNineSeventhSupport.official_replay.log":{"bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"original/r64-five-nine-seventh-native/evidence/imports/intake.json":{"bytes":165723,"sha256":"37822b360554da595b9be35b9005540796f5b4437fbef413eb2d6d02f96141b6"},"original/r64-five-nine-seventh-native/evidence/run.json":{"bytes":50650,"sha256":"e89f7e362d3e4fd78058ad19c976702fab10a5292232e4ae31a72063084f9d00"},"original/r64-five-nine-seventh-native/lean/Audits/OuterElevenFiveNineSeventhSupport.lean":{"bytes":2510,"sha256":"83040f531a997512de1d63a0d102e748a81199361f82cb7744d3405fbecb803c"},"original/r64-five-nine-seventh-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.lean":{"bytes":15487,"sha256":"6b3393c4689d0007ead2fb9500e0b1aa4c72e881d800f4b077437b102afa3b4b"},"original/r64-five-nine-seventh-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.olean":{"bytes":2254064,"sha256":"5334999956f407c3c0d48694b38b89d34018a75f5ef01fa0c3b4359027b873e2"},"original/r64-five-nine-seventh-runtime-bootstrap-status.json":{"bytes":790,"sha256":"5e25288a06b681bffbdc32ffac45a67fe54b8c852b3e425c90de51a23c6f524a"},"original/r64-five-nine-seventh-runtime-hydration.json":{"bytes":1324,"sha256":"927f42d70e134f878fb223c90e056fc9775fee9d7c3433b028ccf58bfcba49cc"},"verify_original.py":{"bytes":17759,"sha256":"a6e34e6e478a5a63b9989d36de3728430b5c1a24619895cc7ccec08b55a6fc0b"}}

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


def load_original37(packet):
    path = packet / "original37/run_gate.py"
    need(regular(path) and digest(path) == ORIGINAL37_CONTROLLER_SHA, "Original37 controller differs")
    spec = importlib.util.spec_from_file_location("r64_eighth_original37", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    need(module.SCOPE == {"accepted_inputs": 37, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and module.EXACT_TARGETS == ((SEVENTH, SEVENTH_SOURCE_SHA, SEVENTH_AUDIT_SHA),)
         and module.LIMITS == LIMITS and module.RUNTIME_SHA == RUNTIME_SHA
         and module.RUNTIME_RECORD_SHA == RUNTIME_RECORD_SHA
         and module.ORIGINAL36_CONTROLLER_SHA == ORIGINAL36_CONTROLLER_SHA
         and module.ORIGINAL35_CONTROLLER_SHA == ORIGINAL35_CONTROLLER_SHA,
         "Historical accepted37 constants differ")
    return module


def validate_seventh_component(packet, pins, helper, old_pins, old_manifest, old_modules, old_graph):
    root = packet / SEVENTH_EVIDENCE_ROOT
    data = root / "original/r64-five-nine-seventh-native"
    run = read_json(data / "evidence/run.json")
    outcome = read_json(root / "OUTCOME.json")
    export = read_json(root / "original/r64-five-nine-seventh-native-export-manifest.json")
    intake = read_json(data / "evidence/imports/intake.json")
    target = {"module": SEVENTH, "status": "passed", "source_sha256": SEVENTH_SOURCE_SHA,
              "audit_sha256": SEVENTH_AUDIT_SHA, "object_sha256": SEVENTH_OBJECT_SHA,
              "trace_sha256": None, "canonical_replay_key": None,
              "endpoint_axioms": {SEVENTH_ENDPOINT: ["propext", "Classical.choice", "Quot.sound"]}}
    for name, entry in SEVENTH_ORIGINAL_FILES.items():
        path = root / relative(name)
        need(regular(path) and path.stat().st_size == entry["bytes"] and digest(path) == entry["sha256"],
             "Complete original Seventh body differs: " + name)
        if name.startswith("original/r64-five-nine-seventh-native/"):
            need(export["members"][name[len("original/"):]] == entry, "Original export binding differs: " + name)
    need(run["schema"] == "p196-r64-five-nine-seventh-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == SEVENTH_BOOTSTRAP
         and run["pins_sha256"] == digest(packet / "original37/gate_pins.json")
         and run["scope"] == old_pins["new_scope"] and run["targets"] == [target]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and all(run[k] == 0 for k in ("old_source_compilations", "old_replays", "canonical_key_updates",
                 "old_middle_source_compilations", "old_middle_replays", "old_five_nine_source_compilations",
                 "old_five_nine_replays", "version_probes")) and run["canonical_activation"] is False,
         "Original accepted Seventh execution identity differs")
    need(outcome["status"] == "ACCEPTED_EXACT_ONE_ENDPOINT"
         and outcome["original"]["run_id"] == 51865480080
         and outcome["original"]["job_id"] == 160350096304 and outcome["original"]["run_attempt"] == 1
         and outcome["original"]["head_sha"] == SEVENTH_BOOTSTRAP
         and outcome["scope"] == old_pins["new_scope"] and outcome["module"] == SEVENTH
         and outcome["endpoint"] == SEVENTH_ENDPOINT
         and outcome["original_binders"] == 19 and outcome["original_premises"] == 16
         and outcome["source"]["bytes"] == 15487 and outcome["source"]["sha256"] == SEVENTH_SOURCE_SHA
         and outcome["audit"]["bytes"] == 2510 and outcome["audit"]["sha256"] == SEVENTH_AUDIT_SHA
         and outcome["object"]["bytes"] == SEVENTH_OBJECT_BYTES
         and outcome["object"]["sha256"] == SEVENTH_OBJECT_SHA
         and outcome["object"]["hosted_git_blob"] == SEVENTH_OBJECT_GIT
         and outcome["object"]["raw_full_readback_passed"] is True
         and outcome["axioms"] == target["endpoint_axioms"]
         and outcome["original_trace_sha256"] is None and outcome["original_canonical_replay_key"] is None
         and outcome["original_source_mode"] == outcome["original_object_mode"] == 420
         and outcome["all37_original_inputs_preserved"] is True
         and outcome["original35_and36_roots_preserved"] is True
         and outcome["all5151_runtime_entries_preserved"] is True,
         "Original accepted Seventh full-type/mode/null authority differs")
    need(run["runtime"] == old_pins["runtime"] == pins["runtime"]
         and run["accepted_import_count"] == 37 and run["original35_count"] == 35
         and run["original36_count"] == 36 and run["accepted_middle_count"] == 1
         and run["accepted_five_nine_count"] == 1 and run["accepted91_count"] == 0
         and run["original_acceptance_authority"] == old_manifest["authority"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["source_graph"] == {**old_graph, SEVENTH: [FIVE_NINE]},
         "Original runtime, source graph or unknown provenance differs")
    expected = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"] for n, r in old_modules.items()}
    need(run["accepted_import_snapshot"] == expected
         and {n: r["object_sha256"] for n, r in run["accepted_import_links"].items()} == expected
         and run["intake_sha256"] == digest(data / "evidence/imports/intake.json")
         and intake["schema"] == "p196-r64-five-nine-seventh-accepted37-intake-v1"
         and intake["status"] == "passed" and intake["object_snapshot"] == expected
         and intake["manifest_sha256"] == digest(packet / "original37/accepted_imports.json")
         and all(intake[k] == 0 for k in ("native_commands_run", "five_nine_compilations", "five_nine_replays",
                                         "old_source_compilations", "old_replays", "canonical_key_updates"))
         and intake["original_trace_key_fields_preserved"] is True, "Original accepted37 intake differs")
    rows = {r["module"]: r for r in intake["modules"]}
    need(len(rows) == len(intake["modules"]) == 37 and set(rows) == set(old_modules), "Original intake inventory differs")
    for name, row in old_modules.items():
        actual = rows[name]
        need(actual["imports"] == row["imports"] and actual["original_acceptance"] == row["original_acceptance"]
             and all(actual[role + "_sha256"] == row[role]["sha256"]
                     and actual[role + "_bytes"] == row[role]["bytes"]
                     and actual[role + "_provider"] == row[role] for role in ("source", "object")),
             "Original input identity/provider/trace/key differs: " + name)
    for label, excluded in (("original35", (MIDDLE, FIVE_NINE)), ("original36", (FIVE_NINE,))):
        snapshot = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                    for n, r in old_modules.items() if n not in excluded}
        need(intake[label + "_object_snapshot"] == run[label + "_import_snapshot"] == snapshot,
             "Original complete root differs: " + label)
    object_rel = helper.module_path(SEVENTH, ".olean").as_posix()
    source_rel = helper.module_path(SEVENTH, ".lean").as_posix()
    flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    work = "/home/runner/work/_temp/r64-five-nine-seventh-native"
    commands = [[compiler, *flags, "-o", work + "/objects/" + object_rel, source_rel],
                [checker, SEVENTH], [compiler, *flags, "Audits/OuterElevenFiveNineSeventhSupport.lean"]]
    need([(s["module"], s["stage"], s["returncode"]) for s in run["stages"]] ==
         [(SEVENTH, stage, 0) for stage in ("compile", "official_replay", "imported_audit")],
         "Original three-stage order differs")
    for row, command in zip(run["stages"], commands):
        log = data / "evidence" / row["log"]
        need(regular(log) and digest(log) == row["log_sha256"] and row["status"] == "passed"
             and row["command"] == command and row["cwd"] == work + "/lean"
             and isinstance(row["seconds"], (int, float)) and 0 <= row["seconds"] <= 1201,
             "Original full log, command, result or resource receipt differs")
    for pc in [s["postcheck"] for s in run["stages"]] + [run["latest_postcheck"]]:
        runtime = pc["runtime"]
        need(pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 37
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 37}
             and pc["original35_objects"] == {"status": "passed", "count": 35}
             and pc["original36_objects"] == {"status": "passed", "count": 36}
             and pc["new_object_hashes"] == {object_rel: SEVENTH_OBJECT_SHA}
             and runtime["status"] == "passed" and runtime["manifest_sha256"] == RUNTIME_SHA
             and runtime["actual_entries"] == 5151 and runtime["declared_records"] == 5145
             and runtime["declared_regular_files"] == 4672
             and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and runtime["missing"] == runtime["extra"] == runtime["changed"] == [],
             "Original same-object/full-root/mode/runtime postcheck differs")
    need(helper.parse_axioms((data / "evidence/OuterElevenFiveNineSeventhSupport.imported_audit.log").read_text(),
                            old_pins["targets"][0]) == target["endpoint_axioms"], "Original standard axioms differ")
    for role, name in (("source", "lean/" + source_rel), ("audit", "lean/Audits/OuterElevenFiveNineSeventhSupport.lean")):
        need((data / name).read_bytes() == (packet / "original37" / old_pins["targets"][0][role + "_file"]).read_bytes(),
             "Original accepted source/audit differs from bootstrap")
    raw = (data / "objects" / object_rel).read_bytes()
    need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == SEVENTH_OBJECT_GIT
         and helper.imports((data / "lean" / source_rel).read_text()) == [FIVE_NINE],
         "Original object Git identity or source imports differ")
    return target


def validate_accepted38(packet, pins, helper, restore, baseline):
    original = packet / "original37"
    old_pins = read_json(original / "gate_pins.json")
    actual = {p.relative_to(original).as_posix() for p in original.rglob("*") if p.is_file()}
    preservation = read_json(packet / "BASELINE_PRESERVATION.json")
    need(actual == {r["path"] for r in preservation["original37_files"]} and len(actual) == 753
         and preservation["commit"] == SEVENTH_EVIDENCE
         and preservation["subtree"] == "fdb70e2fe91d50a683c833089404546e765d305e"
         and len(old_pins["files"]) == 731
         and actual - (set(old_pins["files"]) | {"gate_pins.json"}) ==
             {"actual_51865480080_1/" + n for n in SEVENTH_ORIGINAL_FILES},
         "Archived accepted37 bootstrap/evidence inventory differs")
    for row in preservation["original37_files"]:
        path = original / relative(row["path"])
        need(regular(path) and path.stat().st_size == row["bytes"]
             and digest(path) == row["sha256"] == pins["files"].get("original37/" + row["path"]),
             "Complete original37 body differs: " + row["path"])
    for name, sha in old_pins["files"].items():
        need(pins["files"].get("original37/" + name) == sha
             and regular(original / relative(name)) and digest(original / name) == sha,
             "Archived actual37 bootstrap pin differs: " + name)
    old_review = read_json(original / "INDEPENDENT_CONTROL_REVIEW.json")
    need(old_pins["enabled"] is True and old_pins["new_scope"] == baseline.SCOPE
         and old_pins["limits"] == LIMITS and old_pins["runtime"] == pins["runtime"]
         and old_review["status"] == "PASS_FIVE_NINE_SEVENTH37_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == baseline.SCOPE and old_review["approved_limits"] == LIMITS
         and old_review["approved_code_sha256"] == {n: old_pins["files"][n] for n in baseline.CODE}
         and old_review["approved_immutable_input_sha256"] ==
             {n: s for n, s in old_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_review["approved_workflow_sha256"] == old_pins["files"]["WORKFLOW.yml"]
         and old_review["approved_input_handoff_sha256"] == old_pins["files"]["INPUTS37_HANDOFF.json"]
         and old_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
             "sha256": old_pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]}
         and old_pins["closure"] == {"file": "accepted_imports.json", "sha256": old_pins["files"]["accepted_imports.json"],
             "expected_import_count": 37}, "Genuine accepted37 control/input authority changed")
    original36 = baseline.load_original36(original)
    old_handoff, old_manifest, old_modules, old_graph = baseline.validate_accepted37(
        original, old_pins, helper, restore, original36)
    accepted = validate_seventh_component(packet, pins, helper, old_pins, old_manifest, old_modules, old_graph)
    handoff = read_json(packet / "INPUTS38_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    source_union = read_json(packet / "source_packet/ACCEPTED_INPUTS38.json")
    origin = source_union["additional_accepted_component"]
    expected_seventh = dict(origin)
    for role, folder, suffix in (("source", "lean", ".lean"), ("object", "objects", ".olean")):
        expected_seventh[role] = {"kind": "packet_file",
            "file": SEVENTH_EVIDENCE_ROOT + "/original/r64-five-nine-seventh-native/" + folder + "/" +
                    helper.module_path(SEVENTH, suffix).as_posix(),
            "bytes": origin[role]["bytes"], "sha256": origin[role]["sha256"],
            "original_mode": origin[role]["original_mode"], "original_git_provider": origin[role]}
    expected_rows = sorted(old_manifest["imports"] + [expected_seventh], key=lambda r: r["module"])
    expected_authority = {
        "handoff_sha256": digest(packet / "INPUTS38_HANDOFF.json"),
        "original37_manifest_sha256": digest(original / "accepted_imports.json"),
        "original37_handoff_sha256": digest(original / "INPUTS37_HANDOFF.json"),
        "seventh_evidence_commit": SEVENTH_EVIDENCE,
        "seventh_run_sha256": SEVENTH_ORIGINAL_FILES["original/r64-five-nine-seventh-native/evidence/run.json"]["sha256"],
        "seventh_outcome_sha256": SEVENTH_ORIGINAL_FILES["OUTCOME.json"]["sha256"],
        "restoration": "Unchanged archived accepted37 restoration, then exact readonly current38 copies; no old proof execution."}
    need(source_union["accepted_inputs"] == 38 and source_union["original37_records"] == old_manifest["imports"]
         and source_union["original37_providers"] == old_manifest["providers"]
         and origin["module"] == SEVENTH and origin["imports"] == [FIVE_NINE]
         and origin["trace"] is None and origin["canonical_replay_key"] is None
         and origin["source"]["sha256"] == SEVENTH_SOURCE_SHA
         and origin["object"]["sha256"] == SEVENTH_OBJECT_SHA
         and origin["source"]["original_mode"] == origin["object"]["original_mode"] == 420
         and origin["original_acceptance"]["head_sha"] == SEVENTH_BOOTSTRAP
         and origin["original_acceptance"]["axioms"] == accepted["endpoint_axioms"][SEVENTH_ENDPOINT]
         and origin["current_context"] == {"restoration_performed": False, "mode": None, "receipt": None}
         and origin["original_unknown_fields"] == {"compiler_binary_sha256": None, "full_std_inventory": None},
         "Reviewed source-only union or original Seventh authority differs")
    need(handoff["schema"] == "p196-r64-five-nine-eighth-accepted38-handoff-v1"
         and handoff["scope"] == SCOPE
         and handoff["original37_manifest_sha256"] == digest(original / "accepted_imports.json")
         and handoff["original37_handoff_sha256"] == digest(original / "INPUTS37_HANDOFF.json")
         and handoff["original37_authority"] == old_manifest["authority"]
         and handoff["accepted_seventh"] == expected_seventh and handoff["seventh_reexecution"] is False
         and manifest["schema"] == "p196-r64-five-nine-eighth-accepted38-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == expected_rows
         and manifest["providers"] == old_manifest["providers"]
         and manifest["records"] == old_manifest["records"] == []
         and manifest["project_prefixes"] == old_manifest["project_prefixes"]
         and manifest["standard_imports"] == old_manifest["standard_imports"]
         and manifest["accepted_roots"] == [SEVENTH]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["old_source_compilations"] == manifest["old_replays"] == manifest["canonical_key_updates"] == 0
         and manifest["authority"] == expected_authority,
         "Exact accepted37-plus-Seventh data boundary differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(modules) == 38 and set(modules) == set(old_modules) | {SEVENTH}
         and graph == {**old_graph, SEVENTH: [FIVE_NINE]}
         and closure["scope"] == SCOPE and closure["accepted_graph"] == graph
         and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["total_nodes"] == 39 and closure["accepted_project_edges"] == 67
         and closure["total_project_edges"] == 68 and closure["standard_edges"] == 5
         and sum(helper.project(d) for ds in graph.values() for d in ds) == 67
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 68
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact accepted38-plus-one source graph differs")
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
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS38_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json", "source_reviews/SECOND_INDEPENDENT_BINDINGS.json",
        "current_source/PUBLIC_TYPES.json", "current_source/INPUT_BINDINGS38.json",
        "current_source/INDEPENDENT_SOURCE_REVIEW.json", "current_source/INDEPENDENT_BINDINGS.json",
        "source_packet/ACCEPTED_INPUTS38.json",
        "BASELINE_PRESERVATION.json", "original37/gate_pins.json"}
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
         and files["original37/run_gate.py"] == ORIGINAL37_CONTROLLER_SHA
         and files["original37/original36/run_gate.py"] == ORIGINAL36_CONTROLLER_SHA
         and files["original37/original36/original35/run_gate.py"] == ORIGINAL35_CONTROLLER_SHA,
         "Previously accepted validators changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1 and review.get("status") ==
         "PASS_FIVE_NINE_EIGHTH_SECOND38_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS38_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
              "sha256": files["accepted_imports.json"], "expected_import_count": 38},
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
         and target["source_imports"] == [SEVENTH] and target["audit_imports"] == [target["module"]],
         "Selected single endpoint/dependency mapping differs")
    for role in ("source", "audit"):
        path = packet / relative(target[role + "_file"])
        need(files[target[role + "_file"]] == target[role + "_sha256"]
             and helper.imports(path.read_text()) == target[role + "_imports"],
             "Selected source/audit bytes or imports differ")
    source = (packet / target["source_file"]).read_text()
    audit = (packet / target["audit_file"]).read_text()
    source_review = read_json(packet / "source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json")
    source_bindings = read_json(packet / "source_reviews/SECOND_INDEPENDENT_BINDINGS.json")
    design = read_json(packet / "current_source/PUBLIC_TYPES.json")
    source_union = read_json(packet / "source_packet/ACCEPTED_INPUTS38.json")
    current_union = read_json(packet / "current_source/INPUT_BINDINGS38.json")
    checked = read_json(packet / "current_source/independent_review/REVIEW_CHECK_RESULT.json")
    need(files["source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json"] == SOURCE_REVIEW_SHA
         and files["source_reviews/SECOND_INDEPENDENT_BINDINGS.json"] == SOURCE_BINDINGS_SHA
         and (packet / "source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json").read_bytes() ==
             (packet / "current_source/INDEPENDENT_SOURCE_REVIEW.json").read_bytes()
         and (packet / "source_reviews/SECOND_INDEPENDENT_BINDINGS.json").read_bytes() ==
             (packet / "current_source/INDEPENDENT_BINDINGS.json").read_bytes()
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == "44aaefd15948d51d9c3b4c30b03512659eb77d45"
         and source_review["source"]["sha256"] == target["source_sha256"]
         and source_review["audit"]["sha256"] == target["audit_sha256"]
         and source_review["source"]["bytes"] == len(source.encode()) == 19658
         and source_review["audit"]["bytes"] == len(audit.encode()) == 5431
         and source_review["endpoint"] == endpoint and source_review["module"] == target["module"]
         and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and source_review["original_binders"] == 19 and source_review["original_premises"] == 16
         and source_review["static_verification"]["check_count"] ==
             source_review["static_verification"]["passed"] == 369
         and source_review["static_verification"]["failed"] == 0
         and source_review["static_verification"]["literal_triples"] == 61
         and source_review["static_verification"]["current_complete_remote_bodies"] == 17
         and source_review["static_verification"]["prior395_complete_remote_bodies"] == 18
         and source_review["static_verification"]["retained_cc566_complete_bodies_reverified"] == 102
         and source_review["static_verification"]["stored_rows_not_rerun"] == 304
         and source_review["native_acceptance"] is None
         and source_review["current_compiled_object"] is None and source_review["current_axioms"] is None
         and all(source_review["execution_counts"][k] == 0 for k in
             ("Lean", "official_checker", "controller", "project_helper", "model_or_census",
              "provider_original_acquisition", "artifact_acquisition", "ref_mutation"))
         and source_review["execution_counts"]["own_data_checker"] == 1
         and source_bindings["schema"] == 1
         and source_bindings["status"] == "PASS_SOURCE_DATA_BINDINGS_UNCOMPILED"
         and source_bindings["candidate"]["commit"] == source_review["candidate"]["commit"]
         and checked["schema"] == 1 and checked["status"] == "PASS"
         and checked["check_count"] == checked["passed"] == 369 and checked["failed"] == 0
         and checked["facts"]["current_files"] == 17
         and checked["facts"]["prior18_full_bodies"] == 18
         and checked["facts"]["retained_prior102_full_bodies"] == 102
         and checked["facts"]["original_binders"] == 19 and checked["facts"]["original_premises"] == 16
         and checked["facts"]["literal_triples"] == 61
         and checked["facts"]["stored_assignments_not_rerun"] == 304
         and checked["execution_boundary"]["data_only"] is True
         and all(checked["execution_boundary"][k] == 0 for k in
             ("proof_execution", "model_evaluation", "controller_execution", "project_helper_execution",
              "official_checker_execution", "original_provider_acquisition", "ref_mutation")),
         "Genuine current peer source review, complete companion or source-only status differs")
    for role in ("complete_data_inputs", "data_checker", "data_result"):
        row = source_bindings[role]
        name = "current_source/" + relative(row["file"]).as_posix()
        path = packet / name
        need(files[name] == row["sha256"] and path.stat().st_size == row["bytes"]
             and hashlib.sha1(b"blob " + str(row["bytes"]).encode() + b"\0" + path.read_bytes()).hexdigest()
                 == row["git_blob_sha1"], "Genuine peer data-only review evidence differs: " + name)
    reviewed = source_bindings["current_complete_bodies"]
    source_tree = source_bindings["current_actual_tree"]
    tree_rows = {r["path"]: r for r in source_tree["tree"] if r["type"] == "blob"}
    need(len(reviewed) == len(tree_rows) == 17 and set(tree_rows) == set(reviewed)
         and source_tree["truncated"] is False
         and source_tree["sha"] == "ff925061e8988e98e357880cdba56c547f6a2d9b",
         "Complete reviewed current-source tree differs")
    for path, row in reviewed.items():
        name = "current_source/" + relative(path).as_posix()
        actual_row = tree_rows[path]
        need(files[name] == row["sha256"] and (packet / name).stat().st_size == row["bytes"]
             and actual_row["mode"] == "100644" and actual_row["size"] == row["bytes"]
             and actual_row["sha"] == row["git_blob_sha1"],
             "Reviewed current-source authority body differs: " + name)
    need(current_union["accepted_inputs"] == 38 and current_union["direct_imports"] == [SEVENTH]
         and current_union["new_modules"] == current_union["new_endpoints"] == 1
         and current_union["prospective_native_stages"] == 3
         and all(current_union[k] == 0 for k in
                 ("old_source_compilations", "old_replays", "canonical_key_updates"))
         and all(current_union[k] == source_union[k] for k in
                 ("original37_records", "original37_providers", "additional_accepted_component",
                  "accepted_graph", "standard_imports", "original_runtime_inventory", "original_runtime"))
         and current_union["target_graph"] == {target["module"]: [SEVENTH]}
         and current_union["complete_graph"] == {**current_union["accepted_graph"], target["module"]: [SEVENTH]}
         and current_union["current_target"]["module"] == target["module"]
         and current_union["current_target"]["endpoint"] == endpoint
         and current_union["current_target"]["source"]["sha256"] == target["source_sha256"]
         and current_union["current_target"]["audit"]["sha256"] == target["audit_sha256"]
         and source_review["accepted_input_review"]["accepted_inputs"] == 38
         and source_review["accepted_input_review"]["source_nodes"] == 39
         and source_review["accepted_input_review"]["project_edges"] == 68
         and source_review["accepted_input_review"]["Std_edges"] == 5
         and source_review["accepted_input_review"]["all_original37_fields_exact"] is True
         and source_review["accepted_input_review"]["additional_accepted_component"] ==
             current_union["additional_accepted_component"]
         and source_review["accepted_input_review"]["current_manifest"]["sha256"] ==
             files["current_source/INPUT_BINDINGS38.json"]
         and source_review["accepted_input_review"]["closure"]["sha256"] ==
             files["current_source/EXACT_SOURCE_CLOSURE.json"]
         and source_bindings["accepted_manifest38"] == current_union
         and source_bindings["source_graph"] == read_json(packet / "current_source/EXACT_SOURCE_CLOSURE.json")
         and (packet / target["source_file"]).read_bytes() ==
             (packet / "current_source/draft/OuterElevenFiveNineEighthSecondSupport.lean.txt").read_bytes()
         and (packet / target["audit_file"]).read_bytes() ==
             (packet / "current_source/draft/FullTypeAudit.lean.txt").read_bytes(),
         "Current source and exact unchanged accepted38 provenance differ")
    short = endpoint.split(".")[-1]
    start = source.index("theorem " + short + "\n") + len("theorem " + short + "\n")
    literal = "\n" + source[start:source.index(":= by", start)].rstrip()
    audit_literal = "\n" + audit[audit.index("example\n") + len("example\n"):audit.index(" :=\n")].rstrip()
    prior = (packet / SEVENTH_EVIDENCE_ROOT / "original/r64-five-nine-seventh-native/lean" /
             helper.module_path(SEVENTH, ".lean")).read_text()
    prior_short = SEVENTH_ENDPOINT.split(".")[-1]
    prior_start = prior.index("theorem " + prior_short + "\n") + len("theorem " + prior_short + "\n")
    prior_binders = "\n" + prior[prior_start:prior.index(" :\n", prior_start)]
    pairs = source.split("def SecondEighthPairs (p x q : Nat) : Prop :=\n", 1)[1].split("\n\n", 1)[0].strip()
    ports = source.split("def SecondEighthPorts (p a b c v d : Nat) : Prop :=\n", 1)[1].split("\n\n", 1)[0].strip()
    images = {"p": "Q (columnSum d L) L 6", "x": "columnSum d L 7", "q": "Q (columnSum d L) L 7",
        "a": "carry (columnSum d L) (L - 7)", "b": "carry (T (columnSum d L) L) (L - 7)",
        "c": "carry (R (columnSum d L) L) (L - 7)", "v": "nextColumns (Q (columnSum d L) L) L 6",
        "d": "carry (Q (columnSum d L) L) (L - 7)"}
    expanded_pairs = re.sub(r"\b(p|x|q)\b", lambda m: images[m.group(0)], pairs)
    expanded_ports = re.sub(r"\b(p|a|b|c|v|d)\b", lambda m: images[m.group(0)], ports)
    normalize = lambda text: re.sub(r"\s+", "", text)
    pair_call = "SecondEighthPairs (Q (columnSum d L) L 6) (columnSum d L 7) (Q (columnSum d L) L 7)"
    port_call = ("SecondEighthPorts (Q (columnSum d L) L 6) (carry (columnSum d L) (L - 7)) "
        "(carry (T (columnSum d L) L) (L - 7)) (carry (R (columnSum d L) L) (L - 7)) "
        "(nextColumns (Q (columnSum d L) L) L 6) (carry (Q (columnSum d L) L) (L - 7))")
    expanded_type = normalize(literal)
    need(expanded_type.count(normalize(pair_call)) == expanded_type.count(normalize(port_call)) == 1,
         "Expected two exact public predicate applications")
    expanded_type = expanded_type.replace(normalize(pair_call), "(" + normalize(expanded_pairs) + ")")
    expanded_type = expanded_type.replace(normalize(port_call), "(" + normalize(expanded_ports) + ")")
    endpoint_rows = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(design["module"] == target["module"] and design["endpoint"] == endpoint
         and design["original_binders"] == 19 and design["original_premises"] == 16
         and design["public_telescope"] == source_review["public_telescope"] == prior_binders
         and literal[:literal.index(" :\n")] == prior_binders
         and literal == design["full_type"] == source_review["full_type"]
         and audit_literal == design["full_literal_type"] == source_review["full_literal_type"]
         and expanded_type == normalize(audit_literal)
         and len(endpoint_rows) == 1 and endpoint_rows[0]["endpoint"] == endpoint
         and endpoint_rows[0]["source_type"] == literal and endpoint_rows[0]["literal_type"] == audit_literal
         and endpoint_rows[0]["full_literal_audit"] == audit
         and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == [endpoint]
         and len(re.findall(r"(?m)^theorem ", source)) == 1
         and not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac", source),
         "Original19/16 contract, exact61-triple/two-predicate expansion or full audit differs")
    baseline = load_original37(packet)
    handoff, manifest, modules, graph = validate_accepted38(packet, pins, helper, restore, baseline)
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and files["runtime_manifest.json"] == RUNTIME_SHA, "Exact full runtime differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def restore_and_bind38(packet, cache_root, import_root, original37_root, original36_root, old_import_root,
                       evidence_root, handoff, manifest, modules, helper, restore, frozen):
    baseline = load_original37(packet)
    old_packet = packet / "original37"
    old_pins = read_json(old_packet / "gate_pins.json")
    original36 = baseline.load_original36(old_packet)
    old_handoff, old_manifest, old_modules, _ = baseline.validate_accepted37(
        old_packet, old_pins, helper, restore, original36)
    old_evidence = evidence_root / "original37"
    original37_snapshot, _, old_intake, original36_snapshot, original35_snapshot = baseline.restore_and_bind37(
        old_packet, cache_root, original37_root, original36_root, old_import_root, old_evidence,
        old_handoff, old_manifest, old_modules, helper, restore, frozen)
    need(not import_root.exists() and not import_root.is_symlink(), "Current38 import root must be fresh")
    import_root.mkdir(parents=True, exist_ok=False)
    snapshot, plan, intake_rows = {}, {}, []
    old_by_name = {r["module"]: r for r in old_intake["modules"]}
    for name, row in old_modules.items():
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        restore.copy_exact(old_evidence / helper.module_path(name, ".lean"), source,
                           row["source"]["sha256"], row["source"]["bytes"])
        restore.copy_exact(original37_root / helper.module_path(name, ".olean"), obj,
                           row["object"]["sha256"], row["object"]["bytes"])
        intake_rows.append(dict(old_by_name[name], source_path=str(source), object_path=str(obj)))
        frozen[str(source)] = row["source"]["sha256"]
        frozen[str(original37_root / helper.module_path(name, ".olean"))] = row["object"]["sha256"]
        key = helper.module_path(name, ".olean").as_posix()
        snapshot[key] = row["object"]["sha256"]
        plan[key] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
    row = modules[SEVENTH]
    source = evidence_root / helper.module_path(SEVENTH, ".lean")
    obj = import_root / helper.module_path(SEVENTH, ".olean")
    restore.copy_exact(packet / row["source"]["file"], source, SEVENTH_SOURCE_SHA, 15487)
    restore.copy_exact(packet / row["object"]["file"], obj, SEVENTH_OBJECT_SHA, SEVENTH_OBJECT_BYTES)
    need(stat.S_IMODE(obj.stat().st_mode) == stat.S_IMODE(source.stat().st_mode) == 0o444
         and helper.imports(source.read_text()) == row["imports"],
         "Current Seventh readonly mode or source import differs")
    key = helper.module_path(SEVENTH, ".olean").as_posix()
    snapshot[key] = SEVENTH_OBJECT_SHA
    plan[key] = {"target": str(obj), "object_sha256": SEVENTH_OBJECT_SHA}
    frozen[str(source)] = SEVENTH_SOURCE_SHA
    intake_rows.append({"module": SEVENTH, "imports": row["imports"],
        "source_path": str(source), "source_sha256": SEVENTH_SOURCE_SHA, "source_bytes": 15487,
        "object_path": str(obj), "object_sha256": SEVENTH_OBJECT_SHA, "object_bytes": SEVENTH_OBJECT_BYTES,
        "source_provider": row["source"], "object_provider": row["object"],
        "original_acceptance": row["original_acceptance"],
        "original_source_mode": 420, "original_object_mode": 420, "current_normalized_mode": 292,
        "original_trace_sha256": None, "original_canonical_replay_key": None,
        "historical_current_context": row["current_context"],
        "original_unknown_fields": row["original_unknown_fields"]})
    need(len(snapshot) == len(plan) == len(intake_rows) == 38
         and set(snapshot) == set(helper.module_path(n, ".olean").as_posix() for n in modules),
         "Exact current38 intake inventory differs")
    restore.freeze_imports(import_root)
    need(restore.verify_unchanged(import_root, snapshot)
         and restore.verify_unchanged(original37_root, original37_snapshot)
         and restore.verify_unchanged(original36_root, original36_snapshot)
         and restore.verify_unchanged(old_import_root, original35_snapshot),
         "Current38 or one of three original object roots/mode changed during data copy")
    intake = {"schema": "p196-r64-five-nine-eighth-accepted38-intake-v1", "status": "passed",
        "native_commands_run": 0, "old_source_compilations": 0, "old_replays": 0,
        "seventh_compilations": 0, "seventh_replays": 0,
        "modules": sorted(intake_rows, key=lambda r: r["module"]), "object_snapshot": snapshot,
        "original37_intake_sha256": digest(old_evidence / "intake.json"),
        "original37_object_snapshot": original37_snapshot,
        "original36_object_snapshot": original36_snapshot, "original35_object_snapshot": original35_snapshot,
        "manifest_sha256": digest(packet / "accepted_imports.json"),
        "seventh_object_sha256": SEVENTH_OBJECT_SHA, "seventh_object_bytes": SEVENTH_OBJECT_BYTES,
        "seventh_original_modes": {"source": 420, "object": 420}, "seventh_current_mode": 292,
        "original_trace_key_fields_preserved": True, "canonical_key_updates": 0}
    restore.write_json(evidence_root / "intake.json", intake)
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return snapshot, plan, intake, original37_snapshot, original36_snapshot, original35_snapshot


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
    original37_root = import_root.with_name(import_root.name + "-original37")
    roots = (work, import_root, original37_root, original36_root, old_import_root, cache_root, packet, runtime_root)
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
    original37_snapshot = None

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        result["original35_objects"] = {"status": "passed" if restore.verify_unchanged(old_import_root, old_snapshot) else "failed", "count": len(old_snapshot)}
        result["original36_objects"] = {"status": "passed" if restore.verify_unchanged(original36_root, original36_snapshot) else "failed", "count": len(original36_snapshot)}
        result["original37_objects"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed", "count": len(original37_snapshot)}
        if (result["restored_objects"]["status"] != "passed"
                or result["original35_objects"]["status"] != "passed"
                or result["original36_objects"]["status"] != "passed"
                or result["original37_objects"]["status"] != "passed"):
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
        snapshot, plan, intake, original37_snapshot, original36_snapshot, old_snapshot = restore_and_bind38(
            packet, cache_root, import_root, original37_root, original36_root, old_import_root, evidence_root,
            handoff, manifest, modules, helper, restore, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), original35_count=35, original36_count=36, original37_count=37,
                      accepted91_count=0, accepted_middle_count=1, accepted_five_nine_count=1, accepted_seventh_count=1,
                      original35_import_root=str(old_import_root), original35_import_snapshot=old_snapshot,
                      original36_import_root=str(original36_root), original36_import_snapshot=original36_snapshot,
                      original37_import_root=str(original37_root), original37_import_snapshot=original37_snapshot,
                      old_seventh_source_compilations=0, old_seventh_replays=0,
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
        record["acceptance_scope"] = "Only the one new FiveNine eighth-column full19/16 endpoint; original35, accepted Middle, FiveNine and Seventh objects are unchanged inputs, with no old proof execution, canonical ledger/key or main publication."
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
                record["failure_original37_modes"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
