#!/usr/bin/env python3
"""One new FirstNinth target; exact original38 plus admitted First38 are readonly input data."""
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
SCHEMA = "p196-r64-firstninth-native-v1"
EXACT_TARGETS = (('P196.Actual196NongrowthAdjacency.OuterElevenFiveNineNinthFirstSupport', '3f764c0d2cf95213a751885ef3943e922170463cc12749d5b7ab326ef6dcf740', 'b1f66a0006b945646a989114cf9f66c1157ecf4821ba426d3e011362d91334c8'),)
EXACT_ENDPOINTS = {'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineNinthFirstSupport': 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineNinthFirstSupport.actual196_0001000_eleven_five_nine_ninth_first_support'}
TASK = "p196-r64-five-nine-first-ninth-native-39-1-1"
BRANCH = 'research/f86-five-nine-first-ninth-correlated-native-20261225'
SCOPE = {'accepted_inputs': 39, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original38/run_gate.py', 'original38/original37/run_gate.py', 'original38/original37/original36/run_gate.py', 'original38/original37/original36/original35/run_gate.py')
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ORIGINAL38_CONTROLLER_SHA = '4f61b047a110e23743964d109e18ea16d2807384138637cff46ea0e5a1ccbc78'
ORIGINAL37_CONTROLLER_SHA = '752b2857588aa9d380e0cb6e35a253981340486a210fd33d0ce753c031a58fc5'
ORIGINAL36_CONTROLLER_SHA = 'a9a83c2f82da7c537343cf3fee6a836f40ad0ab13abeee85b559ac3ecc67aef0'
ORIGINAL35_CONTROLLER_SHA = '337d2e937b168c8872f8a1c632391b1979e90fdb2fb2224cf8ae47f701f0a2a4'
MIDDLE = "P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport"
FIVE_NINE = "P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture"
SEVENTH = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport'
FIRST38 = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport'
FIRST38_ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport.actual196_0001000_eleven_five_nine_eighth_first_support'
FIRST38_SOURCE_SHA = 'c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b'
FIRST38_AUDIT_SHA = 'e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3'
FIRST38_OBJECT_SHA = '607446be338b8d0f4928b34b1b86bb91f1e2a38f625de51068424dc7167de6eb'
FIRST38_OBJECT_BYTES = 1175304
FIRST38_OBJECT_GIT = '0760b38ce10cd65b86abfef3324619c433448aee'
FIRST38_BOOTSTRAP = '188a5fc064a456c1c590a251c95052ea7e8745ca'
FIRST38_EVIDENCE = 'de790ab2184933bc9f25ad16db2a1e2b62ce32a2'
FIRST38_ADMISSION_COMMIT = 'bc67b0d8eb392ce2fd124fb173fa41c4dccf5722'
FIRST38_ADMISSION_SHA = '9246e7fde804ef93a0f38a343a680ac668058b8f7c658ebb0f3398efe7c4162f'
SOURCE_REVIEW_SHA = '2c6f5e38a5efde97361603d1fffd958977109397325c781ded9e49c84c64b118'
SOURCE_BINDINGS_SHA = '2d0af3c93783d3304e0a39cf916183718207a2e443719f9e643a4a28ccafe0af'
FIRST38_ORIGINAL_FILES = {'r64-five-nine-eighth-first-native/evidence/OuterElevenFiveNineEighthFirstSupport.compile.log': {'bytes': 190, 'sha256': '1781d9421517d2f74a8e50b090ee89ed286c44615e0f5578b50731d6a858a0c6'}, 'r64-five-nine-eighth-first-native/evidence/OuterElevenFiveNineEighthFirstSupport.imported_audit.log': {'bytes': 190, 'sha256': '1781d9421517d2f74a8e50b090ee89ed286c44615e0f5578b50731d6a858a0c6'}, 'r64-five-nine-eighth-first-native/evidence/OuterElevenFiveNineEighthFirstSupport.official_replay.log': {'bytes': 0, 'sha256': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'}, 'r64-five-nine-eighth-first-native/evidence/imports/intake.json': {'bytes': 178111, 'sha256': '4b326f4e6822762cbf198a43aa8d03db0fe40bc1a2106ee17acbb76a0eb79226'}, 'r64-five-nine-eighth-first-native/evidence/run.json': {'bytes': 57031, 'sha256': 'd3a623943c8341897b01095b451a0a5a303142fce31f4667b8539af750bf38a9'}, 'r64-five-nine-eighth-first-native/lean/Audits/OuterElevenFiveNineEighthFirstSupport.lean': {'bytes': 2197, 'sha256': 'e928f61062615c34828aefea07c810e5befb946ccde7be47a3e8bb0a1b270dc3'}, 'r64-five-nine-eighth-first-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineEighthFirstSupport.lean': {'bytes': 20353, 'sha256': 'c0875e6205c92e08a24e75e7827240308461e07403b71deef7a95d0ef46db30b'}, 'r64-five-nine-eighth-first-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineEighthFirstSupport.olean': {'bytes': 1175304, 'sha256': '607446be338b8d0f4928b34b1b86bb91f1e2a38f625de51068424dc7167de6eb'}, 'r64-five-nine-eighth-first-native-export-manifest.json': {'bytes': 291340, 'sha256': '57c4ee52cb70232644144b7841b7064d5a8404fe8c11a28c4cf4ae79dfbdbb0d'}}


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


def load_original38(packet):
    path = packet / "original38/run_gate.py"
    need(regular(path) and digest(path) == ORIGINAL38_CONTROLLER_SHA, "Original38 controller differs")
    spec = importlib.util.spec_from_file_location("r64_firstninth_original38", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    need(module.SCOPE == {"accepted_inputs": 38, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and module.EXACT_TARGETS == ((FIRST38, FIRST38_SOURCE_SHA, FIRST38_AUDIT_SHA),)
         and module.LIMITS == LIMITS and module.RUNTIME_SHA == RUNTIME_SHA
         and module.RUNTIME_RECORD_SHA == RUNTIME_RECORD_SHA
         and module.ORIGINAL37_CONTROLLER_SHA == ORIGINAL37_CONTROLLER_SHA
         and module.ORIGINAL36_CONTROLLER_SHA == ORIGINAL36_CONTROLLER_SHA
         and module.ORIGINAL35_CONTROLLER_SHA == ORIGINAL35_CONTROLLER_SHA,
         "Historical original38 constants differ")
    return module


def validate_first38_component(packet, pins, helper, old_pins, old_manifest, old_modules, old_graph):
    original = packet / "first38_original"
    data = original / "r64-five-nine-eighth-first-native"
    admission_path = packet / "first38_admission/ROOT_ACCEPTANCE.json"
    need(digest(admission_path) == FIRST38_ADMISSION_SHA
         and pins["first38_admission"] == {"commit": FIRST38_ADMISSION_COMMIT,
             "file": "first38_admission/ROOT_ACCEPTANCE.json", "sha256": FIRST38_ADMISSION_SHA,
             "bytes": 27138}, "Exact independent archive admission differs")
    admission = read_json(admission_path)
    need(admission["schema"] == "p196-root64-first38-sealed-archive-acceptance-v1"
         and admission["status"] == "ACCEPTED_ORIGINAL_NATIVE_THEOREM_FROM_SEALED_ARCHIVE"
         and admission["actor"] == 64
         and {k: admission["original_identity"][k] for k in
              ("run_id", "job_id", "attempt", "head", "artifact_id")} ==
             {"run_id": 51887010101, "job_id": 160419422407, "attempt": 1,
              "head": FIRST38_BOOTSTRAP, "artifact_id": 17887694873}
         and admission["scope"] == old_pins["new_scope"]
         and admission["source_review"] == "52d4a9c13950f75846912e977a5f944b5e93dd58"
         and admission["control_review"] == "0b4a47e0a74adbb11751cc83badb899c96661ca9"
         and admission["archive_custody"] == FIRST38_EVIDENCE
         and admission["archive_custody_readback"] == "19da61d57d3623d8fa946159d6482f98952101e4",
         "Original First38 acceptance identity or authority differs")
    missing = admission["retained_missing_evidence"]
    need(missing["original_job_console"] == {"status": "UNRECOVERED", "bytes": 2143332,
              "sha256": "db93d0c60104588f5b73715828e3588a4bf50b0663adcd7bcdfe515301869b5f"}
         and missing["original_provider_metadata"] ==
             {"status": "UNRECOVERED", "exact_serialized_bytes_unknown": True}
         and missing["original_console_projection_complete"] is False
         and admission["evidence_standard"]["status"] == "APPROVED_BY_ROOT_INDEPENDENT_REVIEW"
         and all(admission["evidence_standard"][k] == 0 for k in
                 ("controller_changes", "workflow_changes", "guard_waivers"))
         and admission["independent_evidence"]["root_all_passed"] is True
         and admission["independent_evidence"]["root_saved_original_checks"] == 1285
         and admission["original_trace"] is None and admission["canonical_replay_key"] is None
         and admission["unknown_original_runtime_fields_preserved"] is True
         and admission["original_acquisitions"] == {"log": 1, "artifact": 1, "new_requests_in_this_review": 0},
         "Sealed-archive qualification, missing originals or unknown fields were changed")
    for name, expected in FIRST38_ORIGINAL_FILES.items():
        path = original / relative(name)
        need(regular(path) and path.stat().st_size == expected["bytes"]
             and digest(path) == expected["sha256"], "Exact original First38 member differs: " + name)
    run = read_json(data / "evidence/run.json")
    export = read_json(original / "r64-five-nine-eighth-first-native-export-manifest.json")
    intake = read_json(data / "evidence/imports/intake.json")
    for name, expected in FIRST38_ORIGINAL_FILES.items():
        if name.startswith("r64-five-nine-eighth-first-native/"):
            need(export["members"][name] == expected, "Original First38 export binding differs: " + name)
    target = {"module": FIRST38, "status": "passed", "source_sha256": FIRST38_SOURCE_SHA,
              "audit_sha256": FIRST38_AUDIT_SHA, "object_sha256": FIRST38_OBJECT_SHA,
              "trace_sha256": None, "canonical_replay_key": None,
              "endpoint_axioms": {FIRST38_ENDPOINT: ["propext", "Classical.choice", "Quot.sound"]}}
    need(run["schema"] == "p196-r64-five-nine-eighth-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == FIRST38_BOOTSTRAP
         and run["pins_sha256"] == digest(packet / "original38/gate_pins.json")
         and run["scope"] == old_pins["new_scope"]
         and run["targets"] == admission["original_targets"] == [target]
         and run["stages"] == admission["original_stages"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and all(run[k] == 0 for k in ("old_source_compilations", "old_replays", "canonical_key_updates",
                 "old_middle_source_compilations", "old_middle_replays", "old_five_nine_source_compilations",
                 "old_five_nine_replays", "old_seventh_source_compilations", "old_seventh_replays", "version_probes"))
         and run["canonical_activation"] is False
         and admission["original_run_record"]["bytes"] == (data / "evidence/run.json").stat().st_size == 57031
         and admission["original_run_record"]["sha256"] == digest(data / "evidence/run.json"),
         "Original First38 complete native receipt or same-object authority differs")
    expected = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                for n, r in old_modules.items()}
    need(run["runtime"] == old_pins["runtime"] == pins["runtime"]
         and run["accepted_import_count"] == 38
         and [run[k] for k in ("original35_count", "original36_count", "original37_count")] == [35, 36, 37]
         and run["accepted_import_snapshot"] == expected
         and {k: r["object_sha256"] for k, r in run["accepted_import_links"].items()} == expected
         and run["original_acceptance_authority"] == old_manifest["authority"]
         and run["source_graph"] == {**old_graph, FIRST38: [SEVENTH]}
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and intake["status"] == "passed"
         and intake["schema"] == "p196-r64-five-nine-eighth-accepted38-intake-v1"
         and intake["manifest_sha256"] == digest(packet / "original38/accepted_imports.json")
         and intake["object_snapshot"] == expected and run["intake_sha256"] == digest(data / "evidence/imports/intake.json")
         and all(intake[k] == 0 for k in ("native_commands_run", "old_source_compilations", "old_replays",
                                         "seventh_compilations", "seventh_replays", "canonical_key_updates"))
         and intake["original_trace_key_fields_preserved"] is True,
         "Original First38 input/runtime graph or complete restoration identity differs")
    intake_rows = {r["module"]: r for r in intake["modules"]}
    need(len(intake_rows) == len(intake["modules"]) == 38 and set(intake_rows) == set(old_modules),
         "Original First38 intake census differs")
    for name, row in old_modules.items():
        actual = intake_rows[name]
        need(actual["imports"] == row["imports"] and actual["original_acceptance"] == row["original_acceptance"]
             and all(actual[role + "_sha256"] == row[role]["sha256"]
                     and actual[role + "_bytes"] == row[role]["bytes"]
                     and actual[role + "_provider"] == row[role] for role in ("source", "object")),
             "Original First38 complete inherited provider row differs: " + name)
    for label, excluded in (("original35", (MIDDLE, FIVE_NINE, SEVENTH)),
                             ("original36", (FIVE_NINE, SEVENTH)), ("original37", (SEVENTH,))):
        subset = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                  for n, r in old_modules.items() if n not in excluded}
        need(intake[label + "_object_snapshot"] == run[label + "_import_snapshot"] == subset,
             "Original First38 inherited root differs: " + label)
    object_rel = helper.module_path(FIRST38, ".olean").as_posix()
    source_rel = helper.module_path(FIRST38, ".lean").as_posix()
    flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    work = "/home/runner/work/_temp/r64-five-nine-eighth-first-native"
    commands = [[compiler, *flags, "-o", work + "/objects/" + object_rel, source_rel],
                [checker, FIRST38], [compiler, *flags, "Audits/OuterElevenFiveNineEighthFirstSupport.lean"]]
    need([(s["module"], s["stage"], s["returncode"]) for s in run["stages"]] ==
         [(FIRST38, stage, 0) for stage in ("compile", "official_replay", "imported_audit")],
         "Original First38 three-stage order differs")
    for row, command in zip(run["stages"], commands):
        path = data / "evidence" / row["log"]
        need(regular(path) and digest(path) == row["log_sha256"] and row["status"] == "passed"
             and row["command"] == command and row["cwd"] == work + "/lean"
             and isinstance(row["seconds"], (int, float)) and 0 <= row["seconds"] <= 1201,
             "Original First38 exact command, full log or bounded result differs")
    for pc in [r["postcheck"] for r in run["stages"]] + [run["latest_postcheck"]]:
        runtime = pc["runtime"]
        need(pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 38
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 38}
             and all(pc["original" + str(n) + "_objects"] == {"status": "passed", "count": n}
                     for n in (35, 36, 37))
             and pc["new_object_hashes"] == {object_rel: FIRST38_OBJECT_SHA}
             and runtime["status"] == "passed" and runtime["manifest_sha256"] == RUNTIME_SHA
             and runtime["actual_entries"] == 5151 and runtime["declared_records"] == 5145
             and runtime["declared_regular_files"] == 4672
             and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and runtime["missing"] == runtime["extra"] == runtime["changed"] == [],
             "Original First38 recorded same-object, full-root, mode or runtime postcheck differs")
    source = (data / "lean" / source_rel).read_bytes()
    audit = (data / "lean/Audits/OuterElevenFiveNineEighthFirstSupport.lean").read_bytes()
    raw = (data / "objects" / object_rel).read_bytes()
    full_type = admission["full_type"]
    need(source == (packet / "original38" / old_pins["targets"][0]["source_file"]).read_bytes()
         and audit == (packet / "original38" / old_pins["targets"][0]["audit_file"]).read_bytes()
         and helper.imports(source.decode()) == [SEVENTH]
         and admission["source"]["sha256"] == FIRST38_SOURCE_SHA
         and admission["audit"]["sha256"] == FIRST38_AUDIT_SHA
         and admission["object"] == {"bytes": FIRST38_OBJECT_BYTES, "sha256": FIRST38_OBJECT_SHA,
             "git_blob_sha1": FIRST38_OBJECT_GIT, "original_mode": 420}
         and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == FIRST38_OBJECT_GIT
         and full_type["module"] == FIRST38 and full_type["endpoint"] == FIRST38_ENDPOINT
         and full_type["original_binders"] == 19 and full_type["original_premises"] == 16
         and full_type["full_audit"].encode() == audit
         and full_type["actual_axioms"] == target["endpoint_axioms"]
         and helper.parse_axioms((data / "evidence/OuterElevenFiveNineEighthFirstSupport.imported_audit.log").read_text(),
                                 old_pins["targets"][0]) == target["endpoint_axioms"],
         "Original First38 source, literal audit, raw object or standard axioms differ")
    return admission


def validate_accepted39(packet, pins, helper, restore, baseline):
    original = packet / "original38"
    old_pins = read_json(original / "gate_pins.json")
    preservation = read_json(packet / "BASELINE_PRESERVATION.json")
    actual = {p.relative_to(original).as_posix() for p in original.rglob("*") if p.is_file()}
    need(preservation["original38_commit"] == FIRST38_BOOTSTRAP
         and len(actual) == len(preservation["original38_files"]) == 1053
         and actual == {r["original_path"] for r in preservation["original38_files"]}
         and actual == set(old_pins["files"]) | {"gate_pins.json"} and len(old_pins["files"]) == 1052,
         "Complete original38 bootstrap inventory differs")
    for row in preservation["original38_files"]:
        path = original / relative(row["original_path"])
        need(regular(path) and path.stat().st_size == row["bytes"]
             and digest(path) == row["sha256"] == pins["files"].get("original38/" + row["original_path"]),
             "Complete original38 bootstrap body differs: " + row["original_path"])
    for name, sha in old_pins["files"].items():
        need(pins["files"].get("original38/" + name) == sha and digest(original / name) == sha,
             "Original38 operative pin differs: " + name)
    old_review = read_json(original / "INDEPENDENT_CONTROL_REVIEW.json")
    need(old_pins["enabled"] is True and old_pins["new_scope"] == baseline.SCOPE
         and old_pins["limits"] == LIMITS and old_pins["runtime"] == pins["runtime"]
         and old_review["status"] == "PASS_FIVE_NINE_EIGHTH_FIRST38_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == baseline.SCOPE and old_review["approved_limits"] == LIMITS
         and old_review["approved_code_sha256"] == {n: old_pins["files"][n] for n in baseline.CODE}
         and old_review["approved_immutable_input_sha256"] ==
             {n: s for n, s in old_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_review["approved_workflow_sha256"] == old_pins["files"]["WORKFLOW.yml"]
         and old_review["approved_input_handoff_sha256"] == old_pins["files"]["INPUTS38_HANDOFF.json"]
         and old_pins["control_review"] ==
             {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": old_pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]}
         and old_pins["closure"] == {"file": "accepted_imports.json",
             "sha256": old_pins["files"]["accepted_imports.json"], "expected_import_count": 38},
         "Original38 genuine operative control/input authority differs")
    original37 = baseline.load_original37(original)
    old_handoff, old_manifest, old_modules, old_graph = baseline.validate_accepted38(
        original, old_pins, helper, restore, original37)
    admission = validate_first38_component(packet, pins, helper, old_pins, old_manifest, old_modules, old_graph)
    component = read_json(packet / "FIRST38_ACCEPTED_COMPONENT.json")
    for role, folder, suffix, sha, size in (("source", "lean", ".lean", FIRST38_SOURCE_SHA, 20353),
                                           ("object", "objects", ".olean", FIRST38_OBJECT_SHA, FIRST38_OBJECT_BYTES)):
        row = component[role]
        need(row["kind"] == "packet_file" and row["file"] ==
             "first38_original/r64-five-nine-eighth-first-native/" + folder + "/" + helper.module_path(FIRST38, suffix).as_posix()
             and row["sha256"] == sha and row["bytes"] == size and row["original_mode"] == 420,
             "Exact First38 data provider differs: " + role)
    need(component["module"] == FIRST38 and component["imports"] == [SEVENTH]
         and component["trace"] is None and component["canonical_replay_key"] is None
         and component["object"]["original_git_provider"] == admission["accepted_object_provider"]
         and component["source"]["original_git_provider"]["commit"] == FIRST38_EVIDENCE
         and component["source"]["original_git_provider"]["sha256"] == FIRST38_SOURCE_SHA
         and component["source"]["original_git_provider"]["git_blob_sha1"] == admission["source"]["git_blob_sha1"]
         and component["original_acceptance"] == {
             "commit": FIRST38_ADMISSION_COMMIT, "file": "first38_admission/ROOT_ACCEPTANCE.json",
             "sha256": FIRST38_ADMISSION_SHA, "status": admission["status"],
             "original_identity": admission["original_identity"], "full_type": admission["full_type"],
             "original_stages": admission["original_stages"], "original_targets": admission["original_targets"],
             "evidence_standard": admission["evidence_standard"],
             "fresh_provider_records": admission["fresh_provider_records"],
             "retained_missing_evidence": admission["retained_missing_evidence"],
             "original_acquisitions": admission["original_acquisitions"],
             "unknown_original_runtime_fields_preserved": True}
         and component["current_context"] == {"restoration_performed": False, "mode": None, "receipt": None}
         and component["original_unknown_fields"] == {"compiler_binary_sha256": None, "full_std_inventory": None},
         "First38 same-object accepted authority or complete qualification differs")
    handoff = read_json(packet / "INPUTS39_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    expected_rows = sorted(old_manifest["imports"] + [component], key=lambda r: r["module"])
    authority = {
        "handoff_sha256": digest(packet / "INPUTS39_HANDOFF.json"),
        "original38_manifest_sha256": digest(original / "accepted_imports.json"),
        "original38_handoff_sha256": digest(original / "INPUTS38_HANDOFF.json"),
        "first38_root_acceptance_commit": FIRST38_ADMISSION_COMMIT,
        "first38_root_acceptance_sha256": FIRST38_ADMISSION_SHA,
        "first38_run_sha256": FIRST38_ORIGINAL_FILES["r64-five-nine-eighth-first-native/evidence/run.json"]["sha256"],
        "restoration": "Unchanged original38 restoration in its original packet context, then exact readonly current39 copies; zero prior proof stages."}
    need(handoff["schema"] == "p196-r64-firstninth-accepted39-handoff-v1" and handoff["scope"] == SCOPE
         and handoff["original38_manifest_sha256"] == digest(original / "accepted_imports.json")
         and handoff["original38_handoff_sha256"] == digest(original / "INPUTS38_HANDOFF.json")
         and handoff["original38_authority"] == old_manifest["authority"]
         and handoff["accepted_first38"] == component and handoff["first38_reexecution"] is False
         and handoff["retained_missing_evidence"] == admission["retained_missing_evidence"]
         and manifest["schema"] == "p196-r64-firstninth-accepted39-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == expected_rows
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"] == []
         and manifest["project_prefixes"] == old_manifest["project_prefixes"]
         and manifest["standard_imports"] == old_manifest["standard_imports"]
         and manifest["accepted_roots"] == [FIRST38]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["old_source_compilations"] == manifest["old_replays"] == manifest["canonical_key_updates"] == 0
         and manifest["authority"] == authority,
         "Exact original38-plus-admitted-First38 data boundary differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    historical = read_json(packet / "current_source/EXACT_SOURCE_CLOSURE.json")
    need(len(modules) == 39 and set(modules) == set(old_modules) | {FIRST38}
         and graph == {**old_graph, FIRST38: [SEVENTH]}
         and closure["scope"] == SCOPE and closure["accepted_graph"] == graph
         and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["total_nodes"] == 40 and closure["accepted_project_edges"] == 68
         and closure["total_project_edges"] == 69 and closure["standard_edges"] == 5
         and sum(helper.project(d) for ds in graph.values() for d in ds) == 68
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 69
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5
         and historical["accepted_graph"] == old_graph
         and historical["pending_graph"] == {FIRST38: [SEVENTH]}
         and historical["target_graph"] == target_graph
         and historical["graph"] == full_graph,
         "Exact current39 graph or historical pending source graph differs")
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
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS39_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "current_source/INDEPENDENT_SOURCE_REVIEW.json", "current_source/INDEPENDENT_BINDINGS.json",
        "current_source/PUBLIC_API.json", "current_source/EXACT_SOURCE_CLOSURE.json",
        "BASELINE_PRESERVATION.json", "FIRST38_ACCEPTED_COMPONENT.json",
        "first38_admission/ROOT_ACCEPTANCE.json", "original38/gate_pins.json"}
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
         and files["original38/run_gate.py"] == ORIGINAL38_CONTROLLER_SHA
         and files["original38/original37/run_gate.py"] == ORIGINAL37_CONTROLLER_SHA
         and files["original38/original37/original36/run_gate.py"] == ORIGINAL36_CONTROLLER_SHA
         and files["original38/original37/original36/original35/run_gate.py"] == ORIGINAL35_CONTROLLER_SHA,
         "Previously accepted validators changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1 and review.get("status") ==
         "PASS_FIVE_NINE_FIRST_NINTH39_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS39_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
              "sha256": files["accepted_imports.json"], "expected_import_count": 39},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen" and claim.get("fence") == 1
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and pins.get("native_task_fence") == 1, "Exact owned task/fence snapshot differs")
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
         and target["source_imports"] == [FIRST38] and target["audit_imports"] == [target["module"]],
         "Selected single endpoint/dependency mapping differs")
    for role in ("source", "audit"):
        path = packet / relative(target[role + "_file"])
        need(files[target[role + "_file"]] == target[role + "_sha256"]
             and helper.imports(path.read_text()) == target[role + "_imports"],
             "Selected source/audit bytes or imports differ")
    source = (packet / target["source_file"]).read_text()
    audit = (packet / target["audit_file"]).read_text()
    source_review = read_json(packet / "current_source/INDEPENDENT_SOURCE_REVIEW.json")
    source_bindings = read_json(packet / "current_source/INDEPENDENT_BINDINGS.json")
    design = read_json(packet / "current_source/PUBLIC_API.json")
    need(files["current_source/INDEPENDENT_SOURCE_REVIEW.json"] == SOURCE_REVIEW_SHA
         and files["current_source/INDEPENDENT_BINDINGS.json"] == SOURCE_BINDINGS_SHA
         and source_review["schema"] == "p196-independent-firstninth-source-review-v1"
         and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate_commit"] == "fe3c8dcc80eb5b7eb7001438f65b806b65ad3ef8"
         and source_review["tree"] == "365a3d0d5fc4b989697727f524b4890294566bc2"
         and source_review["source"]["sha256"] == target["source_sha256"]
         and source_review["audit"]["sha256"] == target["audit_sha256"]
         and source_review["source"]["bytes"] == len(source.encode()) == 24542
         and source_review["audit"]["bytes"] == len(audit.encode()) == 4656
         and source_review["scope"] == {"original_binders": 19, "original_premises": 16,
             "extra_public_premises": 0, "endpoints": 1, "correlated_quadruples": 151,
             "accepted_inputs": 38, "pending_inputs": 1, "total_required_inputs": 39,
             "total_graph_nodes": 40, "project_edges": 69, "standard_edges": 5}
         and source_review["verification"]["check_count"] == 1761
         and source_review["verification"]["all_passed"] is True
         and source_review["dependency_qualification"]["current_native_admission"] is False
         and source_bindings["candidate"] == source_review["candidate_commit"]
         and source_bindings["complete_count"] == len(source_bindings["files"]) == 78,
         "Genuine FirstNinth source review, actual schema or historical dependency qualification differs")
    names = set()
    for row in source_bindings["files"]:
        name = row["path"]
        need(name not in names and row["passed"] is True
             and row["mode"] == row["actual_mode"] == "100644"
             and row["bytes"] == row["actual_size"]
             and row["git_blob_sha1"] == row["actual_git"]
             and files.get("current_source/" + name) == row["sha256"],
             "Genuine source review complete immutable binding differs: " + name)
        names.add(name)
        body = (packet / "current_source" / relative(name)).read_bytes()
        need(len(body) == row["bytes"]
             and hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest() == row["git_blob_sha1"],
             "Genuine current source packet raw Git identity differs: " + name)
    need(source.encode() == (packet / "current_source/draft/OuterElevenFiveNineNinthFirstSupport.lean.txt").read_bytes()
         and audit.encode() == (packet / "current_source/draft/ImportedAudit.lean.txt").read_bytes(),
         "New source or complete audit differs from the reviewed packet")
    short = endpoint.split(".")[-1]
    start = source.index("theorem " + short + "\n") + len("theorem " + short + "\n")
    literal = source[start:source.index(":= by", start)].rstrip()
    audit_literal = audit[audit.index("example\n") + len("example\n"):audit.index(" :=\n")].rstrip()
    prior = (packet / "first38_original/r64-five-nine-eighth-first-native/lean" /
             helper.module_path(FIRST38, ".lean")).read_text()
    prior_short = FIRST38_ENDPOINT.split(".")[-1]
    prior_start = prior.index("theorem " + prior_short + "\n") + len("theorem " + prior_short + "\n")
    prior_binders = prior[prior_start:prior.index(" :\n", prior_start)]
    rows_body = source.split("def firstNinthRows : List (Nat × Nat × Nat × Nat) :=\n", 1)[1].split("\ndef FirstNinthSupport", 1)[0].strip()
    literal_call = "FirstNinthSupport (columnSum d L 7) (Q (columnSum d L) L 7)\n        (columnSum d L 8) (Q (columnSum d L) L 8)"
    expanded = literal.replace(literal_call,
        "(columnSum d L 7, Q (columnSum d L) L 7, columnSum d L 8, Q (columnSum d L) L 8) ∈ " + rows_body)
    normalize = lambda text: re.sub(r"\s+", "", text)
    endpoint_rows = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(design["module"] == target["module"] and design["endpoint"] == endpoint
         and design["original_binders"] == 19 and design["original_premises"] == 16
         and design["new_public_premises"] == 0
         and design["telescope"] == prior_binders
         and literal[:literal.index(" :\n")] == prior_binders
         and literal == design["source_full_type"] == source_review["complete_source_type"]
         and audit_literal == design["literal_full_audit_type"] == source_review["complete_literal_audit_type"]
         and literal.count(literal_call) == 1 and normalize(expanded) == normalize(audit_literal)
         and len(re.findall(r"\(\d+, \d+, \d+, \d+\)", rows_body)) == 151
         and design["correlated_tuple_order"] == ["U7", "Q7", "U8", "Q8"]
         and design["correlated_tuple_count"] == 151
         and len(endpoint_rows) == 1 and endpoint_rows[0]["endpoint"] == endpoint
         and endpoint_rows[0]["source_type"] == literal and endpoint_rows[0]["literal_type"] == audit_literal
         and endpoint_rows[0]["full_literal_audit"] == audit
         and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == [endpoint]
         and len(re.findall(r"(?m)^theorem ", source)) == 1
         and not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac", source),
         "Original19/16 contract, exact151 correlated rows or full imported audit differs")
    baseline = load_original38(packet)
    handoff, manifest, modules, graph = validate_accepted39(packet, pins, helper, restore, baseline)
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and files["runtime_manifest.json"] == RUNTIME_SHA, "Exact full runtime differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def restore_and_bind39(packet, cache_root, import_root, original38_root, original37_root, original36_root,
                       old_import_root, evidence_root, handoff, manifest, modules, helper, restore, frozen):
    baseline = load_original38(packet)
    old_packet = packet / "original38"
    old_pins = read_json(old_packet / "gate_pins.json")
    original37 = baseline.load_original37(old_packet)
    old_handoff, old_manifest, old_modules, _ = baseline.validate_accepted38(
        old_packet, old_pins, helper, restore, original37)
    old_evidence = evidence_root / "original38"
    original38_snapshot, _, old_intake, original37_snapshot, original36_snapshot, original35_snapshot = baseline.restore_and_bind38(
        old_packet, cache_root, original38_root, original37_root, original36_root, old_import_root,
        old_evidence, old_handoff, old_manifest, old_modules, helper, restore, frozen)
    need(not import_root.exists() and not import_root.is_symlink(), "Current39 import root must be fresh")
    import_root.mkdir(parents=True, exist_ok=False)
    snapshot, plan, intake_rows = {}, {}, []
    old_by_name = {r["module"]: r for r in old_intake["modules"]}
    for name, row in old_modules.items():
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        restore.copy_exact(old_evidence / helper.module_path(name, ".lean"), source,
                           row["source"]["sha256"], row["source"]["bytes"])
        restore.copy_exact(original38_root / helper.module_path(name, ".olean"), obj,
                           row["object"]["sha256"], row["object"]["bytes"])
        intake_rows.append(dict(old_by_name[name], source_path=str(source), object_path=str(obj)))
        frozen[str(source)] = row["source"]["sha256"]
        frozen[str(original38_root / helper.module_path(name, ".olean"))] = row["object"]["sha256"]
        key = helper.module_path(name, ".olean").as_posix()
        snapshot[key] = row["object"]["sha256"]
        plan[key] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
    row = modules[FIRST38]
    source = evidence_root / helper.module_path(FIRST38, ".lean")
    obj = import_root / helper.module_path(FIRST38, ".olean")
    restore.copy_exact(packet / row["source"]["file"], source, FIRST38_SOURCE_SHA, 20353)
    restore.copy_exact(packet / row["object"]["file"], obj, FIRST38_OBJECT_SHA, FIRST38_OBJECT_BYTES)
    need(stat.S_IMODE(obj.stat().st_mode) == stat.S_IMODE(source.stat().st_mode) == 0o444
         and helper.imports(source.read_text()) == row["imports"],
         "Current First38 readonly mode or source imports differ")
    key = helper.module_path(FIRST38, ".olean").as_posix()
    snapshot[key] = FIRST38_OBJECT_SHA
    plan[key] = {"target": str(obj), "object_sha256": FIRST38_OBJECT_SHA}
    frozen[str(source)] = FIRST38_SOURCE_SHA
    intake_rows.append({"module": FIRST38, "imports": row["imports"],
        "source_path": str(source), "source_sha256": FIRST38_SOURCE_SHA, "source_bytes": 20353,
        "object_path": str(obj), "object_sha256": FIRST38_OBJECT_SHA, "object_bytes": FIRST38_OBJECT_BYTES,
        "source_provider": row["source"], "object_provider": row["object"],
        "original_acceptance": row["original_acceptance"], "original_source_mode": 420,
        "original_object_mode": 420, "current_normalized_mode": 292,
        "original_trace_sha256": None, "original_canonical_replay_key": None,
        "historical_current_context": row["current_context"],
        "original_unknown_fields": row["original_unknown_fields"]})
    need(len(snapshot) == len(plan) == len(intake_rows) == 39
         and set(snapshot) == set(helper.module_path(n, ".olean").as_posix() for n in modules),
         "Exact current39 intake inventory differs")
    restore.freeze_imports(import_root)
    need(restore.verify_unchanged(import_root, snapshot)
         and restore.verify_unchanged(original38_root, original38_snapshot)
         and restore.verify_unchanged(original37_root, original37_snapshot)
         and restore.verify_unchanged(original36_root, original36_snapshot)
         and restore.verify_unchanged(old_import_root, original35_snapshot),
         "Current39 or one of four original object roots/mode changed during data copy")
    intake = {"schema": "p196-r64-firstninth-accepted39-intake-v1", "status": "passed",
        "native_commands_run": 0, "old_source_compilations": 0, "old_replays": 0,
        "first38_compilations": 0, "first38_replays": 0,
        "modules": sorted(intake_rows, key=lambda r: r["module"]), "object_snapshot": snapshot,
        "original38_intake_sha256": digest(old_evidence / "intake.json"),
        "original38_object_snapshot": original38_snapshot,
        "original37_object_snapshot": original37_snapshot,
        "original36_object_snapshot": original36_snapshot, "original35_object_snapshot": original35_snapshot,
        "manifest_sha256": digest(packet / "accepted_imports.json"),
        "first38_object_sha256": FIRST38_OBJECT_SHA, "first38_object_bytes": FIRST38_OBJECT_BYTES,
        "first38_root_acceptance_commit": FIRST38_ADMISSION_COMMIT,
        "first38_root_acceptance_sha256": FIRST38_ADMISSION_SHA,
        "first38_retained_missing_evidence": handoff["retained_missing_evidence"],
        "first38_original_modes": {"source": 420, "object": 420}, "first38_current_mode": 292,
        "original_trace_key_fields_preserved": True, "canonical_key_updates": 0}
    restore.write_json(evidence_root / "intake.json", intake)
    return snapshot, plan, intake, original38_snapshot, original37_snapshot, original36_snapshot, original35_snapshot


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
    original38_root = import_root.with_name(import_root.name + "-original38")
    roots = (work, import_root, original38_root, original37_root, original36_root, old_import_root, cache_root, packet, runtime_root)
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
    original38_snapshot = None

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        result["original35_objects"] = {"status": "passed" if restore.verify_unchanged(old_import_root, old_snapshot) else "failed", "count": len(old_snapshot)}
        result["original36_objects"] = {"status": "passed" if restore.verify_unchanged(original36_root, original36_snapshot) else "failed", "count": len(original36_snapshot)}
        result["original37_objects"] = {"status": "passed" if restore.verify_unchanged(original37_root, original37_snapshot) else "failed", "count": len(original37_snapshot)}
        result["original38_objects"] = {"status": "passed" if restore.verify_unchanged(original38_root, original38_snapshot) else "failed", "count": len(original38_snapshot)}
        if (result["restored_objects"]["status"] != "passed"
                or result["original35_objects"]["status"] != "passed"
                or result["original36_objects"]["status"] != "passed"
                or result["original37_objects"]["status"] != "passed"
                or result["original38_objects"]["status"] != "passed"):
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
        snapshot, plan, intake, original38_snapshot, original37_snapshot, original36_snapshot, old_snapshot = restore_and_bind39(
            packet, cache_root, import_root, original38_root, original37_root, original36_root, old_import_root, evidence_root,
            handoff, manifest, modules, helper, restore, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), original35_count=35, original36_count=36, original37_count=37,
                      original38_count=38, accepted_first38_count=1,
                      original38_import_root=str(original38_root), original38_import_snapshot=original38_snapshot,
                      old_first38_source_compilations=0, old_first38_replays=0,
                      first38_root_acceptance_commit=FIRST38_ADMISSION_COMMIT,
                      first38_root_acceptance_sha256=FIRST38_ADMISSION_SHA,
                      first38_retained_missing_evidence=handoff["retained_missing_evidence"],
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
        record["acceptance_scope"] = "Only the one new FirstNinth full19/16 correlated endpoint; original38 and the archive-admitted First38 object remain unchanged inputs. Missing First38 console/original metadata remain explicitly unrecovered. No old proof execution, canonical ledger/key or main publication."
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
                record["failure_original38_modes"] = {"status": "passed" if restore.verify_unchanged(original38_root, original38_snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
