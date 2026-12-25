#!/usr/bin/env python3
"""Adopt retained successful34 bytes after the unchanged foundation157 install.

No archive reader, object-key recomputation, old-source parser, or ledger-entry
constructor is called. Only238 absent outputs and exact saved ledger bytes are
installed after authenticating the already-restored157 foundation.
"""
import hashlib
import json
import os
import re
import runpy
import sys
from pathlib import Path

BASE_SHA256 = "e0f5884c84b27f2900acfe9d0d02425e3df7b3694518f3ba359306d0c2847470"
BASE_INPUT_SHA256 = "d997ca115c4fd9a9216d1382c12d08a7cae8e517fb767cb8fd734eb228062c7b"
ORIGINAL_SOURCE = "35b524d052c2687cc5399040701e627effee5c86"
ORIGINAL_PUBLICATION = "feec303ae60bb0cd8115dd29ff167464c802e3e5"
ORIGINAL_RUN = 51798074596
ORIGINAL_JOB = 160134636973
RETENTION_ROOT = "research/checkpoints/494839-w20-post14-34-gate/accepted/51798074596"
STAGING = "w20-foundation191-original"
LEDGER = ".lake/kernel-replay-ok.json"
INPUT_SCHEMA = "p196-after34-26-foundation191-inputs-v1"
COUNTS = {"original_foundations": 157, "accepted_additions": 34, "objects": 191,
          "original_output_files": 1099, "new_output_writes": 238, "output_files": 1337,
          "original_ledger_entries": 6605, "actual_ledger_entries": 6639,
          "prior_explicit_keys": 120, "new_explicit_keys": 34,
          "explicit_keys": 154, "documented_absences": 7}
RECORD_NAMES = ("AUTHENTICATION.json", "OBJECT_INVENTORY.json", "OBJECT_RESOURCES.json",
                "ACCEPTED_OUTPUT_FILES.json", "COMPACT_FILE_AUTHENTICATION.json",
                "FULL_CLOSURE_METADATA_CHECK.json", "SOURCE_HASHES.json",
                "RESOURCE_LINEAGE.json", "HOSTED_CHECKS.json", "INNER_PASS.json")
ORIGINAL_RAW = json.loads(r'''{
  "artifact-source.json": {
    "bytes": 12768,
    "git_blob": "c0571eb6dbea4befbe770878aa9c2b677cd9f167",
    "sha256": "54355fc14db58973e06cb05e0f43162d9b80a0c48d447760def6fac4529c245c"
  },
  "artifact.json": {
    "bytes": 651,
    "git_blob": "f53c263bb1f8d053b07bae27334a16bddf58e1b7",
    "sha256": "8aa76513039df8050ed7cf942bb49adae54796ae7ec46dd415b6a108a0e68135"
  },
  "cache-binding.json": {
    "bytes": 1990495,
    "git_blob": "306194cb5c2d07097ac9746dec39d0bf5985ad54",
    "sha256": "4796d49618943e46d5f23deddef7bd734a5ad4f44efb5c7d4e7b8f4658a4285e"
  },
  "cache-files.json": {
    "bytes": 94862,
    "git_blob": "b1f84fe8045d9f2eaea1ee8cb0b0b2f6ca81abd3",
    "sha256": "c11b9c04873c846084c27714fe65007c5d81f75c927232a210278bfe1555ad4e"
  },
  "cohorts.json": {
    "bytes": 66295,
    "git_blob": "3b5f0573faf580e8c5aa8db92b5c764e20ab410c",
    "sha256": "18eaab62b19df8dd947806d6aea2196b3c5ca7bf8c70c40aabfaee846cae4730"
  },
  "prebuild-verification.json": {
    "bytes": 620375,
    "git_blob": "c84e1ffd00215477a4f7de78e662c5ed69893d3c",
    "sha256": "575739803efdc0c41ef1fe7367cb056768263b1ff898b10ec664651391517800"
  },
  "resource-monitor.json": {
    "bytes": 698258,
    "git_blob": "ca376d11662ff63b8ea9c3c0a1c54a56a2c33241",
    "sha256": "37db0b3a7f20fbf64eef0cbc3f3e8a27df66519b8271d896250e2fb231712c09"
  },
  "source_manifest.json": {
    "bytes": 8460,
    "git_blob": "6bf7ecfc50bb424b13800836e168bbad8e20e10e",
    "sha256": "1f2ca79d7ca8123170430d5b8ee51ac9028ebd94dc6616bfba3b598061cf9f2a"
  },
  "verification.json": {
    "bytes": 841704,
    "git_blob": "0b8e58dfb6c05c2935a27bd2c71ba4e8a6f96b37",
    "sha256": "df0bd7033b10965f98d4c71022bc1ff0128dc935363375efe59944c05b101484"
  }
}''')
SELECTED = frozenset(json.loads(r'''[
  "P196.W20ScalarT240.Terminal22FifteenSixFifthBound",
  "P196.W20ScalarT240.Terminal24EighteenFourthBound",
  "P196.W20ScalarT240.Terminal25FourteenThirteenEarlier",
  "P196.W20ScalarT240.Terminal25LargeThirdFourthGate",
  "P196.W20ScalarT240.Terminal25TenSevenFifthGate",
  "P196.W20ScalarT240.Terminal25To28ThirdProfile",
  "P196.W20ScalarT240.Terminal28ThirdDomain",
  "P196.W20ScalarT240.Terminal28ThirdLowerBound",
  "P196.W20ScalarT240.Terminal29ElevenThirdBound",
  "P196.W20ScalarT240.Terminal29ElevenThirteenEarlier",
  "P196.W20ScalarT240.Terminal29SixteenEightZeroCut",
  "P196.W20ScalarT240.Terminal30ThirteenHistory",
  "P196.W20ScalarT240.Terminal31EightTenTwelveHistory",
  "P196.W20ScalarT240.Terminal31TenNineFifthHistory",
  "P196.W20ScalarT240.Terminal31TenNineThirteenBEarlier",
  "P196.W20ScalarT240.Terminal31TenNineThirteenEarlier",
  "P196.W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory",
  "P196.W20ScalarT240.Terminal31TenThirdBounds",
  "P196.W20ScalarT240.Terminal31ThirdTenEarlier",
  "P196.W20ScalarT240.Terminal31ThirdThirteenEarlier",
  "P196.W20ScalarT240.Terminal31ThirdTwelveEarlyFourthHistory",
  "P196.W20ScalarT240.Terminal31ThirteenMiddleHistoryTen",
  "P196.W20ScalarT240.Terminal31TwelveSeventeenFourthCut",
  "P196.W20ScalarT240.Terminal31TwelveTwelveEarlyFifthHistory",
  "P196.W20ScalarT240.Terminal31TwelveTwelveFifth",
  "P196.W20ScalarT240.Terminal31TwelveTwelveSixth",
  "P196.W20ScalarT240.Terminal31TwelveTwelveUpstreamFourteen",
  "P196.W20ScalarT240.Terminal34SevenSixteenBounds",
  "P196.W20ScalarT240.Terminal34SixteenThirteenCut",
  "P196.W20ScalarT240.Terminal36ResidualThirtyThreeThreeCut",
  "P196.W20ScalarT240.Terminal36ResidualTwoHistories",
  "P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier",
  "P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenFourthHistory",
  "P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenMiddleHistory"
]'''))
SOURCE_HASH_PIN = {"git_blob": "aa164881797a4fe0f6affc8a5c0ceada19b9216e",
                   "bytes": 21811,
                   "sha256": "c1b3d8af0ad153ed2da20b70d3ddfea94dd098116ae6d200d7db50f2b8806745"}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical_json(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def pin3(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def byte_pin(value):
    return {key: value[key] for key in ("bytes", "sha256")}


def outputs(module):
    relative = module.replace(".", "/")
    lib = ".lake/build/lib/lean/" + relative
    ir = ".lake/build/ir/" + relative
    return {lib + suffix for suffix in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
        ir + ".c", ir + ".c.hash"}


def valid_pin(value, expected_path):
    need(isinstance(value, dict) and set(value) == {"path", "bytes", "sha256", "git_blob"}
         and value["path"] == expected_path
         and type(value["bytes"]) is int and 0 <= value["bytes"] <= 32 * 1024 * 1024
         and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None
         and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None,
         "Invalid immutable retained-file pin: " + expected_path)


def validate_inputs(h):
    need(h["schema"] == INPUT_SCHEMA and h["ready"] is True
         and h["counts"] == COUNTS, "Foundation191 custody is pending or scope differs")
    a = h["accepted"]
    need(a == {"source_commit": ORIGINAL_SOURCE, "receipt_commit": ORIGINAL_PUBLICATION,
               "run_id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB, "run_attempt": 1,
               "whole_workflow_conclusion": "success", "canonical_status": "passed"},
         "Exact original successful34 identity differs")
    need(isinstance(h["modules"], list) and len(h["modules"]) == 34
         and set(h["modules"]) == SELECTED and len(SELECTED) == 34,
         "Exact selected34 module set differs")
    need(isinstance(h["projects"], dict) and len(h["projects"]) == 34
         and sum(len(row["endpoints"]) for row in h["projects"].values()) == 44,
         "Original34 projects/44 endpoints differ")
    retained = h["retained"]
    need(set(retained) == {"commit", "root", "manifest"}
         and re.fullmatch(r"[0-9a-f]{40}", retained["commit"]) is not None
         and retained["root"] == RETENTION_ROOT,
         "Immutable successful34 retention locator is absent or differs")
    valid_pin(retained["manifest"], "RETENTION.json")
    paths = {path for module in SELECTED for path in outputs(module)}
    need(len(paths) == 238, "Selected seven-output scope overlaps")
    expected = {"raw/" + name: "raw/published/" + name + ".bin" for name in ORIGINAL_RAW}
    expected.update({"records/" + name: name for name in RECORD_NAMES})
    expected.update({"outputs/" + path: "selected-output-bytes/" + path + ".bin" for path in paths})
    expected["actual-ledger.json"] = "actual-ledger.json"
    need(set(h["files"]) == set(expected) and len(expected) == 258,
         "Exact retained raw/record/output/ledger file plan differs")
    for name, path in expected.items():
        valid_pin(h["files"][name], RETENTION_ROOT + "/" + path)
    for name, original in ORIGINAL_RAW.items():
        need(pin3(h["files"]["raw/" + name]) == original,
             "Original published raw receipt pin differs: " + name)
    need(pin3(h["files"]["records/SOURCE_HASHES.json"]) == SOURCE_HASH_PIN,
         "Original191 source hash map pin differs")
    need(sum(h["files"]["outputs/" + path]["bytes"] for path in paths) <= 128 * 1024 * 1024,
         "Selected retained bytes exceed bounded materialization")
    return paths


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, root = gate["settings"]()
    need(gate["sha"](root / "gate/foundation157.py") == BASE_SHA256
         and gate["sha"](root / "FOUNDATION157_INPUTS.json") == BASE_INPUT_SHA256,
         "Unchanged foundation157 helper/input packet differs")
    previous = runpy.run_path(str(root / "gate/foundation157.py"))
    prior_cfg, prior_root, _, _, safe, temp, base, _ = previous["runtime"]()
    need(prior_cfg == cfg and prior_root == root, "Foundation runtimes disagree")
    own_raw = gate["check_file"](root / "gate/foundation191.py",
                                  cfg["support_files"]["gate/foundation191.py"])
    need(digest(own_raw) == gate["sha"](root / "gate/foundation191.py"),
         "Foundation191 helper binding differs")
    h = cfg["foundation191"]
    need(gate["check_file"](root / "FOUNDATION191_INPUTS.json",
                            cfg["foundation191_inputs"]) == canonical_json(h),
         "Configured foundation191 input packet differs")
    validate_inputs(h)
    need(len(cfg["expected_existing157_sha256"]) == 157
         and len(cfg["expected_existing191_sha256"]) == 191
         and set(cfg["expected_existing191_sha256"])
             == set(cfg["expected_existing157_sha256"]) | SELECTED
         and not set(cfg["expected_existing157_sha256"]) & SELECTED
         and all(cfg["expected_existing191_sha256"][m] == v
                 for m, v in cfg["expected_existing157_sha256"].items()),
         "Current191 source union changes the original157 scope or hashes")
    return cfg, root, gate, safe, temp, base, h



def relative_retained_pin(record, h):
    prefix = h["retained"]["root"] + "/"
    need(record["path"].startswith(prefix), "Retained file is outside the exact custody root")
    return dict(record, path=record["path"][len(prefix):])

def materialized_marker(cfg, root, gate, h):
    return {"schema": "p196-foundation191-materialized-git-bytes-v1",
            "source_commit": os.environ["GITHUB_SHA"],
            "inputs_sha256": os.environ["INPUTS_SHA256"],
            "helper_sha256": gate["sha"](root / "gate/foundation191.py"),
            "foundation_input_sha256": gate["sha"](root / "FOUNDATION191_INPUTS.json"),
            "original_source_commit": ORIGINAL_SOURCE,
            "retention_commit": h["retained"]["commit"],
            "retention_manifest": h["retained"]["manifest"],
            "materialized_files": 258, "selected_output_files": 238,
            "archive_opened": False, "prior157_payloads_read": False,
            "object_keys_recomputed": False, "cache_or_ledger_modified": False}


def validate_retention(manifest, h):
    need(manifest["schema"] == "p196-original-success-artifact-retention-v2"
         and manifest["status"] == "ORIGINAL_SUCCESS_BYTES_RETAINED_AND_COMPACT_AUTHENTICATED"
         and manifest["compact_authentication_passed"] is True
         and manifest["inspection_error"] is None
         and manifest["original_source_commit"] == ORIGINAL_SOURCE
         and manifest["original_receipt_commit"] == ORIGINAL_PUBLICATION
         and manifest["original_run_id"] == ORIGINAL_RUN
         and manifest["original_job_id"] == ORIGINAL_JOB
         and manifest["original_conclusion"] == "success"
         and manifest["retention_root"] == RETENTION_ROOT
         and manifest["full_closure_inner_opened"] is False
         and manifest["full_closure_inner_bytes_rehashed"] is False
         and manifest["compiler_invoked"] is False and manifest["replay_invoked"] is False
         and manifest["cache_installed"] is False and manifest["live_ledger_modified"] is False,
         "Actual successful34 retention custody is absent or inconsistent")
    inner = manifest["inner_pass"]
    need(inner == {"started": True, "completed": True, "member_headers_read": 239,
                   "selected_output_files_read": 238, "actual_ledger_bytes_read": True,
                   "new_object_keys_computed": 1, "reused_object_keys_validated": 33,
                   "foundation_output_files_rehashed": 0, "full_closure_inner_opened": False},
         "Original one-pass selected custody record differs")
    for name, record in h["files"].items():
        relative = relative_retained_pin(record, h)
        need(manifest["files"].get(relative["path"]) == pin3(record),
             "Retention manifest does not bind requested file: " + name)


def materialize():
    cfg, root, gate, safe, temp, base, h = runtime()
    retained = h["retained"]
    gate["fetch_commit"](retained["commit"])
    directory = temp / STAGING
    need(not directory.is_symlink(), "Foundation191 staging redirects")
    directory.mkdir(exist_ok=True)
    need(directory.resolve() == directory
         and safe["read_regular"](directory, "MATERIALIZED.json", missing=True) is None,
         "Foundation191 bytes already materialized or staging redirects")
    manifest_raw = base["retained_bytes"](retained["commit"], retained["root"],
                                          retained["manifest"], safe)
    manifest = safe["json_data"](manifest_raw)
    validate_retention(manifest, h)
    base["store_exact"](directory, "RETENTION.json", manifest_raw, safe)
    for name, record in sorted(h["files"].items()):
        safe["checked_parts"](name)
        safe["checked_parts"](record["path"])
        relative = relative_retained_pin(record, h)
        raw = base["retained_bytes"](retained["commit"], retained["root"], relative, safe)
        base["store_exact"](directory, name, raw, safe)
    base["store_exact"](directory, "MATERIALIZED.json",
                        canonical_json(materialized_marker(cfg, root, gate, h)), safe)
    print("Retained238 outputs and exact saved ledger materialized from Git; no archive or cache access.")


def load_originals(state=None):
    cfg, root, gate, safe, temp, base, h = state or runtime()
    directory = temp / STAGING
    need(not directory.is_symlink() and directory.resolve() == directory,
         "Foundation191 staging redirects")
    marker = safe["json_data"](safe["read_regular"](directory, "MATERIALIZED.json"))
    need(marker == materialized_marker(cfg, root, gate, h), "Source-bound materialization marker differs")
    manifest_raw = safe["read_regular"](directory, "RETENTION.json")
    safe["check_pin"](manifest_raw, h["retained"]["manifest"], "Original retention manifest")
    manifest = safe["json_data"](manifest_raw)
    validate_retention(manifest, h)
    data = {}
    for name, record in h["files"].items():
        raw = safe["read_regular"](directory, name)
        safe["check_pin"](raw, record, "Materialized original: " + name)
        data[name] = raw
    prior = {}
    names = {"COMPOSED_LEDGER.json": "ledger", "OBJECT_INVENTORY.json": "objects",
             "OBJECT_RESOURCES.json": "resources", "OUTPUT_FILES.json": "outputs"}
    for name, key in names.items():
        record = cfg["foundation157"]["union_files"][name]
        need(record["path"] == "foundation157/" + name, "Original157 union path differs")
        raw = gate["check_file"](root / record["path"], record)
        prior[key + "_raw"] = raw
        prior[key] = safe["ledger_data"](raw) if key == "ledger" else safe["json_data"](raw)
    ledger_raw = data["actual-ledger.json"]
    return {"raw": {name: data["raw/" + name] for name in ORIGINAL_RAW},
            "records": {name: safe["json_data"](data["records/" + name]) for name in RECORD_NAMES},
            "payload": {name[len("outputs/"):]: raw for name, raw in data.items()
                        if name.startswith("outputs/")},
            "ledger_raw": ledger_raw, "ledger": safe["ledger_data"](ledger_raw),
            "prior": prior, "manifest": manifest}


def authenticate(originals=None, state=None):
    state = state or runtime()
    cfg, root, gate, safe, temp, base, h = state
    paths = validate_inputs(h)
    original = originals if originals is not None else load_originals(state)
    raw = original["raw"]
    need(set(raw) == set(ORIGINAL_RAW), "Original raw receipt coverage differs")
    for name, value in raw.items():
        safe["check_pin"](value, ORIGINAL_RAW[name], "Original published receipt: " + name)
    j = {name: safe["json_data"](value) for name, value in raw.items()}
    bound, verify = j["cache-binding.json"], j["verification.json"]
    prebuild, monitor = j["prebuild-verification.json"], j["resource-monitor.json"]
    cache, artifact = j["cache-files.json"], j["artifact-source.json"]
    records, prior = original["records"], original["prior"]
    need(set(records) == set(RECORD_NAMES), "Retained authentication records differ")
    objects, costs = records["OBJECT_INVENTORY.json"], records["OBJECT_RESOURCES.json"]
    auth, compact = records["AUTHENTICATION.json"], records["COMPACT_FILE_AUTHENTICATION.json"]
    closure = records["FULL_CLOSURE_METADATA_CHECK.json"]
    source_hashes = cfg["expected_existing191_sha256"]
    need(records["SOURCE_HASHES.json"] == source_hashes
         and bound["current_import_closure_sha256"] == source_hashes
         and set(source_hashes).issubset(verify["source_modules_sha256"])
         and {m: verify["source_modules_sha256"][m] for m in source_hashes} == source_hashes,
         "Original verifier191 source projection differs")
    need(len(prior["objects"]) == len(prior["resources"]) == 157
         and set(prior["objects"]) == set(prior["resources"])
             == set(cfg["expected_existing157_sha256"])
         and len(prior["outputs"]) == 1099 and len(prior["ledger"]) == 6605
         and bound["authenticated_foundation_objects"] == prior["objects"]
         and bound["prior_object_resources"] == prior["resources"]
         and bound["foundation_output_files"] == prior["outputs"],
         "Original157 metadata or6605 ledger scope differs")
    need(set(objects) == set(costs) == set(source_hashes)
         and all(objects[m] == v and costs[m] == prior["resources"][m]
                 for m, v in prior["objects"].items()),
         "Inherited157 object or resource record changed")
    need(set(prior["outputs"]) == {p for m in prior["objects"] for p in outputs(m)}
         and not set(prior["outputs"]) & paths and LEDGER not in prior["outputs"],
         "Original157 output coverage overlaps selected outputs")
    for module, obj in objects.items():
        need(obj["source_sha256"] == source_hashes[module]
             and costs[module]["actual_object_key"] == obj["actual_object_key"]
             and gate["numeric_cost"](costs[module]["known_same_object_compile_replay_seconds"]),
             "Source/object/resource identity differs: " + module)
    need(bound["source_commit"] == verify["source_commit"] == prebuild["source_commit"]
             == monitor["source_commit"] == ORIGINAL_SOURCE
         and verify["status"] == "passed" and verify["errors"] == []
         and all(verify["phases"][name]["status"] == "passed"
                 for name in ("rules", "build", "kernel_replay", "axioms"))
         and set(verify["requested_build_modules"]) == SELECTED
         and set(verify["requested_audit_projects"]) == set(h["projects"])
         and verify["phases"]["axioms"]["endpoint_entries_checked"] == 44
         and verify["phases"]["kernel_replay"]["requested_replay_count"] == 34
         and verify["phases"]["kernel_replay"]["accepted_unchanged_count"] == 0
         and verify["phases"]["kernel_replay"]["incomplete_count"] == 0,
         "Original canonical34 replay/44-endpoint result differs")
    keys = verify["phases"]["kernel_replay"]["accepted_module_keys"]
    need(set(keys) == SELECTED and set(bound["modules"]) == SELECTED
         and j["cohorts.json"]["selected_projects"] == h["projects"]
         and set(bound["projects"]) == set(h["projects"])
         and set(j["source_manifest.json"]["source_files"])
             == {"lean/" + m.replace(".", "/") + ".lean" for m in SELECTED},
         "Original selected modules/projects/source manifest differ")
    for module in SELECTED:
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(j["source_manifest.json"]["source_files"][path]["sha256"] == source_hashes[module],
             "Selected source hash differs: " + module)
    need(prebuild["status"] == "CANONICAL_RETURNED_ZERO" and prebuild["phase"] == "complete"
         and prebuild["errors"] == [] and prebuild["canonical_started"] is True
         and prebuild["canonical_returncode"] == 0
         and set(prebuild["canonical_added_ledger_modules"]) == SELECTED
         and prebuild["prebuild_target_count"] == 1
         and prebuild["preserved_foundation_count"] == 157
         and prebuild["preserved_unreplayed_count"] == 33
         and monitor["status"] == "passed" and monitor["violations"] == []
         and monitor["actual_canonical_returncode"] == 0
         and monitor["module_limit_seconds"] == monitor["invocation_limit_seconds"] == 1200
         and monitor["memory_limit_bytes"] == 6442450944,
         "Original one-build/thirty-three-reuse result or limits differ")

    payload, ledger_raw, ledger = original["payload"], original["ledger_raw"], original["ledger"]
    need(set(payload) == paths and set(cache["modules"]) == SELECTED
         and cache["schema"] == 1 and cache["ledger"] == LEDGER
         and set(cache["files"]) == paths | {LEDGER}
         and len(cache["files"]) == 239, "Selected compact metadata/file scope differs")
    for module, names in cache["modules"].items():
        need(len(names) == 7 and set(names) == outputs(module),
             "Selected module seven-output set differs")
    need(artifact["schema"] == 2 and artifact["status"] == "accepted-canonical-build-artifact"
         and artifact["source_commit"] == ORIGINAL_SOURCE
         and artifact["run_id"] == ORIGINAL_RUN and artifact["run_attempt"] == 1
         and artifact["repository"] == "taco-jpg/p196-algorithm"
         and artifact["toolchain"] == "leanprover/lean4:v4.19.0"
         and set(artifact["objects"]) == SELECTED
         and j["artifact.json"]["source_commit"] == ORIGINAL_SOURCE
         and j["artifact.json"]["run_id"] == ORIGINAL_RUN,
         "Original accepted compact artifact identity differs")
    for name, fingerprint in artifact["evidence_sha256"].items():
        need(name in raw and digest(raw[name]) == fingerprint,
             "Original artifact raw evidence digest differs")
    accepted_outputs = records["ACCEPTED_OUTPUT_FILES.json"]
    need(set(accepted_outputs) == {"lean/" + p for p in paths},
         "Original238 accepted-output index differs")
    need(closure["schema"] == "p196-opaque-full-closure-metadata-check-v1"
         and closure["status"] == "OUTER_METADATA_MATCHES_COMPACT_SELECTED_BYTES_AND_PRIOR_FOUNDATIONS"
         and closure["declared_module_count"] == 191 and closure["declared_file_count"] == 1338
         and closure["selected_actual_byte_comparisons"] == 238
         and closure["prior_foundation_metadata_comparisons"] == 1099
         and closure["full_inner_opened"] is False
         and closure["full_inner_member_bytes_rehashed"] is False
         and closure["source_map"] == source_hashes,
         "Original opaque full191 metadata check differs")
    final_outputs = dict(prior["outputs"])
    for path, value in payload.items():
        record = cache["files"][path]
        need(record["archive_type"] == "regular" and type(record["source_mode"]) is int
             and record["dereferenced_source_symlink"] is False,
             "Selected output is not an original regular file")
        safe["check_pin"](value, record, "Actual selected output")
        safe["check_pin"](value, h["files"]["outputs/" + path], "Retained selected output")
        need(accepted_outputs["lean/" + path] == pin3(h["files"]["outputs/" + path])
             and compact["actual_inner_files"][path] == byte_pin(record),
             "Selected output index or original compact identity differs")
        final_outputs[path] = record
    need(len(final_outputs) == 1337
         and set(closure["declared_file_metadata"]) == set(final_outputs) | {LEDGER},
         "Full191 declared output coverage differs")
    for path, record in final_outputs.items():
        declared = closure["declared_file_metadata"][path]
        need(all(declared[k] == record[k] for k in
                 ("bytes", "sha256", "source_mode", "archive_type")),
             "Full191 declared output metadata differs: " + path)
    safe["check_pin"](ledger_raw, h["files"]["actual-ledger.json"], "Actual retained ledger")
    safe["check_pin"](ledger_raw, cache["files"][LEDGER], "Original compact ledger")
    need(safe["ledger_data"](ledger_raw) == ledger and len(ledger) == 6639
         and set(ledger) - set(prior["ledger"]) == SELECTED
         and set(prior["ledger"]).issubset(ledger)
         and all(ledger[m] == k for m, k in prior["ledger"].items())
         and all(ledger[m] == k for m, k in keys.items())
         and prebuild["ledger_before_sha256"] == digest(prior["ledger_raw"])
         and prebuild["precanonical_ledger_sha256"] == digest(prior["ledger_raw"])
         and prebuild["ledger_after_sha256"] == digest(ledger_raw),
         "Exact saved6639 ledger does not preserve the original6605 entries")
    need(compact["actual_inner_files"][LEDGER] == byte_pin(cache["files"][LEDGER])
         and byte_pin(closure["declared_file_metadata"][LEDGER]) == byte_pin(cache["files"][LEDGER])
         and set(compact["actual_inner_files"]) == paths | {LEDGER},
         "Actual and declared ledger/output file identities differ")
    prior_keys, peers = bound["accepted_prior_module_keys"], bound["receipt_authenticated_unselected_keys"]
    need(len(prior_keys) == 120 and not set(prior_keys) & SELECTED
         and all(prior["ledger"].get(m) == key == ledger.get(m) for m, key in prior_keys.items())
         and len(peers) == 7 and set(peers).issubset(prior["objects"])
         and not set(peers) & set(ledger)
         and all(ledger.get(m) == value for m, value in bound["foundation_ledger_entries"].items()),
         "Original120 explicit keys or seven documented absences changed")
    need(compact["schema"] == "p196-original-compact-payload-authentication-v2"
         and compact["status"] == "ACTUAL_SELECTED_BYTES_AND_LEDGER_AUTHENTICATED"
         and compact["selected_objects"] == {m: objects[m] for m in SELECTED}
         and compact["new_canonical_entries"] == keys
         and compact["actual_saved_ledger"] == pin3(h["files"]["actual-ledger.json"])
         and compact["composed_baseline_entries_preserved"] == 6605
         and compact["inner_stream_passes"] == 1
         and compact["new_object_keys_computed"] == 1
         and compact["prior_object_keys_compared_without_recomputation"] == 33
         and compact["compact_output_byte_files_retained"] == 238
         and compact["prior_payload_Git_identities_preserved"] == 231
         and compact["new_payload_Git_identities"] == 7
         and compact["accepted_output_index"] == pin3(h["files"]["records/ACCEPTED_OUTPUT_FILES.json"])
         and compact["full_closure_inner_opened"] is False
         and compact["compiler_invoked"] is False and compact["replay_invoked"] is False
         and compact["cache_installed"] is False and compact["live_ledger_modified"] is False,
         "Original compact authentication contract differs")
    for module in SELECTED:
        obj, declared = objects[module], artifact["objects"][module]
        need(obj["actual_object_key"] == declared["accepted_key"] == keys[module]
             and obj["olean_sha256"] == declared["olean_sha256"]
             and obj["trace_sha256"] == declared["trace_sha256"],
             "Accepted selected object/key identity differs")
        stem = ".lake/build/lib/lean/" + module.replace(".", "/")
        for suffix in (".olean", ".ilean", ".trace"):
            need(obj[suffix] == byte_pin(cache["files"][stem + suffix]),
                 "Selected object component identity differs")
        need(obj["olean_sha256"] == obj[".olean"]["sha256"]
             and obj["trace_sha256"] == obj[".trace"]["sha256"],
             "Object and component hashes disagree")

    current_costs = bound["current_object_resource_costs"]
    reused = bound["prior_unreplayed_object_resources"]
    need(set(current_costs) == SELECTED and len(reused) == 33
         and set(reused).issubset(SELECTED)
         and SELECTED - set(reused)
             == {"P196.W20ScalarT240.Terminal31TwelveTwelveUpstreamFourteen"},
         "Original33 plus one-fresh resource scope differs")
    origins = {}
    for module, old in reused.items():
        run_id = old["original_run_id"]
        origins[run_id] = origins.get(run_id, 0) + 1
        need(old["actual_object_key"] == objects[module]["actual_object_key"]
             and old["accepted"] is False and old["official_replay_performed"] is False
             and old["failed_source_costs_applied"] is False,
             "Unreplayed object history was relabelled")
    need(origins == {51757534685: 6, 51769738906: 13, 51777016586: 12, 51787931614: 2},
         "Exact6+13+12+2 resource origins differ")
    for module, current in current_costs.items():
        obj = objects[module]
        need(current["actual_object_key"] == current["actual_accepted_key"] == keys[module]
             and current["no_historical_cost_reset"] is True,
             "Accepted cumulative cost belongs to another object")
        prior_seconds = 0
        if module in reused:
            need(current["original_unreplayed_object_cost_record"] == reused[module],
                 "Exact original reused-object cost record changed")
            prior_seconds = reused[module]["known_same_object_compile_replay_seconds"]
        else:
            need("original_unreplayed_object_cost_record" not in current,
                 "Fresh object has an invented prior cost record")
        total = current["known_same_object_compile_replay_seconds"]
        now = current["recognized_current_compile_replay_seconds"]
        need(gate["numeric_cost"](total) and gate["numeric_cost"](now)
             and current["recognized_prior_compile_seconds"] == prior_seconds
             and abs(total - (prior_seconds + now)) <= 1e-9 and total <= 1200,
             "Actual cumulative same-object cost was reset or exceeds the original bound")
        expected = dict(current)
        expected.update(
            source_sha256=obj["source_sha256"], olean_sha256=obj["olean_sha256"],
            trace_sha256=obj["trace_sha256"], source_commit=ORIGINAL_SOURCE,
            run_id=ORIGINAL_RUN, current_gate_selected=True, canonical_replayed=True,
            resource_receipt=ORIGINAL_RAW["resource-monitor.json"],
            native_invocations=[row for row in monitor["invocations"]
                                if row.get("module") == module
                                and row["kind"] in ("compile", "replay")],
            failed_source_costs_included=False)
        need(costs[module] == expected, "Complete accepted resource record differs")
    lineage = records["RESOURCE_LINEAGE.json"]
    failures = {name: bound[name] for name in (
        "prior_failed_source_cost_history", "earlier_failed_source_cost_history",
        "oldest_failed_source_cost_history", "earliest_failed_source_cost_history")}
    need(lineage["schema"] == "p196-success-original-resource-lineage-v1"
         and lineage["prior157_records_preserved_exactly"] is True
         and lineage["prior33_records_preserved_exactly"] is True
         and lineage["current_selected_records"] == current_costs
         and lineage["failed_source_cost_histories"] == failures
         and lineage["failed_source_costs_applied_to_new_objects"] is False
         and lineage["current_raw_resource_pin"] == ORIGINAL_RAW["resource-monitor.json"]
         and lineage["compiler_invoked_by_retention"] is False
         and lineage["replay_invoked_by_retention"] is False,
         "Failed-source histories or accepted resource lineage differ")
    hosted = records["HOSTED_CHECKS.json"]
    need(hosted["status"] == "ORIGINAL81_FIXTURES_AND_SELECTED34_PARSER_AUTHENTICATED"
         and hosted["actual_hosted_fixture_count"] == 81
         and {name: row["tests_run"] for name, row in hosted["fixtures"].items()}
             == {"w20-foundation43-fixtures": 31, "w20-foundation157-fixtures": 16,
                 "w20-partial-retry-fixtures": 16, "w20-prebuild-fixtures": 18}
         and hosted["retention_executed_fixtures"] is False
         and hosted["retention_executed_parser"] is False,
         "Original81 hosted fixture/parser authentication differs")
    validate_retention(original["manifest"], h)
    need(records["INNER_PASS.json"] == original["manifest"]["inner_pass"],
         "Original compact pass record differs")
    need(auth["schema"] == "p196-success-compact-and-inherited-foundation-authentication-v1"
         and auth["status"] == "PASS_COMPACT_SELECTED_BYTES_LEDGER_AND_INHERITED_FOUNDATION_METADATA"
         and auth["source_commit"] == ORIGINAL_SOURCE
         and auth["receipt_commit"] == ORIGINAL_PUBLICATION
         and auth["run_id"] == ORIGINAL_RUN and auth["job_id"] == ORIGINAL_JOB
         and auth["whole_original_workflow_conclusion"] == "success"
         and auth["published_raw_pins"] == ORIGINAL_RAW
         and auth["actual_selected_keys"] == keys
         and auth["actual_saved_ledger"] == pin3(h["files"]["actual-ledger.json"])
         and auth["all_original_saved_entries_preserved"] is True
         and auth["documented_absences_preserved"] == sorted(peers)
         and auth["selected_compact_inner_passes"] == 1
         and auth["actual_compact_output_bytes_retained"] == 238
         and auth["prior231_output_Git_identities_preserved"] is True
         and auth["new_object_keys_recomputed_from_original_bytes"] == 1
         and auth["prior33_object_keys_compared_without_recomputation"] is True
         and auth["foundation_object_keys_recomputed"] is False
         and auth["full_closure_inner_opened"] is False
         and auth["full_closure_inner_bytes_rehashed"] is False
         and auth["prior157_resource_records_preserved_exactly"] is True
         and auth["prior33_unreplayed_records_preserved_exactly"] is True
         and auth["current_selected_resource_records"] == current_costs
         and auth["historical_failed_source_costs_kept_separate"] is True
         and auth["actual_hosted_fixture_count"] == 81
         and auth["actual_hosted_fixture_records"] == hosted["fixtures"]
         and auth["retention_executed_fixtures_or_parser"] is False
         and auth["compiler_or_checker_executed_by_retention"] is False
         and auth["cache_installed"] is False and auth["live_ledger_modified"] is False
         and auth["ledger_entries_synthesized"] is False
         and auth["ref_mutated"] is False
         and auth["acceptance_inferred_from_unaccepted_archive"] is False,
         "Complete original compact/inherited-foundation authentication differs")
    scope = {"selected_modules": 34, "preserved_foundations": 157, "total_objects": 191,
             "new_selected_outputs": 238, "old_foundation_outputs": 1099,
             "old_ledger_entries": 6605, "new_ledger_entries": 6639,
             "compact_archive_files": 239, "full_closure_files": 1338}
    need(all(auth["counts"][name] == value for name, value in scope.items()),
         "Original authentication counts differ")
    result = {
        "schema": 1, "status": "accepted34-and-authenticated-foundation191-authenticated",
        "source_commit": os.environ["GITHUB_SHA"], "inputs_sha256": os.environ["INPUTS_SHA256"],
        "helper_sha256": gate["sha"](root / "gate/foundation191.py"),
        "foundation_input_sha256": gate["sha"](root / "FOUNDATION191_INPUTS.json"),
        "accepted": h["accepted"], "retained": h["retained"],
        "objects": objects, "prior_object_resources": costs,
        "accepted_prior_module_keys": prior_keys, "accepted_module_keys": keys,
        "receipt_authenticated_unselected_keys": peers,
        "foundation_output_files": final_outputs,
        "ledger_entries_for_closure": {m: ledger.get(m) for m in objects},
        "actual_ledger_entries": 6639, "actual_ledger_sha256": digest(ledger_raw),
        "actual_saved_ledger_file": h["files"]["actual-ledger.json"],
        "full_closure_source_count": 191, "full_closure_file_count": 1338,
        "original_retained_bytes_authenticated": True,
        "original157_resources_unchanged": True,
        "original_ledger_entries_preserved": True,
        "actual_saved_ledger_adopted": False,
        "ledger_composed_in_this_adoption": False, "ledger_entries_synthesized": False,
        "no_ledger_keys_synthesized": True, "object_keys_recomputed": False,
        "prior157_sources_reparsed": False, "full191_inner_archive_opened": False,
        "any_archive_opened_by_this_helper": False,
        "failed_source_costs_applied_to_other_objects": False,
        "failed_source_cost_histories": failures,
        "compiler_or_checker_executed": False, "native_invocations": 0,
        "live_cache_or_ledger_modified": False,
    }
    return result, original


def bind_current_base(result, original, state):
    cfg, root, gate, safe, temp, base, h = state
    prior = original["prior"]
    first_raw = safe["read_regular"](temp, "w20-foundation157-intake.json")
    first = safe["json_data"](first_raw)
    need(first["schema"] == 1
         and first["status"] == "accepted14-and-authenticated-foundation157-restored"
         and first["source_commit"] == os.environ["GITHUB_SHA"]
         and first["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and first["helper_sha256"] == BASE_SHA256
         and first["foundation_input_sha256"] == BASE_INPUT_SHA256
         and first["full_closure_source_count"] == 157
         and first["full_closure_file_count"] == 1100
         and first["installed_output_count"] == 1099
         and first["selected_output_writes_permitted"] == 98
         and first["full_closure_ledger_written"] is True
         and first["objects"] == prior["objects"]
         and first["prior_object_resources"] == prior["resources"]
         and first["foundation_output_files"] == prior["outputs"]
         and first["ledger_entries_for_closure"]
             == {m: prior["ledger"].get(m) for m in prior["objects"]}
         and first["composed_actual_ledger_entries"] == 6605
         and first["composed_actual_ledger_sha256"] == digest(prior["ledger_raw"])
         and first["ledger_after_closure_sha256"] == digest(prior["ledger_raw"])
         and first["ledger_entries_synthesized"] is False
         and first["no_ledger_keys_synthesized"] is True
         and first["original143_outputs_unchanged"] is True
         and first["original143_resources_unchanged"] is True
         and first["original_ledger_byte_files_preserved"] is True
         and first["native_invocations"] == 0
         and first["compiler_or_checker_executed"] is False
         and first["failed_source_costs_applied_to_other_objects"] is False,
         "Exact unchanged current157 installation is unavailable")
    prior_keys = first["accepted_prior_module_keys"]
    added_keys = first["accepted_module_keys"]
    need(len(prior_keys) == 106 and len(added_keys) == 14
         and not set(prior_keys) & set(added_keys)
         and {**prior_keys, **added_keys} == result["accepted_prior_module_keys"]
         and first["receipt_authenticated_unselected_keys"]
             == result["receipt_authenticated_unselected_keys"],
         "Current157 installation changed original120 keys or seven absences")
    repo = Path.cwd() / "lean"
    need(safe["read_regular"](repo, LEDGER) == prior["ledger_raw"],
         "Current installed6605 ledger bytes differ")
    for path, record in prior["outputs"].items():
        safe["check_pin"](safe["read_regular"](repo, path), record, "Preserved157 output")
    for path in original["payload"]:
        need(safe["read_regular"](repo, path, missing=True) is None,
             "New selected output already exists before adoption: " + path)
    need(safe["read_regular"](temp, "w20-foundation191-intake.json", missing=True) is None,
         "Foundation191 installation receipt already exists")
    planned = dict(result)
    planned.update(base_intake_sha256=digest(first_raw),
                   original157_outputs_unchanged=True,
                   original_ledger_byte_files_preserved=False)
    return planned, first_raw


def plan():
    state = runtime()
    cfg, root, gate, safe, temp, base, h = state
    result, original = authenticate(state=state)
    planned, _ = bind_current_base(result, original, state)
    base["store_exact"](temp, "w20-foundation191-provenance.json",
                        canonical_json(planned), safe)
    print("Original191 metadata and238 retained outputs authenticated against the installed157 base.")


def install():
    state = runtime()
    cfg, root, gate, safe, temp, base, h = state
    result, original = authenticate(state=state)
    planned, first_raw = bind_current_base(result, original, state)
    plan_raw = safe["read_regular"](temp, "w20-foundation191-provenance.json")
    need(safe["json_data"](plan_raw) == planned,
         "Source-bound foundation191 adoption plan differs")
    repo = Path.cwd() / "lean"
    before = original["prior"]["ledger_raw"]
    for path, raw in sorted(original["payload"].items()):
        need(safe["read_regular"](repo, path, missing=True) is None,
             "Selected target appeared after the complete absence check")
        safe["atomic_write"](repo, path, raw, None)
    need(safe["read_regular"](repo, LEDGER) == before,
         "Selected output installation modified the old ledger early")
    for path, record in planned["foundation_output_files"].items():
        safe["check_pin"](safe["read_regular"](repo, path), record, "Installed191 output")
    need(safe["read_regular"](temp, "w20-foundation157-intake.json") == first_raw,
         "Original157 installation receipt changed")
    base["store_exact"](temp, "w20-foundation191-original157-ledger.json", before, safe)
    base["store_exact"](temp, "w20-foundation191-prebuild-ledger.json",
                        original["ledger_raw"], safe)
    safe["atomic_write"](repo, LEDGER, original["ledger_raw"], before)
    need(safe["read_regular"](repo, LEDGER) == original["ledger_raw"],
         "Exact actual6639 ledger installation differs")
    final = dict(planned)
    final.update(status="accepted34-and-authenticated-foundation191-restored",
                 installed_output_count=1337, selected_output_writes_permitted=238,
                 full_closure_ledger_written=True,
                 ledger_after_closure_sha256=digest(original["ledger_raw"]),
                 actual_saved_ledger_adopted=True,
                 original157_outputs_unchanged=True,
                 original157_resources_unchanged=True,
                 original_ledger_byte_files_preserved=True,
                 live_cache_or_ledger_modified=True)
    base["store_exact"](temp, "w20-foundation191-intake.json", canonical_json(final), safe)
    print("Original191 foundations restored;238 selected outputs and exact saved6639 ledger adopted.")


if __name__ == "__main__":
    need(len(sys.argv) == 2 and sys.argv[1] in ("materialize", "plan", "install"),
         "Use materialize, plan or install")
    {"materialize": materialize, "plan": plan, "install": install}[sys.argv[1]]()
