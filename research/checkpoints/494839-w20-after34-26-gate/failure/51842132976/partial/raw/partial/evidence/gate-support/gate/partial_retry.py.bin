#!/usr/bin/env python3
"""Restore one authenticated, unreplayed object from retained Git byte copies.

Source-bound metadata preserves the original191 foundation, one exact compile
cost and the distinct interrupted-source history. Only seven absent selected
outputs are written. This helper has no archive/native process, old payload
reader, object-key calculation or ledger writer.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import runpy
import sys

ORIGINAL = "e95a7fa2922106bffe90fdc94b499057c3d56dcd"
RUN_ID = 51816637803
JOB_ID = 160193773267
MODULE = "P196.W20ScalarT240.Terminal20SevenFourCut"
FAILED = "P196.W20ScalarT240.Terminal20ThreeTwelveNineTwoCut"
REUSED = frozenset([MODULE])
OBJECT_KEY = "48a516b84b6f8e1f22f40b95ccbe8cd168789af8e8f57af2ed107542a1a55e02"
COMPILE_SECONDS = 83.450907981
FAILED_SECONDS = 1200.2322596860001
FOUNDATION_SHA256 = "09daaf0a55a4323a4781cff11d06c40d7b92886f1e23877f72db69eb42b2e659"
FOUNDATION_INPUT_SHA256 = "73c21fee947ffe23d2979ecaa7d960a5e63d65400c7bfbbffc1e01979976a81a"
RETENTION_ROOT = "research/checkpoints/494839-w20-after34-26-gate/failure/51816637803/partial"
STAGING = "w20-partial-retry-original"
REPORT = "w20-partial-retry-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
INPUT_SCHEMA = "p196-after34-26-one-unreplayed-inputs-v1"
MATERIALIZED_SCHEMA = "p196-after34-26-one-git-bytes-materialized-v1"
COUNTS = dict(selected_modules=26, projects=26, endpoints=35,
              foundation_modules=191, reused_unreplayed_modules=1,
              preserved_modules=192, preserved_outputs=1344, prebuild_modules=25,
              expected_canonical_first_replays=26, expected_final_ledger_entries=6665)
RAW_NAMES = ("INPUTS.json", "w20-prebuild-verification.json", "w20-resource-monitor.json",
             "w20-downstream-cache-binding.json", "w20-foundation191-intake.json")
RECORD_NAMES = ("AUTHENTICATION.json", "NEW_OBJECTS.json", "NEW_OBJECT_RESOURCES.json",
                "NEW_OUTPUT_FILES.json", "OBJECT_INVENTORY.json", "OBJECT_RESOURCES.json",
                "CURRENT_FAILED_SOURCE_HISTORY.json", "INNER_PASS.json")
IMMUTABLE = json.loads(r'''{
  "raw/INPUTS.json": {
    "bytes": 561062,
    "git_blob": "69a7b1b0746acf58801e91ac8448286f5b884009",
    "sha256": "5009d633de54d12974c3e9cf49c87204a57176e636a67ccd73d8a45f6ccc55dc"
  },
  "raw/w20-prebuild-verification.json": {
    "bytes": 665235,
    "git_blob": "ab47e2b346afc67bf01df34d64d69e0d5363baa0",
    "sha256": "e470c64f71777f90500b6184ecedd8be968664d8e045238230b2617a8fecf1af"
  },
  "raw/w20-resource-monitor.json": {
    "bytes": 703269,
    "git_blob": "409e435a6b77efdd52e9fd9fb4fe2ce072a28140",
    "sha256": "3b1362fa6caa5a2888c4b4209b5592ac023b37552a6cf0f970fce38e8cb5319a"
  },
  "raw/w20-downstream-cache-binding.json": {
    "bytes": 1481954,
    "git_blob": "e67d00fd3f30d3cef739abc8990531a15ad590ec",
    "sha256": "e7927bed362918038804ccd82ca18c493386572dbe8039e7e13e5cf39af05f8e"
  },
  "raw/w20-foundation191-intake.json": {
    "bytes": 1462183,
    "git_blob": "834decac88a51d84046b1a7e035f01c281ff88d0",
    "sha256": "02d0f57c5e33f0aa1714852d6d189a4b14ff5d0f90cfad82563e6200ec6a7a5b"
  },
  "records/AUTHENTICATION.json": {
    "bytes": 13538,
    "git_blob": "688c5ff501ed17815043c15338d93eceb60132c3",
    "sha256": "d8cafe2fcd8fa909b6795ddb6f052de92c8cdc67baed155fc69bdafc7cf0e787"
  },
  "records/NEW_OBJECTS.json": {
    "bytes": 1100,
    "git_blob": "b41c2f18a0b08362e223fb9d3bc61cdf83ee7158",
    "sha256": "b1d92cd893fbf4bf56fb71e90f6388cba84ead0f650ca084aff6708124676ea4"
  },
  "records/NEW_OBJECT_RESOURCES.json": {
    "bytes": 2836,
    "git_blob": "0b5f3a0061ede5d15fe3ce67070cd3861dde16b4",
    "sha256": "c3dd760b7bca0d294c5bb1a0289cd7f5012deec2e076b70c821b4ed0030cb554"
  },
  "records/NEW_OUTPUT_FILES.json": {
    "bytes": 1718,
    "git_blob": "c21b5da302752c5682f12c0ed3cff7a9d54a8346",
    "sha256": "3659c151da14dd37c75768eaed98940e1ba89a05807b21adddae5f29c751b4f5"
  },
  "records/OBJECT_INVENTORY.json": {
    "bytes": 152701,
    "git_blob": "94f2944bfbc0416d4f6df7c990e0e71a715ce92c",
    "sha256": "a6585b421f0e7142d6cf075a0dc8f3ca78e42e836497e5ca1d7a142659295b71"
  },
  "records/OBJECT_RESOURCES.json": {
    "bytes": 638645,
    "git_blob": "30184d9e79a82a76a67f8684c1f27f78bb3f9ada",
    "sha256": "ade17c4449310869e336376430258c5655711179181eaa414787a67f54e1f78a"
  },
  "records/CURRENT_FAILED_SOURCE_HISTORY.json": {
    "bytes": 5388,
    "git_blob": "7e592320f748cc481095d00e9a636a39edeef62e",
    "sha256": "63fb123be193f14edf62f1c4fafc99403a31e4b38ac2cba75ee1d6c6ede7c4a5"
  },
  "records/INNER_PASS.json": {
    "bytes": 209,
    "git_blob": "7c242d7679c54941304eb418f633e7522c5856ad",
    "sha256": "d16baa20b39064f8265fa041b9b381826ed5e00a0c2013b4be928c404d22be59"
  },
  "ledger/actual-ledger.json": {
    "bytes": 740298,
    "git_blob": "89f841270c2191b189d3ec64e757b319880b001c",
    "sha256": "4d4310d60c509f506e3c605d6a7f35711fa378ee54eae075e5fcd6e95fd440e4"
  },
  "output_files": {
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal20SevenFourCut.c": {
      "bytes": 2337,
      "git_blob": "3d905d2810ce0d50a1c47013b0f7acdbad113e85",
      "sha256": "b7c5d787e14e1fe9ba124d5062a1cab96b6aade22cd01bcfef908e6874ea892d"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal20SevenFourCut.c.hash": {
      "bytes": 20,
      "git_blob": "c3c2caa9ad1e88997206d43c7a31f3b7d1dfc987",
      "sha256": "6d8778b8baf14fb419d2b44a60c2c7cad3c6617a84914ac43cabc1d60045ba57"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.ilean": {
      "bytes": 74288,
      "git_blob": "b36163b3d56d893cbcc05649604dacc858572f50",
      "sha256": "963744253312d169b850ba6bff1394e6ec5cab60068c961e1e57cef9f8bd3736"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.ilean.hash": {
      "bytes": 20,
      "git_blob": "35a63287d3986ce9f9a4e315ec33dd9367513253",
      "sha256": "88859cd885b9a8253919c7e0e7a61d2ed82dc605986f2d5369c3e7d932ff50b1"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.olean": {
      "bytes": 9098608,
      "git_blob": "7b6d486e9e35216893157ed79b9d37a10bac0fe3",
      "sha256": "af2e2d757ecc548e76929c32dbc5a17a64993226b3b911e90a0dbeef6d161b1c"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.olean.hash": {
      "bytes": 20,
      "git_blob": "cdbd5b83c40e8d2f8dfa3218bf57901ebe6881e1",
      "sha256": "d1098128489cc0dfec0c02d21b015f774f673caa3c6cb6c665700b01b79170ad"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.trace": {
      "bytes": 1555,
      "git_blob": "7ca40d298e8ef04a40d115c58cdda5400d637f3e",
      "sha256": "21bfd0c2ced7f0b5ec9ec40a65bdf83c5d697395e5bdb2e83b1f2fb199a465ac"
    }
  },
  "failed_source": {
    "bytes": 64136,
    "git_blob": "914e7feb1dfbd8fccd96cd7f9fb43a2d5b275f95",
    "sha256": "3ef27aa0508ee06ef564a8c8d6fd5ce7e774a58a043b3c0798363f24a78e236f"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal20SevenFourCut.c": {
    "bytes": 2337,
    "git_blob": "3d905d2810ce0d50a1c47013b0f7acdbad113e85",
    "sha256": "b7c5d787e14e1fe9ba124d5062a1cab96b6aade22cd01bcfef908e6874ea892d"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal20SevenFourCut.c.hash": {
    "bytes": 20,
    "git_blob": "c3c2caa9ad1e88997206d43c7a31f3b7d1dfc987",
    "sha256": "6d8778b8baf14fb419d2b44a60c2c7cad3c6617a84914ac43cabc1d60045ba57"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.ilean": {
    "bytes": 74288,
    "git_blob": "b36163b3d56d893cbcc05649604dacc858572f50",
    "sha256": "963744253312d169b850ba6bff1394e6ec5cab60068c961e1e57cef9f8bd3736"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.ilean.hash": {
    "bytes": 20,
    "git_blob": "35a63287d3986ce9f9a4e315ec33dd9367513253",
    "sha256": "88859cd885b9a8253919c7e0e7a61d2ed82dc605986f2d5369c3e7d932ff50b1"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.olean": {
    "bytes": 9098608,
    "git_blob": "7b6d486e9e35216893157ed79b9d37a10bac0fe3",
    "sha256": "af2e2d757ecc548e76929c32dbc5a17a64993226b3b911e90a0dbeef6d161b1c"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.olean.hash": {
    "bytes": 20,
    "git_blob": "cdbd5b83c40e8d2f8dfa3218bf57901ebe6881e1",
    "sha256": "d1098128489cc0dfec0c02d21b015f774f673caa3c6cb6c665700b01b79170ad"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal20SevenFourCut.trace": {
    "bytes": 1555,
    "git_blob": "7ca40d298e8ef04a40d115c58cdda5400d637f3e",
    "sha256": "21bfd0c2ced7f0b5ec9ec40a65bdf83c5d697395e5bdb2e83b1f2fb199a465ac"
  }
}''')


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + x for x in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
        ".lake/build/ir/" + stem + x for x in (".c", ".c.hash")}


def cost(value):
    need(type(value) in (int, float) and math.isfinite(value) and 0 <= value <= 1200,
         "Invalid same-object compile/replay cost")
    return value


def pin3(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def byte_pin(value):
    return {key: value[key] for key in ("bytes", "sha256")}


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, checked_root = gate["settings"]()
    need(root == checked_root, "Current gate root differs")
    need(gate["sha"](root / "gate/foundation191.py") == FOUNDATION_SHA256
         and gate["sha"](root / "FOUNDATION191_INPUTS.json") == FOUNDATION_INPUT_SHA256,
         "Unchanged genuine191 helper/ASCII input bytes differ")
    foundation = runpy.run_path(str(root / "gate/foundation191.py"))
    old_cfg, old_root, _, safe, temp, base, _ = foundation["runtime"]()
    need(old_cfg == cfg and old_root == root, "Foundation191 runtime configuration differs")
    relative = str(root / "gate/partial_retry.py")
    raw = safe["read_regular"](Path.cwd(), relative)
    safe["check_pin"](raw, cfg["support_files"]["gate/partial_retry.py"], relative)
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], relative),
         "Selective helper differs from the current committed source")
    validate_inputs(cfg["partial_retry"])
    return cfg, root, gate, base, safe, temp


def validate_inputs(pins):
    need(pins["schema"] == INPUT_SCHEMA and pins["ready"] is True
         and pins["original_source_commit"] == ORIGINAL
         and pins["run_id"] == RUN_ID and pins["job_id"] == JOB_ID
         and pins["counts"] == COUNTS and pins["reuse_modules"] == [MODULE]
         and pins["failed_modules"] == [FAILED]
         and pins["retention_root"] == RETENTION_ROOT
         and re.fullmatch(r"[0-9a-f]{40}", pins["retention_commit"]) is not None,
         "Actual one-object custody/configuration is pending or differs")
    p = pins["retention_manifest"]
    need(set(p) == {"path", "bytes", "sha256", "git_blob"} and p["path"] == "RETENTION.json"
         and type(p["bytes"]) is int and 0 < p["bytes"] <= 2 * 1024 * 1024
         and re.fullmatch(r"[0-9a-f]{64}", p["sha256"]) is not None
         and re.fullmatch(r"[0-9a-f]{40}", p["git_blob"]) is not None,
         "Exact permanent custody descriptor is absent")
    need(type(pins["retention_manifest_file_count"]) is int
         and pins["retention_manifest_file_count"] == 488,
         "Original488-file permanent custody map differs")
    expected = {"raw/" + n: "raw/partial/evidence/" + n + ".bin" for n in RAW_NAMES}
    expected.update({"records/" + n: n for n in RECORD_NAMES})
    expected.update({"outputs/lean/" + n: "selected-output-bytes/" + n + ".bin"
                     for n in outputs(MODULE)})
    expected["ledger/actual-ledger.json"] = "actual-ledger.json"
    need(set(pins["files"]) == set(expected) and len(expected) == 21,
         "Only five raw records, eight metadata records, seven outputs and one ledger are permitted")
    for name, relative in expected.items():
        row = pins["files"][name]
        need(set(row) == {"path", "bytes", "sha256", "git_blob"}
             and row["path"] == relative and pin3(row) == IMMUTABLE[name],
             "Immutable retained-file binding differs: " + name)
    need(pins["output_files"] == IMMUTABLE["output_files"]
         and set(pins["output_files"]) == {"lean/" + p for p in outputs(MODULE)}
         and sum(p["bytes"] for p in pins["output_files"].values()) <= 32 * 1024 * 1024,
         "Exact seven-output metadata or bounded size differs")


def repair_map(cfg, gate, safe):
    pin = cfg["repair_map"]
    need(pin["path"] == str(Path(os.environ["GATE_ROOT"]) / "REPAIR1_MAP.json"),
         "Only the active REPAIR1 map is permitted")
    raw = safe["read_regular"](Path.cwd(), pin["path"])
    safe["check_pin"](raw, pin, "single active source-repair map")
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], pin["path"]),
         "Repair map differs from committed bytes")
    value = safe["json_data"](raw)
    selected = {path[5:-5].replace("/", ".") for path in cfg["source_files"]}
    revisions = {row["module"]: row for row in value["replacements"]}
    need(value["schema"] == "p196-after34-26-one-source-repair-map-v1"
         and value["source_changes_ready"] is True and value["proof_acceptance_inferred"] is False
         and value["original_source_commit"] == ORIGINAL
         and value["original_prebuild_status"] == "DRIVER_FAILED"
         and value["original_canonical_status"] == "not-invoked"
         and value["original_ledger_entries"] == 6639 and value["counts"] == COUNTS
         and len(value["selected_modules"]) == len(selected) == 26
         and set(value["selected_modules"]) == selected
         and value["reused_unreplayed_modules"] == [MODULE]
         and len(value["prebuild_modules"]) == 25
         and set(value["prebuild_modules"]) == selected - REUSED
         and len(value["replacements"]) == len(revisions) == 1
         and set(revisions) == {FAILED}, "Exact repair/reuse source scope differs")
    row = revisions[FAILED]
    path = "lean/" + FAILED.replace(".", "/") + ".lean"
    need(row["path"] == path and row["successor"] == cfg["source_files"][path]
         and row["original"] == IMMUTABLE["failed_source"]
         and row["public_statements_imports_options_unchanged"] is True,
         "Proof-only successor or original failed-source identity differs")
    return value, revisions


def retained_plan(pins):
    validate_inputs(pins)
    return pins["files"]


def validate_retention(manifest, pins):
    need(manifest["schema"] == "p196-native26-original-partial-permanent-custody-v1"
         and manifest["status"] == "ACTUAL_SINGLE_INNER_PASS_COMPLETE_PUBLICATION_PENDING"
         and manifest["original_source_commit"] == ORIGINAL
         and manifest["original_partial"]["id"] == 17861653940
         and manifest["original_partial"]["artifact_name"] == "w20-downstream-partial-builds-" + ORIGINAL + "-51816637803-1"
         and manifest["original_partial"]["bytes"] == 88344060
         and manifest["original_partial"]["sha256"] == "a3f4c20dfc34c6df693f6ce256ed2d234b09e0c88382280af2b7ce90ec857d69"
         and manifest["retention_root"] == RETENTION_ROOT
         and manifest["original_zip_acquisitions"] == 1 and manifest["inner_passes"] == 1
         and manifest["new_object_keys_computed"] == 1 and manifest["new_output_files"] == 7
         and manifest["new_successful_modules"] == 1 and manifest["preserved_objects"] == 192
         and manifest["preserved_outputs"] == 1344 and manifest["prior_foundations"] == 191
         and manifest["ledger_entries"] == 6639 and manifest["accepted_new_modules"] == 0
         and manifest["canonical_invocations"] == 0 and manifest["old_foundation_payloads_rehashed"] == 0
         and len(manifest["files"]) == pins["retention_manifest_file_count"],
         "Original one-pass permanent custody statement differs")
    for name, row in retained_plan(pins).items():
        need(manifest["files"].get(row["path"]) == pin3(row),
             "Permanent custody does not bind requested bytes: " + name)


def materialized_marker(cfg, pins, gate, root):
    return dict(schema=MATERIALIZED_SCHEMA, source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"], helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, retention_commit=pins["retention_commit"],
        retention_manifest=pins["retention_manifest"], materialized_file_count=21,
        selected_output_count=7, original_zip_read=False, original_inner_archive_read=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False, cache_installed=False)


def materialize():
    cfg, root, gate, base, safe, temp = runtime()
    pins = cfg["partial_retry"]
    gate["fetch_commit"](pins["retention_commit"])
    directory = temp / STAGING
    need(not directory.is_symlink(), "Selective staging redirects")
    directory.mkdir(exist_ok=True)
    need(directory.resolve() == directory
         and safe["read_regular"](directory, "MATERIALIZED.json", missing=True) is None,
         "Selective staging redirects or already contains a completed materialization")
    raw = base["retained_bytes"](pins["retention_commit"], RETENTION_ROOT,
                                  pins["retention_manifest"], safe)
    validate_retention(safe["json_data"](raw), pins)
    base["store_exact"](directory, "RETENTION.json", raw, safe)
    for name, row in sorted(retained_plan(pins).items()):
        safe["checked_parts"](name)
        safe["checked_parts"](row["path"])
        raw = base["retained_bytes"](pins["retention_commit"], RETENTION_ROOT, row, safe)
        base["store_exact"](directory, name, raw, safe)
    base["store_exact"](directory, "MATERIALIZED.json",
        safe["json_bytes"](materialized_marker(cfg, pins, gate, root)), safe)
    print("One-object original metadata and seven retained Git byte copies materialized.")


def read_materialized(cfg, safe, temp):
    pins = cfg["partial_retry"]
    directory = temp / STAGING
    need(not directory.is_symlink() and directory.resolve() == directory,
         "Selective materialized directory redirects")
    marker = safe["json_data"](safe["read_regular"](directory, "MATERIALIZED.json"))
    expected = dict(schema=MATERIALIZED_SCHEMA, source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=cfg["support_files"]["gate/partial_retry.py"]["sha256"],
        original_source_commit=ORIGINAL, retention_commit=pins["retention_commit"],
        retention_manifest=pins["retention_manifest"], materialized_file_count=21,
        selected_output_count=7, original_zip_read=False, original_inner_archive_read=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False, cache_installed=False)
    need(marker == expected, "Current materialized-byte binding differs")
    manifest_raw = safe["read_regular"](directory, "RETENTION.json")
    safe["check_pin"](manifest_raw, pins["retention_manifest"], "Original permanent custody")
    manifest = safe["json_data"](manifest_raw)
    validate_retention(manifest, pins)
    files = {}
    for name, row in retained_plan(pins).items():
        data = safe["read_regular"](directory, name)
        safe["check_pin"](data, row, "Materialized retained bytes: " + name)
        files[name] = data
    return dict(files=files, manifest=manifest)


def authenticate(raw, pins, cfg, revisions, base, safe, temp):
    validate_inputs(pins)
    validate_retention(raw["manifest"], pins)
    need(set(raw["files"]) == set(retained_plan(pins)), "Materialized file scope differs")
    for name, record in retained_plan(pins).items():
        safe["check_pin"](raw["files"][name], record, "Original retained file: " + name)
    data = {name: safe["json_data"](value) for name, value in raw["files"].items()
            if name.startswith(("raw/", "records/"))}
    auth = data["records/AUTHENTICATION.json"]
    objects = data["records/NEW_OBJECTS.json"]
    resources = data["records/NEW_OBJECT_RESOURCES.json"]
    output_files = data["records/NEW_OUTPUT_FILES.json"]
    inventory = data["records/OBJECT_INVENTORY.json"]
    all_resources = data["records/OBJECT_RESOURCES.json"]
    failed = data["records/CURRENT_FAILED_SOURCE_HISTORY.json"]
    inner = data["records/INNER_PASS.json"]
    old = data["raw/INPUTS.json"]
    prebuild = data["raw/w20-prebuild-verification.json"]
    monitor = data["raw/w20-resource-monitor.json"]
    binding = data["raw/w20-downstream-cache-binding.json"]
    intake = data["raw/w20-foundation191-intake.json"]
    original_inputs_sha = IMMUTABLE["raw/INPUTS.json"]["sha256"]
    selected = {name[5:-5].replace("/", ".") for name in old["source_files"]}
    foundation = set(old["expected_existing191_sha256"])
    current_selected = {name[5:-5].replace("/", ".") for name in cfg["source_files"]}
    need(len(selected) == 26 and selected == current_selected
         and MODULE in selected and FAILED in selected and len(foundation) == 191
         and not selected & foundation
         and cfg["expected_existing191_sha256"] == old["expected_existing191_sha256"]
         and cfg["foundation191"] == old["foundation191"]
         and cfg["foundation191_inputs"] == old["foundation191_inputs"]
         and cfg["foundation157"] == old["foundation157"]
         and cfg["projects"] == old["projects"] and len(cfg["projects"]) == 26
         and sum(len(p["endpoints"]) for p in cfg["projects"].values()) == 35
         and cfg["registry_files"] == old["registry_files"]
         and cfg["topological_layers"] == old["topological_layers"]
         and cfg["operating_limits"] == old["operating_limits"],
         "Original selected26/foundation191 sources, registrations or unchanged limits differ")
    need(set(revisions) == {FAILED}, "Only the one failed source may be replaced")
    for path, original in old["source_files"].items():
        module = path[5:-5].replace("/", ".")
        if module == FAILED:
            need(original == revisions[module]["original"] == IMMUTABLE["failed_source"]
                 and cfg["source_files"][path] == revisions[module]["successor"],
                 "Exact failed-source predecessor/successor differs")
        else:
            need(cfg["source_files"][path] == original, "Unchanged selected source differs: " + module)
    old_closure = old["preservation_import_closure_sha256"]
    closure = cfg["preservation_import_closure_sha256"]
    need(len(closure) == len(old_closure) == 217
         and set(closure) == set(old_closure) == foundation | selected
         and all(closure[m] == old_closure[m] for m in closure if m != FAILED)
         and closure[FAILED] == revisions[FAILED]["successor"]["sha256"]
         and len(cfg["required_import_closure_sha256"]) == 89
         and set(cfg["required_import_closure_sha256"]) == set(old["required_import_closure_sha256"])
         and all(v == closure[m] for m, v in cfg["required_import_closure_sha256"].items()),
         "Current217/required89 source hash union differs")
    need(auth["schema"] == "p196-after34-26-partial-only-original-authentication-v1"
         and auth["status"] == "ORIGINAL_NEW_UNREPLAYED_OBJECT_AUTHENTICATED_NOT_ACCEPTANCE"
         and auth["source_commit"] == ORIGINAL and auth["original_run_id"] == RUN_ID
         and auth["original_job_id"] == JOB_ID and auth["original_run_conclusion"] == "failure"
         and auth["selected_module_count"] == 26 and auth["preserved_foundation_count"] == 191
         and auth["prior_declared_output_count"] == 1337
         and auth["authenticated_object_count_after_intake"] == 192
         and auth["unreplayed_object_count"] == 1 and auth["new_authenticated_output_count"] == 7
         and auth["new_successful_objects"] == [MODULE] and auth["timed_out_module"] == FAILED
         and set(auth["not_invoked_after_interruption"]) == selected - {MODULE, FAILED}
         and len(auth["not_invoked_after_interruption"]) == 24
         and auth["actual_hosted_fixture_count"] == 81
         and auth["actual_native_compile_count"] == 2 and auth["actual_native_replay_count"] == 0
         and auth["new_selected_ledger_keys"] == []
         and auth["all191_declared_output_hashes_match_authenticated_metadata"] is True
         and auth["all191_original_resource_histories_unchanged"] is True
         and auth["prior_resource_lineage_preserved_exactly"] is True,
         "Original single-object authentication scope differs")
    for flag in ("acceptance_inferred", "cache_installed", "canonical_started",
                 "compiler_invoked_by_retention", "kernel_replay_invoked_by_retention",
                 "ledger_modified_by_retention", "failed_source_budget_reset"):
        need(auth[flag] is False, "Original authentication flag differs: " + flag)
    need(inner == auth["inner_pass"] == dict(actual_ledger_bytes_read=True, completed=True,
         member_headers_read=1345, new_object_keys_computed=1,
         new_output_files_read=7, prior_output_files_rehashed=0, started=True),
         "The sole completed original seven-output/ledger inner pass differs")
    for field, name in (("new_objects", "NEW_OBJECTS.json"),
                        ("new_object_resources", "NEW_OBJECT_RESOURCES.json"),
                        ("new_output_files", "NEW_OUTPUT_FILES.json"),
                        ("object_inventory", "OBJECT_INVENTORY.json"),
                        ("object_resources", "OBJECT_RESOURCES.json"),
                        ("current_failed_source_history", "CURRENT_FAILED_SOURCE_HISTORY.json")):
        need(auth[field] == IMMUTABLE["records/" + name], "Original record pin differs: " + field)
    for field, name in (("raw_prebuild", "w20-prebuild-verification.json"),
                        ("raw_resource", "w20-resource-monitor.json"),
                        ("raw_cache_binding", "w20-downstream-cache-binding.json"),
                        ("raw_foundation191_intake", "w20-foundation191-intake.json")):
        need(auth[field] == IMMUTABLE["raw/" + name], "Original raw receipt pin differs: " + field)
    need(prebuild["schema"] == "p196-after34-26-prebuild-then-canonical-v1"
         and prebuild["source_commit"] == ORIGINAL and prebuild["inputs_sha256"] == original_inputs_sha
         and prebuild["status"] == "DRIVER_FAILED" and prebuild["phase"] == "failed"
         and prebuild["canonical_started"] is False and prebuild["canonical_returncode"] is None
         and prebuild["errors"] == auth["raw_prebuild_errors"]
             == [{"message": "Monitor termination signal 15", "type": "InterruptedError"}]
         and prebuild["prebuild_target_count"] == 26 and prebuild["preserved_foundation_count"] == 191
         and prebuild["preserved_unreplayed_count"] == 0
         and prebuild["preserved_unreplayed_modules"] == []
         and prebuild["prior_unreplayed_object_resources"] == {}
         and prebuild["all_selected_modules_fresh"] is True
         and prebuild["prebuild_ledger_modified"] is False
         and prebuild["replay_keys_written_by_driver"] is False
         and prebuild["mathematical_acceptance_inferred"] is False
         and prebuild["prior_failed_costs_applied_to_new_objects"] is False,
         "Original interrupted prebuild receipt differs")
    need(len(prebuild["rows"]) == 1 and prebuild["rows"] == auth["completed_driver_rows"],
         "Original successful compiler row differs")
    row = prebuild["rows"][0]
    need(row["module"] == MODULE and row["status"] == "built-unreplayed"
         and row["returncode"] == 0 and row["command"] == ["lake", "build", MODULE]
         and row["selected_dependencies"] == [] and row["layer"] == 0
         and row["capture"]["full_capture"] is True and row["capture"]["returncode"] == 0
         and row["capture"]["command"] == row["command"],
         "Only the original complete SevenFour compiler output may be reused")
    active = prebuild["active_target"]
    need(active == auth["interrupted_active_target"] and active["module"] == FAILED
         and active["status"] == "running" and active["capture"]["full_capture"] is False
         and active["capture"]["returncode"] is None,
         "The separately interrupted source state differs")
    expected_command = ["python3", "tools/verify.py", "--changed", old["comparison_base_commit"],
                        "--report-json", "/home/runner/work/_temp/w20-downstream-verification.json"]
    need(old["canonical_command"] == expected_command[:5] + ["$" + "{RUNNER_TEMP}/w20-downstream-verification.json"]
         and prebuild["canonical_command"] == expected_command
         and monitor["canonical_command"] == expected_command
         and monitor["command"] == ["python3", old["gate_root"] + "/gate/prebuild_verify.py"]
         and monitor["source_commit"] == ORIGINAL and monitor["status"] == "failed"
         and monitor["driver_status"] == "DRIVER_FAILED" and monitor["driver_returncode"] == 1
         and monitor["canonical_was_started"] is False and monitor["actual_canonical_returncode"] is None
         and monitor["monitored_command_kind"] == "prebuild26-then-unchanged-canonical"
         and monitor["module_limit_seconds"] == monitor["invocation_limit_seconds"] == 1200
         and monitor["memory_limit_bytes"] == 6442450944
         and monitor["original_monitor_file_unchanged"] is True
         and monitor["original_resource_observation_and_termination_core_unchanged"] is True
         and monitor["replay_ledger_modified_by_monitor"] is False,
         "Original command/resource limits or canonical-not-invoked state differs")
    need(monitor["driver_receipt_sha256"] == IMMUTABLE["raw/w20-prebuild-verification.json"]["sha256"]
         and monitor["foundation_intake_sha256"] == prebuild["intake_sha256"]
             == IMMUTABLE["raw/w20-foundation191-intake.json"]["sha256"]
         and monitor["scope_driver_sha256"] == prebuild["driver_sha256"]
             == old["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and monitor["scope_adapter_sha256"] == old["support_files"]["gate/prebuild_monitor.py"]["sha256"],
         "Original resource/source/receipt fingerprints differ")
    need(len(monitor["invocations"]) == 2
         and all(v["kind"] == "compile" for v in monitor["invocations"])
         and [v["module"] for v in monitor["invocations"]] == [MODULE, FAILED],
         "Original native invocation history differs")
    need(set(objects) == set(resources) == REUSED and set(failed) == {FAILED}
         and inventory == {**intake["objects"], **objects}
         and all_resources == {**intake["prior_object_resources"], **resources},
         "Original192 object/resource metadata does not preserve exact191 histories")
    obj, resource, interrupted = objects[MODULE], resources[MODULE], failed[FAILED]
    source_path = "lean/" + MODULE.replace(".", "/") + ".lean"
    need(obj["status"] == "BUILT_UNREPLAYED_ACTUAL_OBJECT"
         and obj["actual_object_key"] == OBJECT_KEY
         and obj["source_sha256"] == old["source_files"][source_path]["sha256"]
             == cfg["source_files"][source_path]["sha256"]
         and obj["source_git_blob"] == old["source_files"][source_path]["git_blob"],
         "Authenticated unreplayed object is not bound to the unchanged source")
    need(resource["actual_object_key"] == OBJECT_KEY
         and resource["source_sha256"] == obj["source_sha256"]
         and resource["olean_sha256"] == obj["olean_sha256"]
         and resource["trace_sha256"] == obj["trace_sha256"]
         and cost(resource["compile_replay_seconds"])
             == cost(resource["known_same_object_compile_replay_seconds"]) == COMPILE_SECONDS
         and resource["cost_kind"] == "observed_compile_only_in_original_failed_run"
         and resource["original_source_commit"] == ORIGINAL
         and resource["original_run_id"] == RUN_ID and resource["original_job_id"] == JOB_ID
         and resource["original_invocation"] == monitor["invocations"][0]
         and resource["raw_resource"] == IMMUTABLE["raw/w20-resource-monitor.json"]
         and monitor["invocations"][0]["elapsed_seconds"] == COMPILE_SECONDS
         and monitor["module_totals_seconds"][MODULE] == COMPILE_SECONDS,
         "Original same-object compile cost was replaced, reset or detached")
    for flag in ("accepted", "official_replay_performed", "failed_source_costs_applied", "prior_costs_replaced"):
        need(resource[flag] is False, "Same-object resource flag differs: " + flag)
    need(interrupted["status"] == "INTERRUPTED_COMPILER_NOT_ACCEPTED"
         and interrupted["schema"] == "p196-original-interrupted-compiler-history-v1"
         and interrupted["module"] == FAILED and interrupted["source_commit"] == ORIGINAL
         and interrupted["run_id"] == RUN_ID and interrupted["job_id"] == JOB_ID
         and interrupted["source"] == revisions[FAILED]["original"] == IMMUTABLE["failed_source"]
         and interrupted["observed_compile_seconds"] == FAILED_SECONDS
             == monitor["module_totals_seconds"][FAILED] == monitor["invocations"][1]["elapsed_seconds"]
         and interrupted["original_invocation"] == monitor["invocations"][1]
         and interrupted["raw_active_target"] == active
         and interrupted["raw_prebuild_status"] == "DRIVER_FAILED"
         and interrupted["raw_prebuild_errors"] == prebuild["errors"]
         and interrupted["resource_violations"] == monitor["violations"] == auth["resource_violations"]
         and interrupted["interrupted_module_declared_output_files"] == {},
         "Distinct original timeout history or actual failed-source cost differs")
    for flag in ("acceptance_inferred", "budget_reset", "canonical_started", "ledger_modified",
                 "interrupted_module_object_adopted", "interrupted_payload_bytes_read", "stream_completeness_claimed"):
        need(interrupted[flag] is False, "Original interrupted-source flag differs: " + flag)
    need(output_files == pins["output_files"] == IMMUTABLE["output_files"]
         and row["output_files"] == {name: byte_pin(p) for name, p in output_files.items()},
         "Original successful row does not bind all seven retained output identities")
    payload = {name: raw["files"]["outputs/" + name] for name in output_files}
    for name, p in output_files.items():
        need(name.startswith("lean/.lake/") and ".." not in Path(name).parts,
             "Unsafe selected output path")
        safe["checked_parts"](name)
        safe["check_pin"](payload[name], p, "Retained selected output: " + name)
    for suffix in (".olean", ".ilean", ".trace"):
        name = "lean/.lake/build/lib/lean/" + MODULE.replace(".", "/") + suffix
        need(obj[suffix] == output_files[name], "Original selected object file identity differs")
    need(obj["olean_sha256"] == obj[".olean"]["sha256"]
         and obj["trace_sha256"] == obj[".trace"]["sha256"],
         "Original selected object header hashes differ")
    ledger_raw = raw["files"]["ledger/actual-ledger.json"]
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6639 and not selected & set(ledger)
         and auth["ledger_evidence"]["pin"] == IMMUTABLE["ledger/actual-ledger.json"]
         and auth["ledger_evidence"]["entries"] == 6639
         and auth["ledger_evidence"]["current_inner_ledger_bytes_read"] is True
         and prebuild["ledger_before_sha256"] == safe["digest"](ledger_raw),
         "Original6639 ledger bytes contain new keys or differ")
    need(intake["schema"] == 1
         and intake["status"] == "accepted34-and-authenticated-foundation191-restored"
         and intake["source_commit"] == binding["source_commit"] == ORIGINAL
         and intake["inputs_sha256"] == binding["inputs_sha256"] == original_inputs_sha
         and intake["helper_sha256"] == FOUNDATION_SHA256
         and intake["foundation_input_sha256"] == FOUNDATION_INPUT_SHA256
         and intake["full_closure_source_count"] == len(intake["objects"]) == len(intake["prior_object_resources"]) == 191
         and set(intake["objects"]) == set(intake["prior_object_resources"]) == foundation
         and intake["full_closure_file_count"] == 1338 and intake["installed_output_count"] == 1337
         and len(intake["foundation_output_files"]) == 1337
         and intake["actual_ledger_entries"] == 6639
         and intake["actual_ledger_sha256"] == intake["ledger_after_closure_sha256"] == safe["digest"](ledger_raw)
         and intake["ledger_entries_for_closure"] == {m: ledger.get(m) for m in foundation}
         and intake["original157_outputs_unchanged"] is True
         and intake["original157_resources_unchanged"] is True
         and intake["original_retained_bytes_authenticated"] is True
         and intake["object_keys_recomputed"] is False
         and intake["compiler_or_checker_executed"] is False
         and intake["ledger_entries_synthesized"] is False
         and intake["no_ledger_keys_synthesized"] is True,
         "Original authenticated191 foundation/6639 ledger metadata differs")
    expected_foundation_outputs = {path for m in foundation for path in outputs(m)}
    need(set(intake["foundation_output_files"]) == expected_foundation_outputs
         and not expected_foundation_outputs & outputs(MODULE)
         and all(intake["objects"][m]["source_sha256"] == old["expected_existing191_sha256"][m]
                 for m in foundation), "Foundation source/output identity scope differs")
    previous_keys, added_keys = intake["accepted_prior_module_keys"], intake["accepted_module_keys"]
    absent = intake["receipt_authenticated_unselected_keys"]
    need(len(previous_keys) == 120 and len(added_keys) == 34
         and not set(previous_keys) & set(added_keys) and len(absent) == 7
         and set(absent) <= foundation and not set(absent) & set(ledger)
         and all(ledger.get(m) == key for m, key in {**previous_keys, **added_keys}.items())
         and all(v["archived_ledger_entry_available"] is False and v["ledger_entry_inserted"] is False
                 and v["accepted_key"] == intake["objects"][m]["actual_object_key"] for m, v in absent.items()),
         "Original154 explicit keys or seven documented absences differ")
    need(binding["status"] == "actual191-foundation-bound-before-fresh26"
         and binding["authenticated_foundation_objects"] == intake["objects"]
         and binding["prior_object_resources"] == intake["prior_object_resources"]
             == prebuild["prior_foundation_object_resources"] == monitor["prior_foundation_object_resources"]
         and binding["foundation_output_files"] == intake["foundation_output_files"]
         and binding["foundation_ledger_entries"] == intake["ledger_entries_for_closure"]
         and binding["accepted_prior_module_keys"] == {**previous_keys, **added_keys}
         and binding["receipt_authenticated_unselected_keys"] == absent
         and binding["current_import_closure_sha256"] == old_closure
         and binding["prebuild_ledger_entries"] == 6639
         and binding["prebuild_ledger_sha256"] == safe["digest"](ledger_raw)
         and binding["inherited191_graph_reused_without_source_reparse"] is True,
         "Original prebuild/cache/foundation resource lineage differs")
    return dict(objects=objects, costs=resources, output_files=output_files, payload=payload,
        selected=selected, foundation=foundation, failed_source_history=failed,
        foundation_objects=intake["objects"], foundation_resources=intake["prior_object_resources"],
        foundation_outputs=intake["foundation_output_files"], original_intake=intake,
        original_inputs=old, original_binding=binding, original_authentication=auth,
        original_files=raw["files"], ledger_raw=ledger_raw, ledger=ledger,
        original_retained_bytes_authenticated=True)


def bind_current(cfg, root, gate, safe, temp, bundle, revisions):
    repo = Path.cwd()
    for path, record in cfg["source_files"].items():
        current = safe["read_regular"](repo, path)
        safe["check_pin"](current, record, "Current selected source")
        need(current == gate["git_file"](os.environ["GITHUB_SHA"], path), "Uncommitted selected source")
    old = bundle["original_inputs"]
    protected = bundle["original_binding"]["preserved_files_sha256"]
    for path in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain"):
        need(gate["sha"](path) == protected[path], "Protected verification/toolchain bytes differ")
    need(cfg["operating_limits"] == old["operating_limits"], "Normal resource limits changed")
    intake_raw = safe["read_regular"](temp, "w20-foundation191-intake.json")
    current = safe["json_data"](intake_raw)
    original = bundle["original_intake"]
    need(current["schema"] == 1 and current["status"] == "accepted34-and-authenticated-foundation191-restored"
         and current["source_commit"] == os.environ["GITHUB_SHA"]
         and current["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and current["helper_sha256"] == FOUNDATION_SHA256
         and current["foundation_input_sha256"] == FOUNDATION_INPUT_SHA256
         and current["objects"] == bundle["foundation_objects"]
         and current["prior_object_resources"] == bundle["foundation_resources"]
         and current["foundation_output_files"] == bundle["foundation_outputs"]
         and current["accepted_prior_module_keys"] == original["accepted_prior_module_keys"]
         and current["accepted_module_keys"] == original["accepted_module_keys"]
         and current["receipt_authenticated_unselected_keys"] == original["receipt_authenticated_unselected_keys"]
         and current["ledger_entries_for_closure"] == original["ledger_entries_for_closure"]
         and current["actual_ledger_entries"] == 6639
         and current["actual_ledger_sha256"] == current["ledger_after_closure_sha256"]
             == safe["digest"](bundle["ledger_raw"])
         and current["full_closure_source_count"] == 191 and current["installed_output_count"] == 1337
         and current["original157_outputs_unchanged"] is True and current["original157_resources_unchanged"] is True
         and current["original_retained_bytes_authenticated"] is True
         and current["object_keys_recomputed"] is False
         and current["compiler_or_checker_executed"] is False
         and current["ledger_entries_synthesized"] is False,
         "Selective install must follow the unchanged current authenticated191 intake")
    need(safe["read_regular"](repo / "lean", LEDGER) == bundle["ledger_raw"],
         "The installed actual6639 ledger bytes differ")
    for module in bundle["selected"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unbound selected output already exists: " + name)
    return dict(ledger_raw=bundle["ledger_raw"], foundation_intake_raw=intake_raw,
                foundation_intake_sha256=safe["digest"](intake_raw))


def installed_objects(repo, bundle, safe):
    for path, record in bundle["output_files"].items():
        safe["check_pin"](safe["read_regular"](repo, path), record, "Installed selected output")
    # The authenticated original key is compared, never recalculated from old or new payloads.
    need(bundle["objects"][MODULE]["actual_object_key"] == OBJECT_KEY,
         "Authenticated original selected key differs")
    return bundle["objects"]


def install_outputs(repo, bundle, plan, safe):
    need(set(bundle["output_files"]) == {"lean/" + p for p in outputs(MODULE)},
         "Only the exact seven selected targets may be written")
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Actual ledger changed before selective installation")
    for path in bundle["output_files"]:
        need(safe["read_regular"](repo, path, missing=True) is None,
             "A selected output appeared before installation")
        safe["check_pin"](bundle["payload"][path], bundle["output_files"][path], "Selected install payload")
    actions = {}
    for path in sorted(bundle["output_files"]):
        actions[path] = safe["atomic_write"](repo, path, bundle["payload"][path], None)
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Selective output installation changed actual ledger bytes")
    installed_objects(repo, bundle, safe)
    return actions


def main():
    need(sys.argv[1:] in (["materialize"], ["install"]), "Use materialize or install")
    if sys.argv[1] == "materialize":
        materialize()
        return
    cfg, root, gate, base, safe, temp = runtime()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Selective intake receipt already exists")
    _, revisions = repair_map(cfg, gate, safe)
    raw = read_materialized(cfg, safe, temp)
    bundle = authenticate(raw, cfg["partial_retry"], cfg, revisions, base, safe, temp)
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for destination, original in (
        ("w20-partial-retry-prior-resource.json", "raw/w20-resource-monitor.json"),
        ("w20-partial-retry-prior-prebuild.json", "raw/w20-prebuild-verification.json"),
        ("w20-partial-retry-failed-source-history.json", "records/CURRENT_FAILED_SOURCE_HISTORY.json")):
        base["store_exact"](temp, destination, raw["files"][original], safe)
    actions = install_outputs(Path.cwd(), bundle, plan, safe)
    need(safe["read_regular"](temp, "w20-foundation191-intake.json") == plan["foundation_intake_raw"],
         "Current foundation191 receipt changed during selective installation")
    ledger_after = safe["read_regular"](Path.cwd() / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Actual6639 ledger changed after installation")
    pins = cfg["partial_retry"]
    receipt = dict(schema="p196-after34-26-one-unreplayed-intake-v1",
        status="UNACCEPTED_ONE_OBJECT_RESTORED", source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"], helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, original_run_id=RUN_ID, original_job_id=JOB_ID,
        original_canonical_status="not-invoked", original_prebuild_status="DRIVER_FAILED",
        retention_commit=pins["retention_commit"], retention_manifest=pins["retention_manifest"],
        original_authentication=IMMUTABLE["records/AUTHENTICATION.json"], repair_map=cfg["repair_map"],
        objects=installed_objects(Path.cwd(), bundle, safe), output_files=bundle["output_files"],
        outputs=actions, restored_module_count=1, installed_output_count=7, restored_output_count=7,
        prior_object_resources=bundle["costs"], failed_source_cost_history=bundle["failed_source_history"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6639,
        foundation_intake_sha256=plan["foundation_intake_sha256"], preserved_foundation_count=191,
        preserved_output_count=1337, original_retained_bytes_authenticated=True,
        current_successful_object_count=1, current_failed_source_count=1,
        original_interrupted_receipt_preserved=True, failed_source_costs_applied_to_other_objects=False,
        object_keys_recomputed=False, original_zip_read=False, original_inner_archive_read=False,
        prior_foundation_payloads_read=False, existing_original_import_graph_reused=True,
        new_parser_execution=False, all_foundation_outputs_unchanged=True,
        foundation_preservation_basis="Exact source-bound191 intake metadata and seven disjoint absent-target writes; no foundation payload reread by this helper.",
        archived_ledger_installed=False, ledger_modified=False, new_replay_entries=0,
        acceptance_inferred=False, compiler_or_checker_executed=False,
        cost_policy="Carry exactly83.450907981 original seconds on the authenticated same object. Preserve the separate original1200.2322596860001 timeout; the reviewed changed source uses the unchanged normal limits.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("One genuine unreplayed object restored from seven retained copies; original191 metadata and6639 ledger unchanged.")


if __name__ == "__main__":
    main()
