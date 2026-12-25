#!/usr/bin/env python3
"""Disabled retained-finite-object admission followed by one actual196 bridge.
Exactly 51 accepted inputs are restored without compilation or replay.
"""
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
SCHEMA = "p196-r64-third-growth-zero-actual-native-v1"
FINITE = "ThirdGrowthZeroSupport"
BRIDGE = "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth"
TASK = "p196-r64-third-growth-zero-actual-native-51-2-3"
BRANCH = "research/f86-third-growth-zero-actual-native-20261225"
SCOPE = {
  "accepted_inputs": 51,
  "new_modules": 2,
  "new_endpoints": 3,
  "native_stages": 5
}
LIMITS = {
  "memory_bytes": 8589934592,
  "cpu_seconds": 1200,
  "wall_seconds": 1200,
  "cpus": 1,
  "stack_bytes": 67108864
}
EXACT_TARGETS = [
  {
    "module": "ThirdGrowthZeroSupport",
    "source_file": "sources/ThirdGrowthZeroSupport.lean.txt",
    "source_sha256": "18523e78391614c14f894c30d460f19f8d9c0c093ee58de399e3f9180e811eb0",
    "source_bytes": 4944,
    "source_imports": [
      "Std"
    ],
    "audit_file": "audits/ThirdGrowthZeroSupport.lean.txt",
    "audit_sha256": "41d82af8bf26b0ada0e0ceebe20fcee057dc9070b64cdfbb64092dc2801229f4",
    "audit_bytes": 1165,
    "audit_imports": [
      "ThirdGrowthZeroSupport"
    ],
    "endpoints": [
      "ThirdGrowthZeroSupport.finite_certificate",
      "ThirdGrowthZeroSupport.third_growth_zero_seventh"
    ],
    "compile": False,
    "retained_object": {
      "file": "intake/original/finite/ThirdGrowthZeroSupport.olean",
      "bytes": 230248,
      "sha256": "fe473d51b08633e10b20a03384be6219179e3fc11be0d29cca6ca890e76e0c4a",
      "git_blob": "844ff723f225c73ed61cb00841713a8467f2aeab",
      "original_mode": 420,
      "installed_mode": 292
    },
    "audit_print_names": {
      "ThirdGrowthZeroSupport.finite_certificate": "ThirdGrowthZeroSupport.finite_certificate",
      "ThirdGrowthZeroSupport.third_growth_zero_seventh": "ThirdGrowthZeroSupport.third_growth_zero_seventh"
    }
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth",
    "source_file": "sources/OuterElevenTenNinthZeroThirdGrowth.lean.txt",
    "source_sha256": "b13fa22a255ec189087b6a44c9871d9f97259e77c4f5ecb263a410a2e22bd740",
    "source_bytes": 18457,
    "source_imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual",
      "P196.Direct196Nongrowth.FocusedTenIncomingDeepCases",
      "ThirdGrowthZeroSupport"
    ],
    "audit_file": "audits/OuterElevenTenNinthZeroThirdGrowth.lean.txt",
    "audit_sha256": "ede3c64bb88d4d180125509a83ecb8393f568a890bbd950b50b982301c93d486",
    "audit_bytes": 1448,
    "audit_imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth.actual196_0001000_ten_ninth_zero_third_growth"
    ],
    "compile": True,
    "retained_object": None,
    "audit_print_names": {
      "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth.actual196_0001000_ten_ninth_zero_third_growth": "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth.actual196_0001000_ten_ninth_zero_third_growth"
    }
  }
]
STAGE_ORDER = [
  [
    "ThirdGrowthZeroSupport",
    "official_replay"
  ],
  [
    "ThirdGrowthZeroSupport",
    "imported_audit"
  ],
  [
    "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth",
    "compile"
  ],
  [
    "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth",
    "official_replay"
  ],
  [
    "P196.Actual196NongrowthAdjacency.OuterElevenTenNinthZeroThirdGrowth",
    "imported_audit"
  ]
]
CODE = ("run_gate.py", "legacy_intake.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py")
EXACT_HELPERS = {
    "runtime_helpers.py": "9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429",
    "restore_imports.py": "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802",
    "consumer_runtime_hydrate.py": "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",
}
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
SOURCE_REVIEW_SHA = "9ed7f85f75a20f27f01c4958a64b5c172a718b484a94483ecb5a1a6b971853ee"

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
    spec = importlib.util.spec_from_file_location("r64_ten_ninth_upper_repair_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def module_path(name, suffix):
    if name == FINITE:
        return relative(FINITE + suffix)
    need(name.startswith("P196.") and re.fullmatch(
         r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", name),
         "Unbound selected module name")
    return relative(name.replace(".", "/") + suffix)

def reported_state(state):
    state = dict(state)
    products = dict(state["new_object_hashes"])
    retained = products.pop(FINITE + ".olean", None)
    state["new_object_hashes"] = products
    state["newly_compiled_object_hashes"] = products.copy()
    state["retained_original_object_hashes"] = (
        {FINITE + ".olean": retained} if retained is not None else {})
    return state

def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [], "Disabled or changed exact admission scope")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
         "Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "SOURCE_AUTHORITIES.json", "ENDPOINTS.json", "ACCEPTED51_HANDOFF.json",
        "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "source_reviews/INDEPENDENT_SOURCE_REVIEW.json", "intake/SOURCE_MANIFEST.json",
        "intake/accepted_inputs51.json", "authority/current41/gate_pins.json",
        "authority/current41/run_gate.py",
        "authority/current41_control_review/INDEPENDENT_CONTROL_REVIEW.json"}
    required.update(t[k] for t in EXACT_TARGETS for k in ("source_file", "audit_file"))
    need(required.issubset(files), "Required immutable admission authority absent")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(re.fullmatch("[0-9a-f]{64}", expected) is not None
             and regular(path) and digest(path) == expected,
             "Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name, value in EXACT_HELPERS.items()),
         "Reviewed reusable helper changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_THIRD_GROWTH51_RETAINED_OBJECT_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED51_HANDOFF.json"]
         and review.get("approved_stage_order") == STAGE_ORDER
         and review.get("finite_recompilation") is False
         and review.get("original_finite_object_sha256") == EXACT_TARGETS[0]["retained_object"]["sha256"],
         "Complete independent controls or retained-object approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 51},
         "Operative two-field review or exact closure descriptor differs")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen" and claim.get("status") == "active"
         and claim.get("resultEventId") is None
         and type(claim.get("fence")) is int and claim["fence"] > 0
         and claim["fence"] == pins.get("native_task_fence")
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000,
         "Genuine owned task snapshot differs")
    helper = load_helper(packet, "runtime_helpers")
    restore = load_helper(packet, "restore_imports")
    legacy = load_helper(packet, "legacy_intake")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]),
         "Resource helper differs")
    need(pins["targets"] == EXACT_TARGETS, "Exact original finite/bridge targets differ")
    targets = pins["targets"]
    review_path = packet / "source_reviews/INDEPENDENT_SOURCE_REVIEW.json"
    source_review = read_json(review_path)
    need(digest(review_path) == SOURCE_REVIEW_SHA and review_path.stat().st_size == 30153
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == "93b8afbf42bde90ff2e478afdb94ec36023c675f"
         and source_review["source"]["sha256"] == targets[1]["source_sha256"]
         and source_review["audit"]["sha256"] == targets[1]["audit_sha256"]
         and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and source_review["endpoint"] == targets[1]["endpoints"][0],
         "Genuine bridge source review differs")
    finite_review = source_review["additional_finite_audit"]
    need(finite_review["status"] == "PASS_UNCOMPILED_LITERAL_FINITE_IMPORT_AUDIT"
         and finite_review["candidate"]["commit"] == "3c0f62797c65875167feb9481ffd03e12735fbdd"
         and finite_review["source"]["sha256"] == targets[0]["source_sha256"]
         and finite_review["audit"]["sha256"] == targets[0]["audit_sha256"]
         and [r["endpoint"] for r in finite_review["full_literal_endpoints"]] == targets[0]["endpoints"],
         "Genuine complete finite audit review differs")
    authority = read_json(packet / "SOURCE_AUTHORITIES.json")
    need(pins["source_authorities"] == authority
         and authority["combined_review"] ==
             {"commit": "aad924fd78e28dc2a30d74275f4cf073bc8ceccf",
              "file": "source_reviews/INDEPENDENT_SOURCE_REVIEW.json",
              "sha256": SOURCE_REVIEW_SHA, "bytes": 30153}
         and authority["finite_original_evidence_commit"] == "147fbf7748c4ee3b286e33ffe3bd7139fed25088"
         and authority["intake_commit"] == "22015a57341c7f7a76f16af25ff3ceeef4f27a39",
         "Operative source/intake authority differs")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 3 and [e["endpoint"] for e in endpoints] ==
         [name for t in targets for name in t["endpoints"]],
         "All three full audited types are required")
    offset = 0
    for target in targets:
        source = packet / relative(target["source_file"])
        audit = packet / relative(target["audit_file"])
        for role, path in (("source", source), ("audit", audit)):
            need(files[target[role + "_file"]] == target[role + "_sha256"]
                 and path.stat().st_size == target[role + "_bytes"]
                 and restore.lean_imports(path.read_bytes()) == target[role + "_imports"],
                 "Exact target bytes or literal imports differ")
        need(target["audit_imports"] == [target["module"]]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit.read_text()) == target["endpoints"],
             "Exact imported audit target list differs")
        examples = re.split(r"(?m)^example\b", audit.read_text())[1:]
        need(len(examples) == len(target["endpoints"]), "Incomplete literal example count")
        for name, example in zip(target["endpoints"], examples):
            marker = "theorem " + name.rsplit(".", 1)[1]
            source_text = source.read_text()
            need(source_text.count(marker) == 1, "Ambiguous source endpoint")
            literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
            audit_literal = example.split(" :=", 1)[0]
            row = endpoints[offset]
            need(row["module"] == target["module"] and row["endpoint"] == name
                 and row["literal_type"] == literal and row["audit_literal_type"] == audit_literal
                 and row["literal_type_sha256"] == hashlib.sha256(literal.encode()).hexdigest()
                 and re.sub(r"\s", "", literal) == re.sub(r"\s", "", audit_literal),
                 "Complete literal source/audit type differs")
            offset += 1
    handoff, manifest, modules, graph = legacy.validate(packet, pins, helper, restore)
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and read_json(packet / "ACCEPTED51_HANDOFF.json")["accepted_inputs"] == 51,
         "Exact full runtime/51-input handoff differs")
    return helper, restore, legacy, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 51, "Fifty-one original inputs were not restored")
    by_name = {row["module"]: row for row in intake["modules"]}
    plan = {}
    for name, row in modules.items():
        actual = by_name[name]
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        need(regular(source) and regular(obj)
             and digest(source) == row["source"]["sha256"]
             and digest(obj) == row["object"]["sha256"]
             and source.stat().st_size == row["source"]["bytes"]
             and obj.stat().st_size == row["object"]["bytes"]
             and helper.imports(source.read_text()) == row["imports"]
             and actual["original_acceptance"] == row["original_acceptance"]
             and stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444,
             "Restored source/object/import/provenance/mode differs: " + name)
        relative_object = helper.module_path(name, ".olean").as_posix()
        need(snapshot[relative_object] == row["object"]["sha256"], "Restored snapshot differs")
        plan[relative_object] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
        frozen[str(source)] = row["source"]["sha256"]
    need(set(snapshot) == set(plan), "Extra or missing original object")
    archive_sha = handoff["original35"]["archive"]["sha256"]
    archive = cache_root / "payloads" / archive_sha
    need(regular(archive) and digest(archive) == archive_sha
         and archive.stat().st_size == handoff["original35"]["archive"]["bytes"],
         "Original R92 archive custody differs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == 695 and len(set(names)) == 695, "Original R92 member inventory differs")
        for name in names:
            relative(name.rstrip("/"))
        for old in handoff["original35"]["records"]:
            selected = old["source_records"] + [old["object"]]
            if old["trace"] is not None:
                selected.append(old["trace"])
            for spec in selected:
                zi = z.getinfo(spec["path"])
                need(not zi.is_dir() and zi.file_size == spec["bytes"]
                     and stat.S_IFMT(zi.external_attr >> 16) in (0, stat.S_IFREG)
                     and stat.S_IMODE(zi.external_attr >> 16) == spec["mode"],
                     "Original selected R92 member mode/size/type differs")
            if old["trace"] is not None:
                trace = evidence_root / "original-receipts" / (old["trace"]["sha256"] + ".bin")
                need(regular(trace) and digest(trace) == old["trace"]["sha256"], "Original trace differs")
                key = hashlib.sha256(b"leanprover/lean4:v4.19.0")
                for path in (import_root / helper.module_path(old["module"], ".olean"), trace):
                    with path.open("rb") as stream:
                        for block in iter(lambda: stream.read(1048576), b""):
                            key.update(block)
                need(key.hexdigest() == old["original_provider_replay_key"],
                     "Existing original trace/object key identity differs")
            else:
                need(old["original_provider_replay_key"] is None, "Absent original key was fabricated")
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return plan, intake


def main():
    need(len(sys.argv) in (3, 4), "Usage: run_gate.py PACKET NEW_WORK_DIRECTORY [--check]")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = read_json(packet / "gate_pins.json")
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restore, legacy, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)
    if len(sys.argv) == 4:
        need(sys.argv[3] == "--check", "Unknown preflight-only argument")
        print(json.dumps({"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0}), flush=True)
        return 0
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
    roots = (work, import_root, cache_root, packet, runtime_root)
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

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = reported_state(helper.check_state(object_root, plan, objects, frozen, partial))
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        if result["restored_objects"]["status"] != "passed":
            result["status"] = "failed"
        finite_boundary = object_root / module_path(FINITE, ".olean")
        finite_ok = (regular(finite_boundary)
                     and finite_boundary.stat().st_size == EXACT_TARGETS[0]["retained_object"]["bytes"]
                     and digest(finite_boundary) == EXACT_TARGETS[0]["retained_object"]["sha256"]
                     and stat.S_IMODE(finite_boundary.stat().st_mode) == 0o444)
        result["retained_original_object_boundary"] = {
            "status": "passed" if finite_ok else "failed",
            "original_sha256": EXACT_TARGETS[0]["retained_object"]["sha256"],
            "recompiled": False}
        if result["retained_original_object_boundary"]["status"] != "passed":
            result["status"] = "failed"
        result["mode_failures"] = [name for name, mode in frozen_modes.items()
                                  if not Path(name).is_file() or stat.S_IMODE(Path(name).stat().st_mode) != mode]
        if result["mode_failures"]:
            result["status"] = "failed"
        if runtime_context is not None:
            result["runtime"] = helper.verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
            observed = legacy.observe_runtime_symlinks(
                runtime_root, handoff["finite_runtime"]["unknown_historical_symlink_modes"])
            same_modes = observed == record["current_runtime_symlink_observations"]
            result["current_runtime_symlink_observations"] = {
                "status": "passed" if same_modes else "failed", "count": 12,
                "historical_mode_claim": False}
            if not same_modes:
                result["status"] = "failed"
        record["latest_postcheck"] = result
        save()
        need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")
        return result

    save()
    try:
        evidence_root = output / "imports"
        preseed = legacy.preseed_legacy(packet, cache_root, modules, restore)
        record["legacy_cache_preseed"] = preseed
        save()
        snapshot = restore.restore_accepted_imports(packet, cache_root, import_root, evidence_root)
        plan, intake = bind_restored(packet, cache_root, import_root, evidence_root,
                                   snapshot, handoff, manifest, modules, helper, frozen)
        record["legacy_trace_key_checks"] = legacy.bind_legacy_traces(
            packet, evidence_root, import_root, modules, helper, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), original35_count=35, accepted_current91_count=2,
                      accepted_legacy_additions=14, finite_original_compile_repeated=False,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(evidence_root / "intake.json"),
                      original_acceptance_authority=manifest["authority"],
                      original_compiler_binary_sha256=None, original_full_std_inventory=None,
                      original_unknown_runtime_fields_preserved=True)
        helper.install_links(object_root, plan)
        for target in targets:
            source = source_root / module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / target["source_file"], source)
            shutil.copyfile(packet / target["audit_file"], audit)
            frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]
        finite_spec = targets[0]["retained_object"]
        finite_object = object_root / module_path(FINITE, ".olean")
        need(not finite_object.exists() and not finite_object.is_symlink(),
             "Retained finite object destination must be fresh")
        restore.copy_exact(packet / finite_spec["file"], finite_object,
                           finite_spec["sha256"], finite_spec["bytes"])
        need(legacy.git_blob(finite_object) == finite_spec["git_blob"]
             and stat.S_IMODE(finite_object.stat().st_mode) == 0o444,
             "Original root-relative finite object copy differs")
        objects[FINITE + ".olean"] = finite_spec["sha256"]
        frozen[str(finite_object)] = finite_spec["sha256"]
        for old_name, name in (
            ("LOCAL_DIAGNOSTIC_RECEIPT.json", "finite_original_compile_receipt.json"),
            ("ThirdGrowthZeroSupport.compile.log", "finite_original_compile.log")):
            old = packet / "intake/original/finite" / old_name
            destination = output / name
            restore.copy_exact(old, destination, digest(old), old.stat().st_size)
            frozen[str(destination)] = digest(old)
        retained = {"schema": 1, "status": "RESTORED_ORIGINAL_OBJECT_PENDING_FIRST_OFFICIAL_REPLAY",
                    "module": FINITE, "source_commit": "65a115ad2c98bd6daa4977e443af59da71b8582b",
                    "original_evidence_commit": "147fbf7748c4ee3b286e33ffe3bd7139fed25088",
                    "original_compile": read_json(output / "finite_original_compile_receipt.json"),
                    "original_runtime_subset": handoff["finite_runtime"],
                    "object": finite_spec, "actual_path": str(finite_object),
                    "actual_mode": 0o444, "recompiled": False, "trace": None, "new_key": None}
        retained_path = output / "retained_object_restoration.json"
        retained_path.write_text(json.dumps(retained, indent=2) + "\n")
        frozen[str(retained_path)] = digest(retained_path)
        record["retained_original_object"] = retained
        record["new_object_compilations"] = 0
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
        record["current_runtime_symlink_observations"] = legacy.observe_runtime_symlinks(
            runtime_root, handoff["finite_runtime"]["unknown_historical_symlink_modes"])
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
            relative_object = module_path(name, ".olean").as_posix()
            obj = object_root / relative(relative_object)
            obj.parent.mkdir(parents=True, exist_ok=True)
            if target["compile"]:
                need(name == BRIDGE and not obj.exists() and not obj.is_symlink(),
                     "Refusing an existing new bridge object")
                stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                         module_path(name, ".lean").as_posix()], relative_object)
                record["new_object_compilations"] += 1
            else:
                need(name == FINITE and regular(obj)
                     and digest(obj) == finite_spec["sha256"]
                     and objects[relative_object] == finite_spec["sha256"],
                     "Retained finite object was replaced before its first replay")
            same_hash = objects[relative_object]
            stage(target, "official_replay", [str(checker), name])
            need(digest(obj) == same_hash, "Same-object replay identity changed")
            log = stage(target, "imported_audit", [str(compiler), *flags, "Audits/" + name.split(".")[-1] + ".lean"])
            axioms = helper.parse_axioms(log.read_text(), target)
            need(len(axioms) == len(target["endpoints"]), "Exact full endpoint audit count differs")
            need(digest(obj) == same_hash, "Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed", "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"], "object_sha256": same_hash,
                                      "trace_sha256": None, "canonical_replay_key": None,
                                      "endpoint_axioms": axioms, "compiled_this_run": target["compile"],
                                      "original_compile_receipt": "finite_original_compile_receipt.json" if name == FINITE else None})
            postcheck()
        need(len(record["targets"]) == 2 and len(record["stages"]) == 5
             and record["native_processes_started"] == record["native_launch_attempts"] == 5
             and record["new_object_compilations"] == 1
             and len(objects) == 2 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 3
             and [[r["module"], r["stage"]] for r in record["stages"]] == STAGE_ORDER
             and objects[FINITE + ".olean"] == finite_spec["sha256"]
             and record["targets"][0]["compiled_this_run"] is False,
             "Exact retained-object admission plus bridge five-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Original finite compile plus its first same-object replay and both literal audits; then one bridge compile/replay/full audit. Fifty-one accepted imports unchanged, no ledger or canonical key."
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = reported_state(helper.check_state(object_root, plan, objects, frozen))
                record["failure_import_modes"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
                    record["failure_current_symlink_observations"] = {
                        "unchanged": legacy.observe_runtime_symlinks(
                            runtime_root, handoff["finite_runtime"]["unknown_historical_symlink_modes"])
                            == record["current_runtime_symlink_observations"],
                        "historical_mode_claim": False}
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
