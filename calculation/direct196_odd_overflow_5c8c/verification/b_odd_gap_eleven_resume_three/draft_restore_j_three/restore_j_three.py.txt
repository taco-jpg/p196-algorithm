#!/usr/bin/env python3
"""Restore the three complete original J contracts before the remaining 28 targets.

SOURCE_ONLY_DRAFT: authored against the frozen original-three custody descriptor.
No original acquisition, fixture execution, or proof execution was performed while authoring.
"""
import hashlib, json, os
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"
CACHE = "original_j_three"
ORIGINAL_OUT = Path("/home/runner/work/_temp/b-odd-gap-eleven-stage-isolated")
HISTORICAL_J_POLICY_SHA = "0a5d39366c048811a2aa79079777076d4912dfbceef4b8fd080153d543f883ae"
HISTORICAL_J_COMMON_SHA = "acfc16d7726a9258e2bdd64336c494b0bcd096a830e878509ca7efae4c4d965b"
HISTORICAL_RESTORE_I_SHA = "743ac06f94d3389ad76a9e7473669d0335d749ea5281746ccf8d3260998311ae"
COMPLETED = [
    "P196.Direct196Overflow.BFiveOddReturnProfile",
    "P196.Direct196Overflow.BFiveOddElevenCentre",
    "P196.Direct196Overflow.BFiveEvenReturnUpperCut"
]
FRESH = [
    "P196.Direct196Overflow.BFivePhysicalGap",
    "P196.Direct196Overflow.BNonfullCentralGap",
    "P196.Direct196Overflow.BNonfullGapParity",
    "P196.Direct196Overflow.BNonfullMFourReturnUpperCut",
    "P196.Direct196Overflow.BNonfullEvenReturnUpperCut",
    "P196.Direct196Overflow.BNonfullReturnParity",
    "P196.Direct196Overflow.BGrowingWPhysicalGap",
    "P196.Direct196Overflow.BNonfullMinimalGapW",
    "P196.Direct196Overflow.AZeroOlderTPrefixStates",
    "P196.Direct196Overflow.BSixthActual",
    "P196.Direct196Overflow.BNonfullMinimalGapZ",
    "P196.Direct196Overflow.BGrowingYPhysicalGap",
    "P196.Direct196Overflow.BNonfullMinimalGapY",
    "P196.Direct196Overflow.BEvenShortGapObstruction",
    "P196.Direct196Overflow.BNonfullEvenShortGap",
    "P196.Direct196Overflow.BNonfullOddCentreRefinement",
    "P196.Direct196Overflow.BOddGapElevenForcedWord",
    "P196.Direct196Overflow.BOddGapElevenClock",
    "P196.Direct196Overflow.BOddGapElevenMassClock",
    "P196.Direct196Overflow.BOddGapElevenInverseEnumeration",
    "P196.Direct196Overflow.BOddGapElevenInverseCompleteness",
    "P196.Direct196Overflow.BOddGapElevenOlderPump",
    "P196.Direct196Overflow.BFourteenBinaryContinuation",
    "P196.Direct196Overflow.BOddGapElevenNinePrefix",
    "P196.Direct196Overflow.BOddGapElevenNinePump",
    "P196.Direct196Overflow.BOddGapElevenNineOrdinary",
    "P196.Direct196Overflow.BOddGapElevenPumpOlderPrefix",
    "P196.Direct196Overflow.BOddGapElevenPumpOlder"
]
ACTION_NAMES = ["strict-build-0", "official-same-object-replay-0",
                "audit-imported-endpoints-0", "explicit-full-type-and-axiom-audit"]
API_KEYS = ("artifact", "run", "job")

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def same(left, right):
    return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(
        right, sort_keys=True, separators=(",", ":"))

def fields(actual, expected, label):
    need(isinstance(actual, dict) and all(k in actual and same(actual[k], v)
         for k, v in expected.items()), label)

def archive_view(descriptor):
    return {"transport": descriptor["transport"], "text_pins": descriptor["text_pins"],
            "object_pins": descriptor["binary_pins"]}

def local_members(name):
    index = COMPLETED.index(name)
    node = "targets/" + str(index).zfill(2) + "_" + name.rsplit(".", 1)[1]
    return node, [node + "/" + name for name in
                 ["execution.json", "target-0.json", "AuditTarget0.lean"] +
                 [action + ".log" for action in ACTION_NAMES]]

def historical_helpers(root, common, policy):
    """Authenticate the live pins first, then use the explicit historical J view."""
    retained = policy["retained_j"]
    fields(retained, {"policy_file": CONTROL + "/historical_j/policy.json",
        "policy_sha256": HISTORICAL_J_POLICY_SHA,
        "common_file": CONTROL + "/historical_j/common.py",
        "common_sha256": HISTORICAL_J_COMMON_SHA,
        "restore_i_file": CONTROL + "/restore_i.py",
        "restore_i_sha256": HISTORICAL_RESTORE_I_SHA}, "exact retained J context")
    for kind in ("policy", "common", "restore_i"):
        path, wanted = retained[kind + "_file"], retained[kind + "_sha256"]
        need(policy["program_sha256"].get(path) == wanted, "live retained J program pin")
        common.pinned(root, path, wanted)
    old_common, old = common.historical_j_context(root, policy)
    old_common.scope(old)
    old_raw = common.pinned(root, retained["policy_file"], HISTORICAL_J_POLICY_SHA).read_bytes()
    need(sha(old_raw) == HISTORICAL_J_POLICY_SHA and same(json.loads(old_raw), old),
         "whole unchanged historical J policy")
    need(old["target_order"] == policy["target_order"] == COMPLETED + FRESH and
         same(old["reuse_i"], policy["reuse_i"]) and
         same(old["input_modules"], policy["input_modules"]) and
         same(old["expected_provenance_counts"], policy["expected_provenance_counts"]) and
         same(old["runtime"], policy["runtime"]) and same(old["limits"], policy["limits"]),
         "same base335, order, original I protocol and fixed runtime resources")
    # All older installed Python/JSON dependencies keep the live admitted pins.
    # Only this J directory and its selected fresh sources are being continued.
    for path, wanted in old["program_sha256"].items():
        if not path.startswith(CONTROL + "/") and path.endswith((".py", ".json")):
            need(policy["program_sha256"].get(path) == wanted,
                 "live pin preserves every retained dependency: " + path)
    path = retained["restore_i_file"]
    need(old["program_sha256"][path] == HISTORICAL_RESTORE_I_SHA and
         policy["program_sha256"].get(old["reuse_i"]["descriptor_file"]) ==
         old["reuse_i"]["descriptor_sha256"], "unchanged installed I helper and descriptor")
    previous = common.load(root, path, HISTORICAL_RESTORE_I_SHA,
                           "b_odd_gap_eleven_resume_three_retained_i")
    prior = previous.load_descriptor(root, old_common, old)
    nested = previous.historical_helpers(root, old_common, old)
    return (old_common, old, previous, prior) + nested

def load_descriptor(root, common, policy):
    common.scope(policy)
    cfg = policy["reuse_j_three"]
    need(cfg["descriptor_file"] == CONTROL + "/original_j_three.json" and
         policy["program_sha256"].get(cfg["descriptor_file"]) == cfg["descriptor_sha256"],
         "live selected outer descriptor")
    d = common.jread(common.pinned(root, cfg["descriptor_file"], cfg["descriptor_sha256"]))
    old_common, old, previous, prior, *nested = historical_helpers(root, common, policy)
    fields(d, {"schema": "p196.b-odd-gap-eleven-original-three.v1",
        "repository": policy["repository"],
        "status": "AUTHENTICATED_ORIGINAL_J_PREFIX3_LOCAL_ACCEPTANCES_WHOLE_GATE_FAILED",
        "completed_modules": COMPLETED, "outer_completed_modules": COMPLETED,
        "outer_object_modules": COMPLETED, "original_acceptance": None,
        "source_policy_sha256": HISTORICAL_J_POLICY_SHA}, "exact original J prefix-three authority")
    need(set(d["source_targets"]) == set(COMPLETED) and
         all(same(d["source_targets"][n], old["targets"][n]) and
             same(d["source_targets"][n], policy["targets"][n]) for n in COMPLETED),
         "all three retained source, audit and whole target bindings")
    need(len(d["text_pins"]) == 51 and len(d["binary_pins"]) == 4 and
         set(d["object_pins"]) == set(COMPLETED) and
         set(d["original_local_contracts"]) == set(COMPLETED) and
         set(d["original_global_bindings"]) == set(COMPLETED),
         "exact51 texts, three objects and one opaque I carrier")
    fields(d["transport"], {"source_commit": cfg["transport_source_commit"],
        "run_id": cfg["transport_run_id"], "job_id": cfg["transport_job_id"],
        "run_attempt": 1, "status": "completed", "conclusion": "success",
        "artifact_id": cfg["artifact_id"], "artifact_name": cfg["artifact_name"],
        "artifact_bytes": cfg["artifact_bytes"], "artifact_sha256": cfg["artifact_sha256"],
        "artifact_expired": False}, "exact successful prefix-three compact transport")
    fields(d["original_native"], {"source_commit": cfg["original_source_commit"],
        "run_id": cfg["original_run_id"], "job_id": cfg["original_job_id"],
        "run_attempt": 1, "status": "completed", "conclusion": "failure",
        "global_status": "FAILED_INCOMPLETE", "failed_target": FRESH[0],
        "failed_global_index": 3, "failed_local_index": 0, "failed_action": "strict-build-0",
        "failed_log": "targets/03_BFivePhysicalGap/strict-build-0.log"},
        "original failure boundary without failed-object or whole-gate credit")
    fields(cfg, {"completed_modules": COMPLETED, "fresh_modules": FRESH,
        "original_actions": 12, "original_mathematical_assertions": 6,
        "original_definition_signatures": 0, "fresh_actions": 112,
        "fresh_mathematical_assertions": 92, "fresh_definition_signatures": 3,
        "definition_theorem_credit": 0, "accepted_original_context": 335,
        "ready_context": 338, "complete_context": 366, "nested_archive_acquisitions": 0},
        "current28/full92/definitions3 continuation owns exactly112 fresh actions")
    fields(d["counts"], {"completed_modules": 3, "mathematical_modules": 3,
        "mathematical_assertions": 6, "definition_modules": 0, "definition_signatures": 0,
        "definition_theorem_credit": 0, "full_audits": 3, "original_actions": 12,
        "original_input_modules": 335, "derived_passed_context": 338,
        "planned_complete_context": 366, "prior_input_actions_reused": 48,
        "original_texts": 51, "original_binary_members": 4, "original_members": 55,
        "compact_regular_files": 59, "original_target_order": COMPLETED + FRESH,
        "original_planned_modules": 31, "original_planned_mathematical_assertions": 98,
        "original_planned_definition_signatures": 3, "original_planned_actions": 124,
        "remaining_modules": 28, "remaining_mathematical_assertions": 92,
        "remaining_definition_signatures": 3, "remaining_actions": 112},
        "historical31 plan and current28 plan are distinct")
    fields(d["prior_i"], {"installed_descriptor_source_commit": cfg["original_source_commit"],
        "installed_descriptor_file": old["reuse_i"]["descriptor_file"],
        "materialization": {"member": "original_i/original.zip"},
        "transport": prior["transport"], "completed_modules": prior["completed_modules"],
        "original_contract_origins": prior["original_contract_origins"],
        "contract_locations": prior["contract_locations"], "counts": prior["counts"]},
        "whole original I authority and exact nested route")
    need(d["prior_i"]["descriptor_pin"]["sha256"] == old["reuse_i"]["descriptor_sha256"] and
         same(d["binary_pins"]["original_i/original.zip"],
              {"bytes": prior["transport"]["artifact_bytes"],
               "sha256": prior["transport"]["artifact_sha256"]}) and
         same(d["accepted335"]["original323"], prior["accepted334"]["original323"]) and
         same(d["accepted335"]["original_eight_bindings"], prior["accepted334"]["original_eight_bindings"]) and
         same(d["accepted335"]["original_three_bindings"], prior["accepted334"]["original_three_bindings"]) and
         same(d["accepted335"]["original_i_bindings"], prior["accepted335"]["original_i_bindings"]) and
         d["accepted335"]["total"] == 335 and d["accepted338"]["total"] == 338,
         "raw323 plus exact eight, three and I bindings; no invented raw335 bytes")
    return d

def validate_texts(texts, descriptor):
    need(set(texts) == set(descriptor["text_pins"]) and len(texts) == 51,
         "exact51 original J prefix-three texts")
    for path, pin in descriptor["text_pins"].items():
        raw = texts[path]
        need(isinstance(raw, bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"], "exact original J text: " + path)

def validate_original_contract(name, texts, records, descriptor, policy, audit_axioms):
    need(name in COMPLETED, "only the three original completed modules")
    index = COMPLETED.index(name)
    short = name.rsplit(".", 1)[1]
    node = "targets/" + str(index).zfill(2) + "_" + short
    b = descriptor["source_targets"][name]
    need(same(b, policy["targets"][name]), "current selection preserves each original target")
    route = {"carrier_members": [], "receipt_member": node + "/execution.json",
        "target_member": node + "/target-0.json", "import_audit_member": node + "/AuditTarget0.lean",
        "source_member": "payload/" + b["source"], "audit_member": "audits/" + short + ".lean",
        "object_member": "payload/" + b["object"]}
    need(same(descriptor["contract_locations"][name],
              {k: v for k, v in route.items() if k not in ("target_member", "import_audit_member")}),
         "exact outer original materialization")
    leaf = records["execution.json"]["targets"][name]
    local = records[route["receipt_member"]]
    target = records[route["target_member"]]
    origin = descriptor["original_contract_origins"][name]
    obj = descriptor["object_pins"][name]
    need(same(local, descriptor["original_local_contracts"][name]) and
         same(leaf, descriptor["original_global_bindings"][name]) and
         local["status"] == "ISOLATED_ACCEPTANCE" and local["completed_targets"] == [name] and
         set(local["targets"]) == {name} and same(local["targets"][name], target),
         "whole original leaf and genuine one-target local receipt")
    fields(leaf, {"status": "ISOLATED_ACCEPTANCE", "verification_role": "new_mathematical_target",
        "source_sha256": b["source_sha256"], "object_sha256": obj["sha256"],
        "full_type_audit_sha256": b["audit_sha256"], "endpoints": b["endpoints"],
        "new_endpoints": b["new_endpoints"], "retained_endpoints": [], "definition_endpoints": [],
        "new_mathematical_credit": True, "new_module_name": True, "definition_support_credit": False,
        "receipt": route["receipt_member"], "receipt_sha256": sha(texts[route["receipt_member"]]),
        "axioms": target["axioms"]}, "all original mathematical credit and receipt fields")
    fields(origin, {"source_commit": descriptor["original_native"]["source_commit"],
        "run_id": str(descriptor["original_native"]["run_id"]),
        "job_id": descriptor["original_native"]["job_id"], "run_attempt": 1,
        "policy_sha256": descriptor["source_policy_sha256"], "receipt": route["receipt_member"],
        "receipt_sha256": leaf["receipt_sha256"], "source_sha256": b["source_sha256"],
        "audit_sha256": b["audit_sha256"], "object": obj,
        "transport_source_commit": descriptor["transport"]["source_commit"],
        "transport_run_id": descriptor["transport"]["run_id"],
        "transport_job_id": descriptor["transport"]["job_id"],
        "transport_artifact_id": descriptor["transport"]["artifact_id"],
        "materialization": {"member": route["receipt_member"]},
        "source_materialization": {"member": route["source_member"]},
        "audit_materialization": {"member": route["audit_member"]},
        "object_materialization": {"member": route["object_member"]}},
        "complete original provider and materialization identity")
    need(same(obj, descriptor["binary_pins"][route["object_member"]]) and
         sha(texts[route["source_member"]]) == b["source_sha256"] and
         sha(texts[route["audit_member"]]) == b["audit_sha256"], "source, full audit and object join")
    payload, original_node = ORIGINAL_OUT / "payload", ORIGINAL_OUT / node
    fields(target, {"status": "passed", "stage": "complete", "module": name,
        "source": str(payload / b["source"]), "source_sha256": b["source_sha256"],
        "object": str(payload / b["object"]), "object_sha256": obj["sha256"],
        "endpoints": b["endpoints"], "completed_predecessors": [], "predecessor_objects": {},
        "object_unchanged_after_replay": True, "strict_object_and_replayed_object_identical": True,
        "source_unchanged": True, "object_unchanged": True},
        "original complete strict/replay/import target with local0 predecessors")
    runtime = records["runtime.json"]
    compiler, checker = runtime["compiler"], runtime["checker"]
    commands = [[compiler, "-j1", "-DwarningAsError=true", "-o",
                 str(payload / b["object"]), str(payload / b["source"])],
                [checker, name],
                [compiler, "-j1", "-DwarningAsError=true", str(original_node / "AuditTarget0.lean")],
                [compiler, "-j1", "-DwarningAsError=true", str(ORIGINAL_OUT / route["audit_member"])]]
    actions = local["actions"] + [local["full_type_audit"]]
    need(len(actions) == 4 and same(local["actions"],
         [target["build"], target["replay"], target["endpoint_audit"]]),
         "three original actions and separate full type audit")
    for action, action_name, command in zip(actions, ACTION_NAMES, commands):
        relative_log = node + "/" + action_name + ".log"
        fields(action, {"name": action_name, "command": command, "status": "passed", "exit_code": 0,
            "wall_timeout": False, "cwd": str(payload / "sources"), "log": str(ORIGINAL_OUT / relative_log),
            "LEAN_NUM_THREADS": "1", "LEAN_PATH": str(payload / "lib"), "cpu_limit_seconds": 1200,
            "wall_limit_seconds": 1200, "address_space_limit_bytes": 8589934592},
            "whole original successful fixed-resource action")
        need(isinstance(action["cpu_affinity"], list) and len(action["cpu_affinity"]) == 1 and
             sha(texts[relative_log]) == action["log_sha256"], "one CPU and exact original log")
    imported = ("import " + name + "\n" + "".join("#print axioms " + e + "\n"
                for e in b["endpoints"])).encode()
    need(texts[route["import_audit_member"]] == imported and
         target["audit_source_sha256"] == sha(imported), "exact generated AuditTarget0 source")
    for action_name in ("strict-build-0", "audit-imported-endpoints-0", "explicit-full-type-and-axiom-audit"):
        parsed = audit_axioms(texts[node + "/" + action_name + ".log"].decode(), b["endpoints"])
        need(same(parsed, target["axioms"]), "strict, imported and full original axiom maps agree")
    need(same(target["build_axioms"], target["axioms"]), "whole original strict axiom map")
    return leaf

def validate_original_context(texts, records, descriptor, policy, old_policy, prior_descriptor, result):
    finite8, finite_locations, three, three_locations, original_i, i_locations, original323, original335 = result
    need(sha(texts["policy.json"]) == HISTORICAL_J_POLICY_SHA and
         same(records["policy.json"], old_policy), "whole exact original J policy")
    g, native = records["execution.json"], descriptor["original_native"]
    need(same({k: v for k, v in g.items() if k != "targets"}, descriptor["original_global_fields"]) and
         same(g["targets"], descriptor["original_global_bindings"]),
         "entire failed global receipt and all three unchanged global bindings")
    origins = {name: b["original_origin"] for name, b in dict(finite8, **three, **original_i).items()}
    fields(g, {"schema": "p196.b-odd-gap-eleven-isolated-execution.v1",
        "status": "FAILED_INCOMPLETE", "source_commit": native["source_commit"],
        "run_id": str(native["run_id"]), "run_attempt": 1, "policy_sha256": HISTORICAL_J_POLICY_SHA,
        "target_order": COMPLETED + FRESH, "completed_targets": COMPLETED,
        "completed_full_type_audits": COMPLETED, "fresh_native_modules": COMPLETED,
        "reused_native_modules": [], "active_target": FRESH[0], "accepted_inputs": 335,
        "reused_input_native_modules": old_policy["input_modules"]["finite8"] +
            old_policy["input_modules"]["original_b_finite3"] + old_policy["input_modules"]["original_i"],
        "new_mathematical_targets": old_policy["new_mathematical_modules"],
        "new_definition_targets": old_policy["new_definition_support_modules"],
        "original_completed_actions_reused": 48, "original_finite8_actions_reused": 32,
        "original_b_finite3_actions_reused": 12, "original_i_actions_reused": 4,
        "original_b_finite3_actions_repeated": 0, "original_i_actions_repeated": 0,
        "original_actions_repeated": 0, "reused_contract_origins": origins,
        "reused_mixed_phase_origins": {}, "accepted_dependency_compilation": False,
        "accepted_dependency_replay": False, "canonical_full_gate_pass": False,
        "native_ledger_entries_created": False, "p196_status": "UNDECIDED",
        "stage1_target_objects_restored": 0, "preserved_stage1": old_policy["retained_stage1"],
        "preserved_finite8": old_policy["retained_finite8"],
        "preserved_b_finite3": old_policy["retained_b_finite3"], "preserved_i": old_policy["retained_i"],
        "accepted_provenance_counts": old_policy["expected_provenance_counts"],
        "utility_sha256": old_policy["utility_sha256"]}, "original31-target failure preserves base335 authority")
    need(set(g["targets"]) == set(COMPLETED) and isinstance(g["run_id"], str) and
         "acceptance.json" not in texts and descriptor["original_acceptance"] is None,
         "three complete contracts do not assert final366 acceptance")
    fields(records["intake.json"], {"schema": "p196.b-odd-gap-eleven-original-intake.v1",
        "status": "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN", "source_commit": native["source_commit"],
        "policy_sha256": HISTORICAL_J_POLICY_SHA, "accepted_inputs": 335,
        "accepted_provenance_counts": old_policy["expected_provenance_counts"],
        "parsed_closure_count": 366, "fresh_source_targets": 31, "fresh_actions": 124,
        "fresh_full_type_assertions": 98, "full_type_assertions": 98,
        "new_mathematical_modules": 30, "new_definition_support_modules": 1,
        "definition_signature_checks": 3, "total_type_signature_and_theorem_assertions": 101,
        "accepted_objects_replayed": False, "accepted_sources_recompiled": False,
        "Lean_invocations": 0, "ledger_writes": False, "traces_created": False,
        "new_proof_acceptance_claimed": False, "canonical_full_gate_pass": False,
        "p196_status": "UNDECIDED", "original_finite8_actions_reused": 32,
        "original_b_finite3_actions_reused": 12, "original_i_actions_reused": 4,
        "original_finite8_actions_repeated": 0, "original_b_finite3_actions_repeated": 0,
        "original_i_actions_repeated": 0, "preserved_stage1": old_policy["retained_stage1"],
        "preserved_finite8": old_policy["retained_finite8"],
        "preserved_b_finite3": old_policy["retained_b_finite3"], "preserved_i": old_policy["retained_i"],
        "source_inventory": old_policy["source_inventory"]}, "original historical31/full98/definitions3 intake")
    runtime = records["runtime.json"]
    fields(runtime, {"status": "passed", "checker_build_required": True,
        "compiler": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
        "checker": "/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker/.lake/build/bin/lean4checker",
        "compiler_sha256": policy["runtime"]["compiler_sha256"],
        "checker_sha256": policy["runtime"]["checker_sha256"]}, "original exact runtime")
    bootstrap = runtime["checker_bootstrap"]
    fields(bootstrap, {"name": "official-checker-bootstrap", "status": "passed", "exit_code": 0,
        "wall_timeout": False,
        "command": ["elan", "run", policy["runtime"]["toolchain"], "lake", "build", "lean4checker"],
        "cwd": "/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker",
        "cpu_limit_seconds": 1200, "wall_limit_seconds": 600,
        "address_space_limit_bytes": 8589934592, "LEAN_NUM_THREADS": "1", "LEAN_PATH": None},
        "original checker bootstrap remains distinct from mathematical actions")
    need(isinstance(bootstrap["cpu_affinity"], list) and len(bootstrap["cpu_affinity"]) == 1,
         "original bootstrap uses one CPU")
    for context, key in (("original_i", "reuse_i"), ("original_three", None)):
        pin = descriptor["current_restoration_records"][context]
        path = context + "/restoration.json"
        restored = records[path]
        need(pin["path"] == path and same(restored, pin["fields"]) and
             len(texts[path]) == pin["bytes"] and sha(texts[path]) == pin["sha256"] and
             g[context + "_restoration_sha256"] == pin["sha256"],
             "complete saved original-run restoration envelope: " + context)
        fields(restored, {"source_commit": native["source_commit"], "run_id": str(native["run_id"]),
            "run_attempt": 1, "policy_sha256": HISTORICAL_J_POLICY_SHA,
            "historical_child_plans_retained": True, "new_acceptance_claimed": False,
            "Lean_invocations": 0, "ledger_writes": 0}, "original current identity is not nested history")
    fields(records["original_i/restoration.json"], {
        "descriptor_sha256": old_policy["reuse_i"]["descriptor_sha256"],
        "accepted_inputs": 335, "fresh_modules": COMPLETED + FRESH, "fresh_actions": 124,
        "fresh_mathematical_modules": 30, "fresh_mathematical_assertions": 98,
        "fresh_definition_modules": 1, "fresh_definition_signatures": 3,
        "definition_theorem_credit": 0, "complete_context": 366,
        "origins": prior_descriptor["original_contract_origins"],
        "historical_current_restoration_records": prior_descriptor["current_restoration_records"],
        "original_actions_reused": 4, "original_actions_repeated": 0,
        "current_api_snapshot_count": 15,
        "current_original_three_restoration_sha256":
            descriptor["current_restoration_records"]["original_three"]["sha256"]},
        "historical child I retains the original31-target plan")
    fields(records["original_three/restoration.json"], {
        "accepted_inputs": 334, "fresh_modules": prior_descriptor["completed_modules"],
        "fresh_actions": 4, "fresh_mathematical_assertions": 2, "complete_context": 335,
        "original_actions_reused": 12, "original_actions_repeated": 0},
        "historical child-three retains the original I singleton plan")
    origin = records["accepted_input_origin_receipt.json"]
    pin = descriptor["accepted335"]["original_origin_receipt"]
    need(len(texts["accepted_input_origin_receipt.json"]) == pin["bytes"] and
         sha(texts["accepted_input_origin_receipt.json"]) == pin["sha256"],
         "exact whole original335 provenance receipt bytes")
    fields(origin, {"status": "EXACT335_ORIGINAL_BINDINGS_REUSED",
        "original_finite8_bindings": finite8, "original_b_finite3_bindings": three,
        "original_i_bindings": original_i,
        "original_three_origins": {n: b["original_origin"] for n, b in three.items()},
        "original_i_origins": prior_descriptor["original_contract_origins"],
        "original_three_restoration_sha256": descriptor["current_restoration_records"]["original_three"]["sha256"],
        "original_i_restoration_sha256": descriptor["current_restoration_records"]["original_i"]["sha256"],
        "original323_sha256": descriptor["accepted335"]["original323"]["sha256"],
        "new_compilations": 0, "new_replays": 0, "ledger_writes": False, "traces_created": False},
        "whole raw323 plus eight plus three plus I provenance join")
    for field, group in (("original314_selected", "original314"), ("completed36_selected", "completed36"),
                        ("external_selected", "fullhigh"), ("original_finite8_selected", "finite8"),
                        ("original_b_finite3_selected", "original_b_finite3"),
                        ("original_i_selected", "original_i")):
        need(origin[field] == old_policy["input_modules"][group] == policy["input_modules"][group],
             "same original335 selected input group")
    need(len(original323) == 323 and len(original335) == 335 and
         same(finite8, descriptor["accepted335"]["original_eight_bindings"]) and
         same(three, descriptor["accepted335"]["original_three_bindings"]) and
         same(original_i, descriptor["accepted335"]["original_i_bindings"]),
         "exact base335 dictionaries from complete older validators")
    expected_graph = {n: b["imports"] for n, b in original335.items()}
    expected_graph.update({n: old_policy["targets"][n]["imports"] for n in COMPLETED + FRESH})
    need(len(expected_graph) == 366 and same(records["parsed_imports.json"], expected_graph),
         "entire historical366 import graph, including the unattempted definition-only module")
    failed = native["failed_log"]
    need(failed == "targets/03_BFivePhysicalGap/strict-build-0.log" and
         len(texts[failed]) == native["failed_log_pin"]["bytes"] == 3466 and
         sha(texts[failed]) == native["failed_log_pin"]["sha256"] and
         FRESH[0] not in descriptor["object_pins"] and
         all("targets/03_" not in x or x == failed for x in texts),
         "exact original global03/local0 failure log without failed object or contract")

def original_failed_metadata(meta, descriptor):
    n = descriptor["original_native"]
    fields(meta["artifact"], {"id": n["artifact_id"],
        "name": n["artifact_name"],
        "size_in_bytes": n["artifact_bytes"], "digest": "sha256:" + n["artifact_sha256"],
        "expired": False}, "original failed native artifact identity")
    fields(meta["artifact"]["workflow_run"], {"id": n["run_id"], "head_sha": n["source_commit"]},
           "original artifact producer")
    fields(meta["run"], {"id": n["run_id"], "head_sha": n["source_commit"], "run_attempt": 1,
        "status": "completed", "conclusion": "failure"}, "original failed native run")
    fields(meta["job"], {"id": n["job_id"], "run_id": n["run_id"],
        "status": "completed", "conclusion": "failure"}, "original failed native job")

def validate_context_api(texts, records, descriptor, descriptors, transport_api_metadata):
    expected = {context + "/" + key + ".current.json"
                for context in descriptors for key in API_KEYS}
    need(set(descriptor["current_api_records"]) == expected and len(expected) == 15,
         "exact fifteen historical J-current API records")
    for path in expected:
        pin = descriptor["current_api_records"][path]
        need(pin["path"] == path and len(texts[path]) == pin["bytes"] and
             sha(texts[path]) == pin["sha256"] and same(records[path], pin["fields"]),
             "whole saved current API bytes and parsed identity: " + path)
    for context, prior in descriptors.items():
        transport_api_metadata({key: records[context + "/" + key + ".current.json"]
                                for key in API_KEYS}, prior)

def validate_current_metadata(out, common, descriptors, transport_api_metadata):
    need(len(descriptors) == 6, "one outer J3 and five nested carrier contexts")
    for context, prior in descriptors.items():
        meta = {}
        for key in API_KEYS:
            path = out / context / (key + ".current.json")
            need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 1048576,
                 "all eighteen bounded current API snapshots")
            meta[key] = common.jread(path)
        transport_api_metadata(meta, prior)

def bindings_and_locations(out, descriptor):
    bindings,locations = {},{}
    for name in COMPLETED:
        source,origin = descriptor["source_targets"][name],descriptor["original_contract_origins"][name]
        route = descriptor["contract_locations"][name]
        need(route == {"carrier_members":[],
            "receipt_member":origin["receipt"],"source_member":"payload/"+source["source"],
            "audit_member":"audits/"+name.rsplit(".",1)[1]+".lean",
            "object_member":"payload/"+source["object"]}, "exact original contract materialization route")
        bindings[name] = {"source":source["source"],"object":source["object"],
            "source_sha256":source["source_sha256"],"object_sha256":origin["object"]["sha256"],
            "imports":source["imports"],"endpoints":source["endpoints"],
            "acceptance_source":"original_b_odd_gap_eleven_prefix3_isolated_contract",
            "new_compilation":False,"new_replay":False,
            "original_source_commit":origin["source_commit"],"original_run_id":origin["run_id"],
            "original_job_id":origin["job_id"],"original_policy_sha256":origin["policy_sha256"],
            "original_receipt_sha256":origin["receipt_sha256"],
            "original_full_type_audit_sha256":source["audit_sha256"],
            "verification_role":source["verification_role"],
            "original_definition_endpoints":source["definition_endpoints"],
            "definition_theorem_credit":0,"original_origin":origin}
        locations[name] = {kind:out/CACHE/"original/payload"/source[kind] for kind in ("source","object")}
    need(same(bindings,descriptor["accepted338"]["original_j_three_bindings"]),
         "complete original J prefix-three reuse bindings preserve their original identities")
    return bindings,locations

def validate_all(root, out, common, policy, descriptor, utility):
    need(same(descriptor, load_descriptor(root, common, policy)), "live selected whole J3 descriptor")
    history = historical_helpers(root, common, policy)
    old_common, old, previous, prior = history[:4]
    i_common, i_policy, three, d3, f_common, f_policy, eight, one, two, d8, d1, d2, substrate = history[4:]
    # This is a pure validation call, never historical restore or historical verify.
    result = previous.validate_all(root, out, old_common, old, prior, utility)
    need(isinstance(result, tuple) and len(result) == 8, "unchanged eight-value base335 preparation result")
    original323, original335 = result[-2:]
    raw323 = out / eight.CACHE / "prior_four/accepted_inputs.json"
    need(raw323.is_file() and not raw323.is_symlink() and
         raw323.stat().st_size == descriptor["accepted335"]["original323"]["bytes"] and
         common.digest(raw323) == descriptor["accepted335"]["original323"]["sha256"],
         "exact saved raw323 remains separate from reconstructed335 metadata")
    cache, outer = out / CACHE, out / CACHE / "original"
    texts = {}
    for path in descriptor["text_pins"]:
        source = outer / path
        need(source.is_file() and not source.is_symlink() and source.stat().st_size <= 1048576,
             "bounded saved original J text")
        texts[path] = source.read_bytes()
    validate_texts(texts, descriptor)
    records = {path: json.loads(raw) for path, raw in texts.items() if path.endswith(".json")}
    validate_original_context(texts, records, descriptor, policy, old, prior, result)
    for name in COMPLETED:
        validate_original_contract(name, texts, records, descriptor, policy, utility.audit_axioms)
    nested = {previous.CACHE: prior, three.CACHE: d3, two.CACHE: d2, one.CACHE: d1, eight.CACHE: d8}
    validate_context_api(texts, records, descriptor, nested, substrate.transport_api_metadata)
    validate_current_metadata(out, common, {CACHE: descriptor, **nested}, substrate.transport_api_metadata)
    for path, pin in descriptor["binary_pins"].items():
        source = outer / path
        need(source.is_file() and not source.is_symlink() and
             source.stat().st_size == pin["bytes"] <= 16 * 1048576 and
             common.digest(source) == pin["sha256"], "exact original J object or opaque I member")
    need(descriptor["metadata_members"]["paths"] ==
         ["artifact.original.json", "run.original.json", "job.original.json"],
         "separate original producer metadata members")
    original_failed_metadata({key: common.jread(outer / (key + ".original.json"))
                              for key in API_KEYS}, descriptor)
    receipt = outer / "receipt.json"
    need(receipt.is_file() and not receipt.is_symlink() and
         same(common.jread(receipt), descriptor["original_transport_receipt"]) and
         receipt.stat().st_size == descriptor["receipt_writer"]["bytes"] and
         common.digest(receipt) == descriptor["receipt_writer"]["sha256"],
         "complete original stream receipt and exact selected writer bytes")
    actual = set()
    for path in outer.rglob("*"):
        need(not path.is_symlink(), "no original J3 cache symlink")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
    need(actual == substrate.expected_archive_files(archive_view(descriptor)),
         "complete59-member compact J3 carrier inventory")
    archive = cache / "original.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == descriptor["transport"]["artifact_bytes"] <= 2 * 1048576 and
         common.digest(archive) == descriptor["transport"]["artifact_sha256"],
         "whole exact bounded original J3 compact archive")
    original_j, j_locations = bindings_and_locations(out, descriptor)
    need(not set(original_j).intersection(original335), "three distinct original J target names")
    ready = dict(original335, **original_j)
    counts = {}
    for binding in ready.values():
        key = binding["acceptance_source"]
        counts[key] = counts.get(key, 0) + 1
    need(len(ready) == 338 and counts == descriptor["accepted338"]["provenance_counts"] and
         all(b["new_compilation"] is False and b["new_replay"] is False for b in ready.values()),
         "base335 plus three original contracts gives338 without repeated proof credit")
    for name in COMPLETED:
        for kind in ("source", "object"):
            source = j_locations[name][kind]
            need(source.is_file() and not source.is_symlink() and
                 common.digest(source) == original_j[name][kind + "_sha256"],
                 "all three original J sources and objects pass before payload copies")
    return result, texts, records

def writer_bytes(fields_now):
    return (json.dumps(fields_now, indent=2, sort_keys=True) + "\n").encode()

def child_restoration_fields(descriptor):
    """Preserve both historical plans; update current identities and the child-byte join."""
    current = {"source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
               "policy_sha256": os.environ["PINS_SHA256"]}
    child_three = json.loads(json.dumps(descriptor["current_restoration_records"]["original_three"]["fields"]))
    child_three.update(current)
    child_i = json.loads(json.dumps(descriptor["current_restoration_records"]["original_i"]["fields"]))
    child_i.update(current)
    child_i["current_original_three_restoration_sha256"] = sha(writer_bytes(child_three))
    return child_i, child_three

def restoration_fields(policy, descriptor):
    child_i, child_three = child_restoration_fields(descriptor)
    return {"schema": "p196.b-odd-gap-eleven.original-j-three-restoration.v1",
        "status": "ORIGINAL_J_THREE_CONTRACTS_AUTHENTICATED_NO_LEAN",
        "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": 1,
        "policy_sha256": os.environ["PINS_SHA256"],
        "descriptor_sha256": policy["reuse_j_three"]["descriptor_sha256"],
        "completed_modules": COMPLETED, "original_actions_reused": 12, "original_actions_repeated": 0,
        "original_mathematical_modules": 3, "original_mathematical_assertions": 6,
        "original_definition_signatures": 0, "definition_theorem_credit": 0,
        "prior_original_input_actions_reused": 48, "prior_original_input_actions_repeated": 0,
        "all_original_actions_reused": 60, "accepted_inputs": 335,
        "ready_context_after_install": 338, "complete_context": 366,
        "fresh_modules": FRESH, "fresh_actions": 112, "fresh_mathematical_modules": 27,
        "fresh_mathematical_assertions": 92, "fresh_definition_modules": 1,
        "fresh_definition_signatures": 3, "origins": descriptor["original_contract_origins"],
        "original_global_status": "FAILED_INCOMPLETE", "historical_J_policy_sha256": HISTORICAL_J_POLICY_SHA,
        "historical_current_restoration_records": descriptor["current_restoration_records"],
        "child_original_i_context": {"kind": "UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "current_execution_plan_owner": "restore_j_three", "planned_fresh_modules": COMPLETED + FRESH,
            "planned_fresh_actions": 124, "planned_fresh_mathematical_assertions": 98,
            "planned_fresh_definition_signatures": 3, "accepted_inputs": 335, "complete_context": 366},
        "child_original_three_context": {"kind": "UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "current_execution_plan_owner": "restore_j_three",
            "planned_fresh_modules": descriptor["prior_i"]["completed_modules"],
            "planned_fresh_actions": 4, "planned_fresh_mathematical_assertions": 2,
            "accepted_inputs": 334, "complete_context": 335},
        "current_original_i_restoration_sha256": sha(writer_bytes(child_i)),
        "current_original_three_restoration_sha256": sha(writer_bytes(child_three)),
        "current_api_snapshot_count": 18, "current_restoration_envelope_count": 3,
        "historical_child_plans_retained": True, "new_acceptance_claimed": False,
        "Lean_invocations": 0, "ledger_writes": 0, "nested_archive_acquisitions": 0}

def _validate_restored_bundle(root, out, common, policy, descriptor, utility):
    result, texts, records = validate_all(root, out, common, policy, descriptor, utility)
    history = historical_helpers(root, common, policy)
    old_common, old, previous, prior = history[:4]
    i_common, i_policy, three, d3, f_common, f_policy, eight, one, two, d8, d1, d2, substrate = history[4:]
    child_i, child_three = child_restoration_fields(descriptor)
    need(same(three.restoration_fields(i_policy, d3), child_three) and
         same(previous.restoration_fields(old, prior), child_i),
         "exact retained child writers have current identities and unchanged historical plans")
    previous.validate_restored(root, out, old_common, old, prior, utility)
    fields_now = restoration_fields(policy, descriptor)
    for context, expected, hash_key in (
            (previous.CACHE, child_i, "current_original_i_restoration_sha256"),
            (three.CACHE, child_three, "current_original_three_restoration_sha256")):
        path = out / context / "restoration.json"
        need(path.is_file() and not path.is_symlink() and path.read_bytes() == writer_bytes(expected) and
             common.digest(path) == fields_now[hash_key], "exact current child envelope bytes")
    path = out / CACHE / "restoration.json"
    need(path.is_file() and not path.is_symlink() and path.read_bytes() == writer_bytes(fields_now),
         "current outer J3 writer exclusively owns the28/full92/definitions3/112 continuation")
    return result, texts, records

def validate_restored(root, out, common, policy, descriptor, utility):
    result, texts, records = _validate_restored_bundle(root, out, common, policy, descriptor, utility)
    return result

def acquire_originals(root, out, common, policy, descriptor, reader, utility):
    common.verify(root, out, root / CONTROL / "policy.json", policy)
    need(same(descriptor, load_descriptor(root, common, policy)), "current admitted exact J3 descriptor")
    need(out.resolve() == ORIGINAL_OUT and
         all(not (out / name).exists() and not (out / name).is_symlink()
             for name in ("payload", "execution.json", "acceptance.json")),
         "all original contracts and command paths precede any payload copy or proof attempt")
    history = historical_helpers(root, common, policy)
    old_common, old, previous, prior = history[:4]
    i_common, i_policy, three, d3, f_common, f_policy, eight, one, two, d8, d1, d2, substrate = history[4:]
    cache_names = (CACHE, previous.CACHE, three.CACHE, two.CACHE, one.CACHE, eight.CACHE)
    need(len(set(cache_names)) == 6 and
         all(not (out / name).exists() and not (out / name).is_symlink() for name in cache_names),
         "all six custody caches are fresh before any request")
    cache = out / CACHE
    cache.mkdir()
    three.fetch_current_metadata(cache, descriptor, reader, substrate, policy["repository"])
    transport = descriptor["transport"]
    raw = reader.get("https://api.github.com/repos/" + policy["repository"] +
                     "/actions/artifacts/" + str(transport["artifact_id"]) + "/zip")
    need(len(raw) == transport["artifact_bytes"] <= 2 * 1048576 and sha(raw) == transport["artifact_sha256"],
         "one exact bounded original J3 archive acquisition")
    with (cache / "original.zip").open("xb") as stream:
        stream.write(raw)
    (cache / "original.zip").chmod(0o444)
    del raw
    substrate.unpack(cache / "original.zip", cache / "original", archive_view(descriptor))
    # Every nested ZIP is supplied by its exact parent; these calls fetch metadata only.
    three.seed_nested(out, cache / "original/original_i/original.zip", previous.CACHE, prior,
                      common, policy, reader, substrate)
    three.seed_nested(out, out / previous.CACHE / "original/original_three/original.zip", three.CACHE, d3,
                      common, policy, reader, substrate)
    three.seed_nested(out, out / three.CACHE / "original/original_two/original.zip", two.CACHE, d2,
                      common, policy, reader, substrate)
    three.seed_nested(out, out / two.CACHE / "original/original_one/original.zip", one.CACHE, d1,
                      common, policy, reader, substrate)
    three.seed_nested(out, out / one.CACHE / "original/original_eight/original.zip", eight.CACHE, d8,
                      common, policy, reader, substrate)
    substrate.unpack(out / eight.CACHE / "original/original_four/original.zip",
                     out / eight.CACHE / "prior_four", d8["prior_four"])
    result, texts, records = validate_all(root, out, common, policy, descriptor, utility)
    child_i, child_three = child_restoration_fields(descriptor)
    need(same(three.restoration_fields(i_policy, d3), child_three) and
         same(previous.restoration_fields(old, prior), child_i),
         "all original contracts pass before exact current envelope writers")
    common.atomic(out / three.CACHE / "restoration.json", child_three)
    common.atomic(out / previous.CACHE / "restoration.json", child_i)
    outer = restoration_fields(policy, descriptor)
    need(common.digest(out / three.CACHE / "restoration.json") ==
         outer["current_original_three_restoration_sha256"] and
         common.digest(out / previous.CACHE / "restoration.json") ==
         outer["current_original_i_restoration_sha256"], "both child writer bytes bound by new outer envelope")
    common.atomic(cache / "restoration.json", outer)
    return result

def restore(root, out, common, policy, descriptor, reader, utility):
    return acquire_originals(root, out, common, policy, descriptor, reader, utility)

def validate_installed(root, out, common, policy, descriptor, utility):
    result, texts, records = _validate_restored_bundle(root, out, common, policy, descriptor, utility)
    need(out.resolve() == ORIGINAL_OUT, "exact original command paths remain unchanged")
    for name in COMPLETED:
        binding = policy["targets"][name]
        node, members = local_members(name)
        for member in members:
            path = out / member
            need(path.is_file() and not path.is_symlink() and path.read_bytes() == texts[member],
                 "installed original local receipt, target, audit and log bytes")
        actual = set()
        for path in (out / node).rglob("*"):
            need(not path.is_symlink(), "no original target-node symlink")
            if path.is_file():
                actual.add(path.relative_to(out).as_posix())
        need(actual == set(members), "exact seven original local target files")
        for kind, wanted in (("source", binding["source_sha256"]),
                             ("object", descriptor["object_pins"][name]["sha256"])):
            path = out / "payload" / binding[kind]
            need(path.is_file() and not path.is_symlink() and common.digest(path) == wanted,
                 "installed original source and object identity")
        audit = out / "audits" / (name.rsplit(".", 1)[1] + ".lean")
        need(audit.is_file() and not audit.is_symlink() and common.digest(audit) == binding["audit_sha256"],
             "installed complete original full-type audit")
    return result, texts, records

def install_original_targets(root, out, common, policy, descriptor, utility):
    result, texts, records = _validate_restored_bundle(root, out, common, policy, descriptor, utility)
    need(out.resolve() == ORIGINAL_OUT and not (out / "execution.json").exists() and
         not (out / "acceptance.json").exists(), "original restore precedes current proof attempt")
    accepted = result[-1]
    expected = {b["object"]: b["object_sha256"] for b in accepted.values()}
    actual = {}
    for path in (out / "payload/lib").rglob("*"):
        need(not path.is_symlink(), "no initial object-root symlink")
        if path.is_file():
            need(path.suffix == ".olean", "only original Lean objects before restore")
            actual[path.relative_to(out / "payload").as_posix()] = common.digest(path)
    need(len(expected) == 335 and actual == expected, "exact335 object inventory before original J3 copies")
    for name in COMPLETED:
        binding = policy["targets"][name]
        node, members = local_members(name)
        need(not (out / node).exists() and not (out / node).is_symlink() and
             not (out / "payload" / binding["object"]).exists() and
             not (out / "payload" / binding["object"]).is_symlink(),
             "exclusive original target destinations before any copied contract")
        source, audit = out / "payload" / binding["source"], out / "audits" / (name.rsplit(".", 1)[1] + ".lean")
        need(source.is_file() and not source.is_symlink() and common.digest(source) == binding["source_sha256"] and
             audit.is_file() and not audit.is_symlink() and common.digest(audit) == binding["audit_sha256"],
             "all three current sources and full audits match originals before copying")
    outer = out / CACHE / "original"
    completed = {}
    for name in COMPLETED:
        binding = policy["targets"][name]
        node, members = local_members(name)
        (out / node).mkdir(parents=True, exist_ok=False)
        for member in members:
            common.copy_exact(outer / member, out / member, descriptor["text_pins"][member]["sha256"])
        wanted = descriptor["object_pins"][name]["sha256"]
        common.copy_exact(outer / "payload" / binding["object"],
                          out / "payload" / binding["object"], wanted)
        completed[name] = wanted
    validate_installed(root, out, common, policy, descriptor, utility)
    need(len(accepted) + len(completed) == 338, "all three originals are ready before fresh execution")
    return completed, dict(records["execution.json"]["targets"])

def fixed_inputs(out):
    result = {}
    for name in (CACHE,"original_i","original_three","original_two","original_one","original_eight"):
        folder = out/name
        need(folder.is_dir() and not folder.is_symlink(), "all six retained original caches")
        for path in folder.rglob("*"):
            need(not path.is_symlink(), "no mutable original-cache symlink")
            if path.is_file():
                result[path] = sha(path.read_bytes())
    return result

