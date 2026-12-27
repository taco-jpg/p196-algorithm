#!/usr/bin/env python3
"""Reuse four complete original G contracts; run only the two remaining targets."""
import hashlib, json, os
from pathlib import Path

CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1"
CACHE = "original_g_four"
ORIGINAL_OUT = Path("/home/runner/work/_temp/b-finite6-stage-isolated")
COMPLETED = [
    "P196.Direct196Overflow.BNinthGrowthRelation",
    "P196.Direct196Overflow.BTenthNoGrowthPrefix",
    "P196.Direct196Overflow.BEleventhGrowthRelation",
    "P196.Direct196Overflow.BGrowingYThirteenObstruction"]
FRESH = ["P196.Direct196Overflow.BShortReturnObstructions",
         "P196.Direct196Overflow.BThirteenGrowthRelation"]
ACTION_NAMES = ["strict-build-0", "official-same-object-replay-0",
                "audit-imported-endpoints-0", "explicit-full-type-and-axiom-audit"]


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


def previous_helper(root, common, policy):
    path = CONTROL + "/restore_three.py"
    return common.load(root, path, policy["program_sha256"][path],
                       "b_finite6_resume_four_previous_three")


def original_policy(root, common, policy):
    cfg = policy["resume_four"]
    raw = common.pinned(root, cfg["original_policy_file"],
                        cfg["original_policy_sha256"]).read_bytes()
    return raw, json.loads(raw)


def load_descriptor(root, common, policy):
    common.scope(policy)
    cfg = policy["resume_four"]
    d = common.jread(common.pinned(root, cfg["descriptor_file"], cfg["descriptor_sha256"]))
    old_raw, old = original_policy(root, common, policy)
    previous = previous_helper(root, common, policy)
    d3 = previous.load_descriptor(root, common, policy)
    fields(d, {"schema": "p196.b-finite6.original-four.v1",
        "repository": policy["repository"],
        "status": "OWNER_AUTHENTICATED_ORIGINAL_FOUR_PENDING_INDEPENDENT_CUSTODY_REVIEW",
        "completed_modules": COMPLETED, "outer_completed_modules": COMPLETED,
        "outer_object_modules": COMPLETED, "original_acceptance": None},
        "exact independently reviewed original-four custody bytes")
    need(policy["target_order"] == old["target_order"] == COMPLETED + FRESH and
         same(policy["runtime"], old["runtime"]) and same(policy["limits"], old["limits"]) and
         all(same(d["source_targets"][n], old["targets"][n]) and
             same(d["source_targets"][n], policy["targets"][n]) for n in COMPLETED) and
         set(d["source_targets"]) == set(COMPLETED), "four unchanged original source and audit bindings")
    need(sha(old_raw) == d["source_policy_sha256"] and
         len(d["text_pins"]) == 56 and len(d["binary_pins"]) == 5 and
         set(d["object_pins"]) == set(COMPLETED), "fixed original policy and56+5 selection")
    t = d["transport"]
    fields(t, {"source_commit": cfg["transport_source_commit"], "run_id": cfg["transport_run_id"],
        "job_id": cfg["transport_job_id"], "run_attempt": 1, "status": "completed",
        "conclusion": "success", "artifact_id": cfg["artifact_id"],
        "artifact_name": cfg["artifact_name"], "artifact_bytes": cfg["artifact_bytes"],
        "artifact_sha256": cfg["artifact_sha256"], "artifact_expired": False},
        "exact original-four compact carrier")
    fields(d["original_native"], {"source_commit": cfg["original_source_commit"],
        "run_id": cfg["original_run_id"], "execution_run_id": str(cfg["original_run_id"]),
        "job_id": cfg["original_job_id"], "run_attempt": 1, "status": "completed",
        "conclusion": "failure", "global_status": "FAILED_INCOMPLETE"},
        "original failed whole gate with four successful contracts")
    need(cfg["completed_modules"] == COMPLETED and cfg["fresh_modules"] == FRESH and
         cfg["original_actions"] == 16 and cfg["original_mathematical_assertions"] == 10 and
         cfg["fresh_actions"] == 8 and cfg["fresh_mathematical_assertions"] == 6 and
         cfg["accepted_original_context"] == 334 and cfg["ready_context"] == 338 and
         cfg["complete_context"] == 340 and cfg["nested_archive_acquisitions"] == 0,
         "four reused and two fresh contracts with unchanged complete context")
    need(same(d["prior_three"]["transport"], d3["transport"]) and
         d["prior_three"]["origin"]["sha256"] == policy["reuse_three"]["descriptor_sha256"] and
         d["prior_three"]["installed"]["path"] == policy["reuse_three"]["descriptor_file"] and
         d["prior_three"]["installed"]["commit"] == d["original_native"]["source_commit"] and
         d["prior_three"]["opaque_member"] == "original_three/original.zip" and
         same(d["binary_pins"]["original_three/original.zip"],
              {"bytes": d3["transport"]["artifact_bytes"], "sha256": d3["transport"]["artifact_sha256"]}),
         "exact prior-three origin, installed descriptor and opaque carrier")
    need(same(d["accepted331"], d3["accepted331"]) and
         all(same(d["accepted334"][k], v) for k, v in d3["accepted334"].items()),
         "whole original334 authority retained")
    return d


def validate_texts(texts, descriptor):
    need(set(texts) == set(descriptor["text_pins"]) and len(texts) == 56,
         "exact56 original-four texts")
    for path, pin in descriptor["text_pins"].items():
        raw = texts[path]
        need(isinstance(raw, bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"], "exact original-four text: " + path)


def validate_original_contract(name, texts, records, descriptor, policy, audit_axioms):
    need(name in COMPLETED, "only the four original completed modules")
    index = COMPLETED.index(name)
    short = name.rsplit(".", 1)[1]
    node = "targets/" + str(index).zfill(2) + "_" + short
    b = descriptor["source_targets"][name]
    need(same(b, policy["targets"][name]), "current selection preserves each original target")
    route = {"carrier_members": [], "receipt_member": node + "/execution.json",
        "target_member": node + "/target-0.json", "import_audit_member": node + "/AuditTarget0.lean",
        "source_member": "payload/" + b["source"], "audit_member": "audits/" + short + ".lean",
        "object_member": "payload/" + b["object"]}
    need(same(descriptor["contract_locations"][name], route), "exact outer original materialization")
    leaf = records["execution.json"]["targets"][name]
    local = records[route["receipt_member"]]
    target = records[route["target_member"]]
    origin = descriptor["original_contract_origins"][name]
    obj = descriptor["object_pins"][name]
    need(same(leaf, descriptor["original_global_bindings"][name]) and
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
        "run_id": descriptor["original_native"]["execution_run_id"],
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

def validate_original_context(texts, records, descriptor, policy, old_policy, prior_descriptor, original334):
    need(sha(texts["policy.json"]) == descriptor["source_policy_sha256"] and
         same(records["policy.json"], old_policy), "entire original failed-run policy")
    g = records["execution.json"]
    without_targets = {k: v for k, v in g.items() if k != "targets"}
    need(same(without_targets, descriptor["original_global_fields"]) and
         same(g["targets"], descriptor["original_global_bindings"]), "whole original global fields and leaves")
    old = descriptor["original_native"]
    finite8 = prior_descriptor["accepted331"]["original_eight_bindings"]
    three = prior_descriptor["accepted334"]["original_three_bindings"]
    origins = {name: binding["original_origin"] for name, binding in finite8.items()}
    origins.update(prior_descriptor["original_contract_origins"])
    fields(g, {"schema": "p196.b-finite6-isolated-execution.v1", "status": "FAILED_INCOMPLETE",
        "source_commit": old["source_commit"], "run_id": old["execution_run_id"], "run_attempt": 1,
        "policy_sha256": descriptor["source_policy_sha256"], "target_order": COMPLETED + FRESH,
        "completed_targets": COMPLETED, "completed_full_type_audits": COMPLETED,
        "fresh_native_modules": COMPLETED, "reused_native_modules": [],
        "reused_input_native_modules": list(finite8) + list(three),
        "active_target": FRESH[0], "accepted_inputs": 334,
        "original_completed_actions_reused": 44, "original_finite8_actions_reused": 32,
        "original_b_finite3_actions_reused": 12, "original_b_finite3_actions_repeated": 0,
        "original_actions_repeated": 0, "reused_contract_origins": origins,
        "reused_mixed_phase_origins": {}, "accepted_dependency_compilation": False,
        "accepted_dependency_replay": False, "canonical_full_gate_pass": False,
        "native_ledger_entries_created": False, "p196_status": "UNDECIDED",
        "stage1_target_objects_restored": 0, "preserved_stage1": old_policy["retained_stage1"],
        "preserved_finite8": old_policy["retained_finite8"],
        "preserved_b_finite3": old_policy["retained_b_finite3"],
        "accepted_provenance_counts": old_policy["expected_provenance_counts"],
        "utility_sha256": old_policy["utility_sha256"]}, "original incomplete whole gate and prior authority")
    need(set(g["targets"]) == set(COMPLETED) and isinstance(g["run_id"], str) and
         "acceptance.json" not in texts and descriptor["original_acceptance"] is None,
         "four successes are not whole-six acceptance")
    fields(records["intake.json"], {"schema": "p196.b-finite6-original-intake.v1",
        "status": "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN", "source_commit": old["source_commit"],
        "policy_sha256": descriptor["source_policy_sha256"], "accepted_inputs": 334,
        "accepted_provenance_counts": old_policy["expected_provenance_counts"],
        "parsed_closure_count": 340, "fresh_source_targets": 6, "fresh_actions": 24,
        "fresh_full_type_assertions": 16, "full_type_assertions": 16,
        "new_mathematical_modules": 6, "new_definition_support_modules": 0,
        "definition_signature_checks": 0, "accepted_objects_replayed": False,
        "accepted_sources_recompiled": False, "Lean_invocations": 0, "ledger_writes": False,
        "traces_created": False, "new_proof_acceptance_claimed": False,
        "canonical_full_gate_pass": False, "p196_status": "UNDECIDED",
        "original_finite8_actions_reused": 32, "original_b_finite3_actions_reused": 12,
        "original_finite8_actions_repeated": 0, "original_b_finite3_actions_repeated": 0,
        "preserved_stage1": old_policy["retained_stage1"], "preserved_finite8": old_policy["retained_finite8"],
        "preserved_b_finite3": old_policy["retained_b_finite3"],
        "source_inventory": old_policy["source_inventory"]}, "original334 intake and original six-target plan")
    runtime = records["runtime.json"]
    fields(runtime, {"status": "passed", "checker_build_required": True,
        "compiler": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
        "checker": "/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker/.lake/build/bin/lean4checker",
        "compiler_sha256": policy["runtime"]["compiler_sha256"],
        "checker_sha256": policy["runtime"]["checker_sha256"]}, "actual original runtime writer fields")
    bootstrap = runtime["checker_bootstrap"]
    fields(bootstrap, {"name": "official-checker-bootstrap", "status": "passed", "exit_code": 0,
        "wall_timeout": False, "command": ["elan", "run", policy["runtime"]["toolchain"], "lake", "build", "lean4checker"],
        "cwd": "/home/runner/work/p196-algorithm/p196-algorithm/lean/.lake/lean4checker",
        "cpu_limit_seconds": 1200, "wall_limit_seconds": 600,
        "address_space_limit_bytes": 8589934592, "LEAN_NUM_THREADS": "1", "LEAN_PATH": None},
        "original official checker bootstrap, not an added proof action")
    need(len(bootstrap["cpu_affinity"]) == 1, "original bootstrap one CPU")
    restored = records["original_three/restoration.json"]
    pin = descriptor["current_restoration_records"]["original_three"]
    need(same(restored, pin["fields"]) and sha(texts[pin["member"]]) == pin["sha256"] and
         g["original_three_restoration_sha256"] == pin["sha256"], "whole current original-run three restoration")
    fields(restored, {"source_commit": old["source_commit"], "run_id": old["execution_run_id"],
        "run_attempt": 1, "policy_sha256": descriptor["source_policy_sha256"],
        "descriptor_sha256": policy["reuse_three"]["descriptor_sha256"],
        "accepted_inputs": 334, "fresh_modules": COMPLETED + FRESH, "fresh_actions": 24,
        "fresh_mathematical_assertions": 16, "complete_context": 340,
        "original_actions_reused": 12, "original_actions_repeated": 0,
        "historical_current_restoration_records": prior_descriptor["current_restoration_records"],
        "historical_child_plans_retained": True, "origins": prior_descriptor["original_contract_origins"],
        "new_acceptance_claimed": False, "Lean_invocations": 0, "ledger_writes": 0},
        "original G plan is retained as history")
    origin = records["accepted_input_origin_receipt.json"]
    need(same(origin, descriptor["current_origin_receipt"]["fields"]) and
         sha(texts["accepted_input_origin_receipt.json"]) == descriptor["current_origin_receipt"]["sha256"],
         "whole original334 provenance receipt")
    fields(origin, {"status": "EXACT334_ORIGINAL_BINDINGS_REUSED",
        "original_finite8_bindings": finite8, "original_b_finite3_bindings": three,
        "original_three_origins": prior_descriptor["original_contract_origins"],
        "original_three_restoration_sha256": pin["sha256"],
        "original323_sha256": descriptor["accepted331"]["original323"]["sha256"],
        "new_compilations": 0, "new_replays": 0, "ledger_writes": False, "traces_created": False},
        "all original eleven input contracts preserve their full origins")
    for key, group in (("original314_selected", "original314"), ("completed36_selected", "completed36"),
                       ("external_selected", "fullhigh"), ("original_finite8_selected", "finite8"),
                       ("original_b_finite3_selected", "original_b_finite3")):
        need(origin[key] == old_policy["input_modules"][group] == policy["input_modules"][group],
             "unchanged original selected input group")
    graph = records["parsed_imports.json"]
    expected_graph = {n: b["imports"] for n, b in original334.items()}
    expected_graph.update({n: old_policy["targets"][n]["imports"] for n in COMPLETED + FRESH})
    need(len(original334) == 334 and len(graph) == 340 and same(graph, expected_graph),
         "original complete340 import graph and unchanged334 dictionary")
    map_raw = (json.dumps(original334, indent=2, sort_keys=True) + "\n").encode()
    need(len(map_raw) == descriptor["accepted334"]["derived_map_pin"]["bytes"] and
         sha(map_raw) == descriptor["accepted334"]["derived_map_pin"]["sha256"],
         "explicit exact raw323 plus eight plus three dictionary reconstruction")
    failed = descriptor["failed_boundary"]
    need(failed["module"] == FRESH[0] and failed["global_index"] == 4 and
         failed["phase"] == "strict-build-0" and failed["unattempted"] == FRESH[1] and
         failed["failed_object_selected"] is False and failed["whole_gate_acceptance"] is False and
         texts[failed["diagnostic_member"]] == b"INTERNAL PANIC: out of memory\n",
         "exact failed fifth diagnostic without acceptance or sixth execution")


def original_failed_metadata(meta, descriptor):
    n = descriptor["original_native"]
    fields(meta["artifact"], {"id": n["artifact_id"],
        "name": "direct196-b-finite6-stage-isolated-" + str(n["run_id"]) + "-1",
        "size_in_bytes": n["artifact_bytes"], "digest": "sha256:" + n["artifact_sha256"],
        "expired": False}, "original failed native artifact identity")
    fields(meta["artifact"]["workflow_run"], {"id": n["run_id"], "head_sha": n["source_commit"]},
           "original artifact producer")
    fields(meta["run"], {"id": n["run_id"], "head_sha": n["source_commit"], "run_attempt": 1,
        "status": "completed", "conclusion": "failure"}, "original failed native run")
    fields(meta["job"], {"id": n["job_id"], "run_id": n["run_id"],
        "status": "completed", "conclusion": "failure"}, "original failed native job")


def validate_context_api(records, descriptors, transport_api_metadata):
    for context, prior in descriptors.items():
        transport_api_metadata({key: records["original_" + context + "/" + key + ".current.json"]
                                for key in ("artifact", "run", "job")}, prior)


def validate_all(root, out, common, policy, descriptor, utility):
    previous = previous_helper(root, common, policy)
    d3 = previous.load_descriptor(root, common, policy)
    old_raw, old = original_policy(root, common, policy)
    result = previous.validate_all(root, out, common, policy, d3, utility)
    finite8, finite_locations, three, three_locations, accepted323, original334 = result
    cache, outer = out / CACHE, out / CACHE / "original"
    texts = {}
    for path in descriptor["text_pins"]:
        source = outer / path
        need(source.is_file() and not source.is_symlink(), "original-four text file")
        texts[path] = source.read_bytes()
    validate_texts(texts, descriptor)
    records = {path: json.loads(raw) for path, raw in texts.items() if path.endswith(".json")}
    validate_original_context(texts, records, descriptor, policy, old, d3, original334)
    for name in COMPLETED:
        validate_original_contract(name, texts, records, descriptor, policy, utility.audit_axioms)
    historical_common, historical, eight, one, two, d8, d1, d2, substrate = previous.historical_helpers(
        root, common, policy)
    validate_context_api(records, {"three": d3, "two": d2, "one": d1, "eight": d8},
                         substrate.transport_api_metadata)
    for path, pin in descriptor["binary_pins"].items():
        source = outer / path
        need(source.is_file() and not source.is_symlink() and
             source.stat().st_size == pin["bytes"] <= 16 * 1048576 and
             common.digest(source) == pin["sha256"], "exact original-four binary member")
    original_failed_metadata({key: common.jread(outer / (key + ".original.json"))
                              for key in ("artifact", "run", "job")}, descriptor)
    substrate.transport_api_metadata({key: common.jread(cache / (key + ".current.json"))
                                      for key in ("artifact", "run", "job")}, descriptor)
    need(same(common.jread(outer / "receipt.json"), descriptor["original_transport_receipt"]) and
         common.digest(outer / "receipt.json") == descriptor["receipt_writer"]["sha256"],
         "whole original stdout receipt and exact source-writer materialization")
    actual = set()
    for path in outer.rglob("*"):
        need(not path.is_symlink(), "no original-four cache symlink")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
    need(actual == substrate.expected_archive_files(archive_view(descriptor)),
         "complete original-four compact inventory")
    archive = cache / "original.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == descriptor["transport"]["artifact_bytes"] <= 2 * 1048576 and
         common.digest(archive) == descriptor["transport"]["artifact_sha256"],
         "whole exact original-four compact archive")
    return result, texts, records

def restoration_fields(policy, descriptor):
    return {"schema": "p196.b-finite6.original-four-restoration.v1",
        "status": "ORIGINAL_FOUR_CONTRACTS_AUTHENTICATED_NO_LEAN",
        "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": 1,
        "policy_sha256": os.environ["PINS_SHA256"],
        "descriptor_sha256": policy["resume_four"]["descriptor_sha256"],
        "completed_modules": COMPLETED, "original_actions_reused": 16, "original_actions_repeated": 0,
        "original_mathematical_modules": 4, "original_mathematical_assertions": 10,
        "prior_original_input_actions_reused": 44, "prior_original_input_actions_repeated": 0,
        "accepted_inputs": 334, "ready_context_after_install": 338, "complete_context": 340,
        "fresh_modules": FRESH, "fresh_actions": 8, "fresh_mathematical_assertions": 6,
        "definition_theorem_credit": 0, "origins": descriptor["original_contract_origins"],
        "original_global_status": "FAILED_INCOMPLETE",
        "historical_original_g_three_restoration": descriptor["current_restoration_records"],
        "current_child_plan": {"interpretation": "RETAINED_LEGACY_G_PLAN_NOT_CURRENT_FRESH_CREDIT",
            "fresh_modules": policy["target_order"], "fresh_actions": 24,
            "fresh_mathematical_assertions": 16, "accepted_inputs": 334, "complete_context": 340},
        "historical_child_plans_retained": True, "new_acceptance_claimed": False,
        "Lean_invocations": 0, "ledger_writes": 0, "nested_archive_acquisitions": 0}


def validate_restored(root, out, common, policy, descriptor, utility):
    result, texts, records = validate_all(root, out, common, policy, descriptor, utility)
    previous = previous_helper(root, common, policy)
    d3 = previous.load_descriptor(root, common, policy)
    need(same(common.jread(out / previous.CACHE / "restoration.json"),
              previous.restoration_fields(policy, d3)),
         "current child restoration keeps actual current identity and explicit legacy plan")
    need(same(common.jread(out / CACHE / "restoration.json"), restoration_fields(policy, descriptor)),
         "current outer restoration owns only two fresh targets")
    return result, texts, records


def acquire_originals(root, out, common, policy, descriptor, reader, utility):
    common.verify(root, out, root / CONTROL / "policy.json", policy)
    need(not (out / "payload").exists() and not (out / "execution.json").exists() and
         not (out / "acceptance.json").exists(), "all fifteen original contracts precede any payload copy")
    previous = previous_helper(root, common, policy)
    d3 = previous.load_descriptor(root, common, policy)
    historical_common, historical, eight, one, two, d8, d1, d2, substrate = previous.historical_helpers(
        root, common, policy)
    cache_names = (CACHE, previous.CACHE, two.CACHE, one.CACHE, eight.CACHE)
    need(all(not (out / name).exists() and not (out / name).is_symlink() for name in cache_names),
         "fresh outer four and all nested caches before requests")
    cache = out / CACHE
    cache.mkdir()
    previous.fetch_current_metadata(cache, descriptor, reader, substrate, policy["repository"])
    t = descriptor["transport"]
    raw = reader.get("https://api.github.com/repos/" + policy["repository"] +
                     "/actions/artifacts/" + str(t["artifact_id"]) + "/zip")
    need(len(raw) == t["artifact_bytes"] <= 2 * 1048576 and sha(raw) == t["artifact_sha256"],
         "one exact bounded original-four archive acquisition")
    with (cache / "original.zip").open("xb") as stream:
        stream.write(raw)
    (cache / "original.zip").chmod(0o444)
    del raw
    substrate.unpack(cache / "original.zip", cache / "original", archive_view(descriptor))
    previous.seed_nested(out, cache / "original/original_three/original.zip", previous.CACHE, d3,
                         common, policy, reader, substrate)
    previous.seed_nested(out, out / previous.CACHE / "original/original_two/original.zip", two.CACHE, d2,
                         common, policy, reader, substrate)
    previous.seed_nested(out, out / two.CACHE / "original/original_one/original.zip", one.CACHE, d1,
                         common, policy, reader, substrate)
    previous.seed_nested(out, out / one.CACHE / "original/original_eight/original.zip", eight.CACHE, d8,
                         common, policy, reader, substrate)
    substrate.unpack(out / eight.CACHE / "original/original_four/original.zip",
                     out / eight.CACHE / "prior_four", d8["prior_four"])
    result, texts, records = validate_all(root, out, common, policy, descriptor, utility)
    common.atomic(out / previous.CACHE / "restoration.json", previous.restoration_fields(policy, d3))
    common.atomic(cache / "restoration.json", restoration_fields(policy, descriptor))
    return result


def local_members(name):
    index = COMPLETED.index(name)
    node = "targets/" + str(index).zfill(2) + "_" + name.rsplit(".", 1)[1]
    return node, [node + "/" + name for name in
                 ["execution.json", "target-0.json", "AuditTarget0.lean"] +
                 [action + ".log" for action in ACTION_NAMES]]


def validate_installed(root, out, common, policy, descriptor, utility):
    result, texts, records = validate_restored(root, out, common, policy, descriptor, utility)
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
    result, texts, records = validate_restored(root, out, common, policy, descriptor, utility)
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
    need(len(expected) == 334 and actual == expected, "exact334 object inventory before original-four copies")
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
             "all four current sources and full audits match originals before copying")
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
    need(len(accepted) + len(completed) == 338, "all four originals are ready before fresh execution")
    return completed, dict(records["execution.json"]["targets"])


def fixed_inputs(out):
    result = {}
    folder = out / CACHE
    need(folder.is_dir() and not folder.is_symlink(), "complete original-four cache")
    for path in folder.rglob("*"):
        need(not path.is_symlink(), "no mutable original-four cache symlink")
        if path.is_file():
            result[path] = sha(path.read_bytes())
    return result
