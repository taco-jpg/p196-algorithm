"""Bounded read-only qualification of one original local four-gate F894 provider.
This module never executes a compiler, checker, network client, or object decoder.
It returns exact existing cache descriptors; the caller must hash their raw bytes.
Original124 driver validation remains the caller's unchanged prerequisite.
"""
import copy
import json
import re
from decimal import Decimal
from pathlib import Path

PACKET_PIN = {
  "bytes": 23107,
  "sha256": "6c07fb3e1f9a7e89ee2afb2013cc70adab76f30f3b762da0b2798c966f72ffb6",
  "git_blob": "5f439e4491d319fa2e81a9bf07cab6efec0fee32"
}
INTAKE_PIN = {
  "bytes": 6504,
  "sha256": "747c0fa81a0a0a60fdcdcfe45870c6715b17c86430617e2233c1e0c1de606aab",
  "git_blob": "11a5201cea9db364b21630efeef39e9b6f391a7d"
}
MODULE = "P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"
SOURCE = "f894740007f227d4f45507d8b9ca9620a8dc8d90"
CACHE = "/workspace/scratch/5c8c105226cc/fresh_restore/local_verified_f894"
INTAKE_ROOT = "/workspace/scratch/5c8c105226cc/f894_consumers_intake"
EXPECTED_PATHS = [
  "input/f894_original/COMPLETION.json",
  "input/f894_original/logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.log",
  "input/f894_original/logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_default_same_object_replay.log",
  "input/f894_original/logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_full_literal_audit.log",
  "input/f894_original/logs/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_imported_axiom_audit.log",
  "input/f894_original/original_pure/PREPARATION.json",
  "input/f894_original/original_pure/PREPARATION_TESTS.log",
  "input/f894_original/queries/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.json",
  "input/f894_original/queries/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_full_literal_audit.json",
  "input/f894_original/queries/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_imported_axiom_audit.json",
  "input/f894_original/resources/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_compile.json",
  "input/f894_original/resources/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_default_same_object_replay.json",
  "input/f894_original/resources/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_full_literal_audit.json",
  "input/f894_original/resources/01_P196.Direct196Overflow.BFiveNineTenFifteenFourSixth_imported_axiom_audit.json",
  "input/f894_original/source/P196/Direct196Overflow/BFiveNineTenFifteenFourSixth.lean.txt",
  "input/f894_original/source/audits/BFiveNineTenFifteenFourSixthFullAudit.lean.txt",
  "input/f894_original/source/audits/BFiveNineTenFifteenFourSixthImportedAxioms.lean.txt",
  "input/f894_original/source_consumption.json",
  "input/f894_original/LEAN_VERIFICATION.json",
  "input/f894_original/ROOT_ORIGINAL_SESSION.json",
  "input/f894_original/export.json",
  "input/f894_original/PROVIDER.json",
  "input/f894_original/ACCEPTANCE.json",
  "input/f894_original/OBJECT_CUSTODY.json",
  "input/f894_original/OBJECT_PACKET.json",
  "input/f894_original/LOCAL_COPY_RECEIPT.json",
  "input/f894_original/LOCAL_COPY_PACKET.json",
  "targets/646137/ORIGINAL_PLAN.json",
  "targets/646137/EFFECTIVE_125_PLAN.json",
  "targets/646137/JOIN.json",
  "targets/646137/SOURCE.lean.txt",
  "targets/646137/FULL.lean.txt",
  "targets/646137/IMPORTED.lean.txt",
  "targets/41e334/ORIGINAL_PLAN.json",
  "targets/41e334/EFFECTIVE_125_PLAN.json",
  "targets/41e334/JOIN.json",
  "targets/41e334/SOURCE.lean.txt",
  "targets/41e334/FULL.lean.txt",
  "targets/41e334/IMPORTED.lean.txt",
  "input/old124/PLAN.json",
  "source_peer/646137/PACKET.json",
  "source_peer/646137/REPORT.json",
  "source_peer/41e334/PACKET.json",
  "source_peer/41e334/INPUT_INDEX.json",
  "source_peer/41e334/REPORT.json",
  "CHECK_INTAKE.py",
  "ACTUAL_JOIN_CHECKS.json",
  "ACTUAL_CALL.json",
  "INTAKE.disabled.json",
  "MATERIALIZATION_SPEC.json",
  "MATERIALIZATION_INITIAL_ERROR.json",
  "README.md"
]
STAGES = [
  "compile",
  "default_replay",
  "imported_axiom_audit",
  "full_literal_audit"
]
QUERY_COUNTS = [
  0,
  0,
  2,
  2
]
LIMITS = {
  "memory_bytes": 8589934592,
  "cpu_seconds": 600,
  "wall_seconds": 600,
  "stack_bytes": 67108864,
  "output_file_bytes": 67108864,
  "tooling_file_bytes": 536870912,
  "cpu_count": 1
}
ALLOWED_AXIOMS = [
  "propext",
  "Classical.choice",
  "Quot.sound"
]

def _core(value):
    return {k: value[k] for k in ("bytes", "sha256", "git_blob")}


def _load_metadata(I, need, pin, exact, safe, read):
    I = Path(I)
    need(I.is_absolute() and str(I) == INTAKE_ROOT and I.resolve() == I,
         "Unselected or symlink intake root")
    packet_path = safe(I, "path_map.json")
    exact(packet_path, PACKET_PIN)
    packet_raw = packet_path.read_bytes()
    need(pin(packet_raw) == PACKET_PIN, "Intake packet changed during read")
    packet = read(packet_path)
    need(packet == json.loads(packet_raw), "Intake packet JSON changed during read")
    need(packet["schema"] == "p196.root972.two-f894-consumer-intake-packet.v1" and
         packet["status"] == "DISABLED_INTAKE_ACTUAL384_METADATA_CUSTODY_CHECKS_PASS_NATIVE_NOT_ENTERED" and
         packet["root"] == str(I) and packet["native_actions"] == 0 and
         packet["source_entries"] == 0 and packet["provider_replays"] == 0 and
         packet["canonical_pool_admission"] is False,
         "Wrong disabled intake packet")
    paths = [r["path"] for r in packet["files"]]
    need(paths == EXPECTED_PATHS and len(paths) == len(set(paths)) == 52 and
         len({r["git_blob"] for r in packet["files"]}) == 49,
         "Missing, repeated or unselected metadata")
    raw = {}
    for row in packet["files"]:
        need(row["physical"] is True and row["whole_readback"] is True,
             "Unpreserved intake metadata")
        path = safe(I, row["path"])
        exact(path, _core(row))
        data = path.read_bytes()
        need(pin(data) == _core(row), "Metadata changed during read")
        raw[row["path"]] = data
    need(pin(raw["INTAKE.disabled.json"]) == INTAKE_PIN,
         "Changed exact disabled intake")
    value = json.loads(raw["INTAKE.disabled.json"])
    need(value["enabled"] is False and value["invocation_owner"] == "/root" and
         value["source_entries"] == value["original_native_action_repetition"] == 0 and
         value["canonical_pool_admission"] is False and
         (value["original_provider_count"], value["local_verified_provider_count"],
          value["effective_provider_count"]) == (124, 1, 125),
         "Intake authorization or provider scope changed")
    return packet, value, raw


def _unchanged_original124(original_providers, original_plan, baseline, need):
    need(isinstance(original_providers, dict) and isinstance(original_plan, dict),
         "Original provider normalization missing")
    fixed = baseline["providers"]
    need(len(fixed) == len(original_providers) == 124 and
         original_plan["providers"] == fixed and
         set(original_providers) == set(fixed) and
         MODULE not in original_providers,
         "Original124 membership changed")
    for module, expected in fixed.items():
        row = original_providers[module]
        need(row["module"] == module and row["selected_record"] == expected and
             row["imports"] == expected["imports"] and
             _core(row["raw_source"]) == _core(expected["source"]) and
             _core(row["raw_object"]) == _core(expected["object"]) and
             isinstance(row["original_authority"], dict) and row["original_authority"],
             "Original124 normalized row changed: " + module)
    return fixed

def _json(raw, path):
    return json.loads(raw[path])


def _member_path(path):
    return "input/f894_original/" + path + (".txt" if path.endswith(".lean") else "")


def _verify_original_four_gates(raw, need, pin):
    prefix = "input/f894_original/"
    F = _json(raw, prefix + "PROVIDER.json")
    A = _json(raw, prefix + "ACCEPTANCE.json")
    E = _json(raw, prefix + "export.json")
    R = _json(raw, prefix + "LEAN_VERIFICATION.json")
    C = _json(raw, prefix + "COMPLETION.json")
    entry = _json(raw, prefix + "source_consumption.json")
    session = _json(raw, prefix + "ROOT_ORIGINAL_SESSION.json")
    need(F["module"] == A["module"] == C["module"] == entry["module"] == MODULE and
         F["source"]["git_blob"] == A["source"]["git_blob"] ==
         C["source"] == entry["source"] == session["source"] == SOURCE and
         F["status"] == "LOCAL_FOUR_GATE_VERIFIED" and
         A["status"] == "LEAN_VERIFIED_LOCAL_FOUR_GATES",
         "Wrong local verified component")
    need(F["authority"]["original_acceptance_record"] == A and
         F["authority"]["component_acceptance"] == pin(raw[prefix + "ACCEPTANCE.json"]) and
         F["authority"]["canonical_pool_admission"] is False and
         A["canonical_pool_admission"] is False and
         F["authority"]["current1073_registry_modified"] is False and
         A["current1073_registry_modified"] is False,
         "Original local authority or canonical qualification changed")
    need(E["schema"] == "p196-root972-f894-complete-original-text-export-v1" and
         E["status"] == "ORIGINAL_FOUR_GATE_PASS" and
         E["source"] == SOURCE and E["session"] == 61243 and
         E["no_reconstruction"] is True and len(E["files"]) == 20 and
         len({r["path"] for r in E["files"]}) == 20,
         "Incomplete original twenty-member export")
    for row in E["files"]:
        path = _member_path(row["path"])
        need(path in raw and pin(raw[path]) == _core(row),
             "Original export member missing or changed")
    for key, filename in (
        ("original_text_export", "export.json"),
        ("outcome", "LEAN_VERIFICATION.json"),
        ("completion", "COMPLETION.json"),
        ("source_entry", "source_consumption.json"),
        ("original_session", "ROOT_ORIGINAL_SESSION.json"),
        ("object_custody", "OBJECT_PACKET.json"),
    ):
        need(A[key] == pin(raw[prefix + filename]), "Acceptance evidence pin differs: " + key)
    need(E["outcome"] == C["result"] == A["outcome"] and
         E["source_entry"] == C["source_consumption"] == A["source_entry"] ==
         R["source_consumption"]["pin"] and
         entry["automatic_reentry_allowed"] is False and
         session["session_id"] == 61243 and
         session["original_invocation_return"]["session_id"] == 61243 and
         session["original_completion_return"]["exit_code"] == 0 and
         session["outcome"] == A["outcome"] and
         session["status"] == "PASS_LOCAL_ALL_FOUR_GATES",
         "Original entry, session and completion do not join")
    need(R["status"] == C["status"] == "PASS_LOCAL_ALL_FOUR_GATES" and
         C["accepted"] is True and C["actual_stages"] == C["started_stages"] == 4 and
         C["not_run_stages"] == R["not_run_required_stages"] == [] and
         C["provider_executions"] == 0 and
         R["accepted_modules"] == R["component_verified_prefix"] == [MODULE] and
         R["target_order"] == [MODULE] and
         R["canonical_pool_admission"] is False and
         R["private_task_or_github_actions_identity_claimed"] is False and
         R["runtime_inputs_unchanged"] is True and
         R["final_input_integrity_errors"] == R["local_final_integrity_errors"] == [],
         "Original four-gate result is not accepted with intact inputs")
    need(R["accepted_provider_replays_started"] ==
         R["accepted_provider_stage_reruns_started"] ==
         R["accepted_source_recompilations_started"] ==
         R["provider_reconstruction_attempts"] == 0 and
         R["controlled_subprocesses_started"] ==
         R["p196_verification_subprocesses_started"] == 4 and
         R["runtime_inputs"] == 1497 and
         R["limits"] == LIMITS and R["runner_budget_seconds"] == 750 and
         R["finalization_reserve_seconds"] == 30 and
         R["current_runner_charge_ns"] <= 750 * 10**9,
         "Original execution/resource envelope differs")
    need(len(R["modules"]) == len(R["generated_objects_preserved"]) == 1 and
         len(R["stages"]) == len(A["ordered_original_stages"]) == 4 and
         [s["kind"] for s in R["stages"]] == STAGES and
         A["original_query_counts"] == QUERY_COUNTS and
         F["authority"]["ordered_original_stages"] == A["ordered_original_stages"] and
         F["authority"]["allowed_axioms"] == A["allowed_axioms"] == ALLOWED_AXIOMS,
         "Original stage/audit scope differs")
    component = R["modules"][0]
    saved = R["generated_objects_preserved"][0]
    compiled = component["compiled_object"]
    need(component["accepted"] is True and component["module"] == MODULE and
         component["status"] == "PASS_COMPILE_DEFAULT_REPLAY_IMPORTED_AXIOMS_FULL_LITERAL_AUDIT" and
         component["source_query_count"] == component["source_query_outputs"] == 0 and
         component["full_audit_query_count"] == component["audit_query_outputs"] ==
         component["full_literal_declarations"] ==
         component["imported_axiom_query_count"] == component["imported_axiom_query_outputs"] == 2 and
         saved["module"] == MODULE and saved["component_accepted"] is True and
         {"bytes": saved["bytes"], "sha256": saved["sha256"],
          "git_blob": saved["logical_git_blob"]} == F["object"] == A["object"] and
         compiled == {k: saved[k] for k in ("bytes", "sha256", "permissions")},
         "Compiled, preserved and admitted local object identities differ")
    source_relative = MODULE.replace(".", "/") + ".lean"
    source_member = prefix + "source/" + source_relative + ".txt"
    need(pin(raw[source_member]) == F["source"] == A["source"] and
         pin(raw[prefix + "source/audits/BFiveNineTenFifteenFourSixthFullAudit.lean.txt"]) ==
         F["audit"] == A["predicate_audit"] and
         pin(raw[prefix + "source/audits/BFiveNineTenFifteenFourSixthImportedAxioms.lean.txt"]) ==
         F["imported_audit"] == A["imported_audit"],
         "Original source and audit raw identities differ")
    need(F["imports"] == A["imports"] ==
         ["Lean", "P196.Direct196Overflow.BTenEighteenZeroNineReturn"] and
         F["theorem_endpoints"] == A["theorem_endpoints"] and
         len(F["theorem_endpoints"]) == 2 and F["definition_endpoints"] == [] and
         F["predicate_bodies"] == 0 and F["full_theorem_count"] == 2,
         "Original public endpoint inventory changed")
    original_object = F["object_transport"]["observed_original_path"]
    original_source = F["observed_original_source_path"]
    expected_source_fp = {"bytes": F["source"]["bytes"], "sha256": F["source"]["sha256"],
                          "permissions": 0o444}
    need(R["stages"][0]["command"][-2] == original_object and
         R["stages"][0]["command"][-1] == source_relative and
         R["stages"][1]["command"][-1] == MODULE and
         entry["entered_monotonic_ns"] <= R["stages"][0]["launch_monotonic_ns"],
         "Original source entry or compile/replay target differs")
    for index, (stage, authority) in enumerate(zip(R["stages"], A["ordered_original_stages"])):
        label = stage["label"]
        resource_path = prefix + "resources/" + label + ".json"
        log_path = prefix + stage["log"]["path"]
        need(pin(raw[resource_path]) == authority["original_resource"] and
             _json(raw, resource_path) == stage and
             pin(raw[log_path]) == authority["original_log"] and
             stage["log"]["bytes"] == len(raw[log_path]) and
             stage["log"]["sha256"] == pin(raw[log_path])["sha256"],
             "Original resource/log identity differs")
        need(stage["kind"] == authority["kind"] == STAGES[index] and
             stage["role"] == "leaf" and stage["started"] is True and
             stage["status"] == authority["status"] == "PASS" and
             stage["returncode"] == authority["returncode"] == 0 and
             stage["timed_out"] is False and
             stage["measured_cpu_overrun"] is False and
             stage["measured_wall_overrun"] is False and
             stage["output_limit_exceeded"] is False and
             stage["stage_elapsed_seconds"] == authority["stage_elapsed_seconds"] and
             0 <= stage["stage_elapsed_ns"] <= 600 * 10**9 and
             stage["protected_unchanged"] is authority["protected_unchanged"] is True and
             stage["protected_before"] == stage["protected_after"] and
             stage["protected_before"][original_source] == expected_source_fp,
             "Original stage failed or changed protected inputs")
        limits = stage["effective_limits"]
        need(all(limits[k] == v for k, v in LIMITS.items() if k != "wall_seconds") and
             0 < Decimal(limits["wall_seconds"]) <= Decimal(600) and
             stage["selected_cpu"] == R["selected_cpu"] and
             stage["environment"]["LEAN_NUM_THREADS"] == "1" and
             stage["environment"]["MAKEFLAGS"] == "-j1",
             "Original stage resource/CPU policy differs")
        if index:
            need(stage["protected_before"][original_object] ==
                 stage["protected_after"][original_object] == compiled,
                 "Later gate did not preserve the original compiled object")
        if index != 1:
            need("-j1" in stage["command"] and "-DwarningAsError=true" in stage["command"] and
                 "-DautoImplicit=false" in stage["command"] and "-DElab.async=false" in stage["command"],
                 "Original strict compiler arguments differ")
            query_path = prefix + "queries/" + label + ".json"
            query = _json(raw, query_path)
            need(pin(raw[query_path]) == authority["original_query"] and
                 query["status"] == stage["query_status"] == authority["query_status"] ==
                 "PASS_ALL_ORDERED_QUERIES" and
                 query["expected_output_count"] == len(query["events"]) ==
                 stage["query_outputs"] == authority["query_outputs"] == QUERY_COUNTS[index] and
                 query["raw_log_bytes"] == len(raw[log_path]) and
                 query["raw_log_sha256"] == pin(raw[log_path])["sha256"],
                 "Original query report does not bind actual log")
            text = raw[log_path].decode("utf-8")
            pattern = r"(?m)^'([A-Za-z0-9_.]+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$"
            matches = list(re.finditer(pattern, text))
            need(len(matches) == QUERY_COUNTS[index] and
                 re.sub(pattern, "", text).strip() == "",
                 "Unrecognized or additional original query output")
            names = [] if index == 0 else F["theorem_endpoints"]
            for name, event, match in zip(names, query["events"], matches):
                axioms = [x.strip() for x in match.group(2).split(",")]
                need(event["kind"] == "axioms" and event["name"] == match.group(1) == name and
                     event["start"] == match.start() and event["end"] == match.end() and
                     event["axioms"] == axioms == ALLOWED_AXIOMS,
                     "Original ordered axiom event differs")
        else:
            need(authority["original_query"] is None and
                 stage["query_status"] == "NOT_EVALUATED" and raw[log_path] == b"",
                 "Replay was relabeled as a query audit")
    return F, A, R


def _verify_original124_custody(R, fixed, need):
    restored = R["restored_accepted_objects"]
    need(len(restored) == 124 and
         {r["module"] for r in restored} == set(fixed),
         "Original F894 run did not retain exact124")
    for row in restored:
        accepted = fixed[row["module"]]
        need(row["source_git_blob"] == accepted["source"]["git_blob"] and
             row["object_git_blob"] == accepted["object"]["git_blob"] and
             row["bytes"] == accepted["object"]["bytes"] and
             row["sha256"] == accepted["object"]["sha256"] and
             row["permissions"] == 0o444 and
             row["source_identity"] == {
                 "bytes": accepted["source"]["bytes"],
                 "sha256": accepted["source"]["sha256"], "permissions": 0o444} and
             row["provider_compilation_or_replay"] is False,
             "Original F894 provider custody changed: " + row["module"])


def _verify_copy_and_custody(raw, intake, F, A, need, pin):
    prefix = "input/f894_original/"
    custody = _json(raw, prefix + "OBJECT_CUSTODY.json")
    packet = _json(raw, prefix + "OBJECT_PACKET.json")
    copied = _json(raw, prefix + "LOCAL_COPY_RECEIPT.json")
    copy_packet = _json(raw, prefix + "LOCAL_COPY_PACKET.json")
    need(F["authority"]["raw_object_custody"] == pin(raw[prefix + "OBJECT_CUSTODY.json"]) and
         custody["schema"] == "p196.fresh-f894.actual-object-custody.v1" and
         custody["status"] == "PASS_LOSSLESS_ORIGINAL_OBJECT_CUSTODY" and
         custody["module"] == MODULE and custody["source"] == SOURCE and
         custody["actual_original_session"] == 61243 and
         custody["actual_gate_statuses"] == ["PASS"] * 4 and
         custody["local_four_gate_verification"] is True and
         custody["same_object_equality"] is True and
         custody["compression_round_trip"] is True and
         custody["raw"] == F["object"] and
         custody["same_original_work_path"] == F["object_transport"]["observed_original_path"] and
         custody["canonical_pool_admission"] is False,
         "Original object custody does not bind the same four-gate object")
    kind = "LOGICAL_GIT_ID_OF_ORIGINAL_BYTES_NOT_A_CLAIM_OF_RAW_GIT_PUBLICATION"
    need(custody["raw_git_id_kind"] == packet["raw_git_id_kind"] == kind and
         F["object_transport"]["raw_blob_physical"] is False and
         F["object_transport"]["raw_git_blob"] == F["object"]["git_blob"] and
         F["object_transport"]["lossless_carrier"] == custody["carrier"],
         "Logical raw object identity or carrier qualification changed")
    for key, expected in (("original_outcome", A["outcome"]),
                          ("original_completion", A["completion"]),
                          ("original_source_entry", A["source_entry"])):
        need(custody[key] == packet[key] == expected,
             "Object custody evidence join differs: " + key)
    members = {r["path"]: r["pin"] for r in packet["files"]}
    need(len(members) == len(packet["files"]) == packet["count"] == 4 and
         members["RAW_OBJECT_CUSTODY.json"] == pin(raw[prefix + "OBJECT_CUSTODY.json"]) and
         members["TARGET_OBJECT.zlib.base64.json"] == custody["carrier"] and
         packet["schema"] == "p196.f894.original-object-custody-packet.v1" and
         packet["status"] == "COMPLETE_PHYSICAL_WHOLE_READBACK_LOSSLESS_CUSTODY" and
         packet["original_native_session"] == 61243 and
         packet["selected_source"] == SOURCE and
         packet["raw_original_object"] == F["object"] and
         packet["actual_local_four_gates"] == "PASS" and
         packet["canonical_pool_admission"] is False and
         packet["exporter_native_actions"] == packet["provider_object_reads"] ==
         packet["provider_builds"] == packet["provider_replays"] == 0,
         "Original object packet relation changed")
    need(copied["schema"] == "p196.f894.actual-local-provider-copy.v1" and
         copied["status"] == "PASS_COPY_ONLY_LOCAL_FOUR_GATE_PROVIDER_REUSE_READY" and
         copied["module"] == MODULE and
         copied["provider_row"] == intake["whole_local_provider"] ==
         pin(raw[prefix + "PROVIDER.json"]) and
         copied["component_authority"] == intake["original_acceptance"] ==
         pin(raw[prefix + "ACCEPTANCE.json"]) and
         copied["original_stage_reexecution"] == copied["native_actions"] ==
         copied["provider_builds"] == copied["provider_replays"] == 0 and
         copied["canonical_pool_admission"] is False and
         copied["historical124_cache_modified"] is False,
         "Copy-only provider receipt changed")
    copy_members = {r["path"]: r["pin"] for r in copy_packet["files"]}
    need(len(copy_members) == len(copy_packet["files"]) == copy_packet["count"] == 5 and
         copy_members["COPY_RECEIPT.json"] == intake["copied_pair_receipt"] ==
         pin(raw[prefix + "LOCAL_COPY_RECEIPT.json"]) and
         copy_members["authority/PROVIDER.json"] == copied["provider_row"] and
         copy_members["authority/ACCEPTANCE.json"] == copied["component_authority"] and
         copy_packet["schema"] == "p196.f894.copy-only-reusable-pair-packet.v1" and
         copy_packet["status"] == "PASS_EXACT_ONE_PAIR_COPY_ONLY" and
         copy_packet["local_cache"] == intake["local_verified_cache"] == CACHE and
         copy_packet["original_object_custody"] == pin(raw[prefix + "OBJECT_PACKET.json"]) and
         copy_packet["source"] == SOURCE and copy_packet["raw_object"] == F["object"] and
         copy_packet["provider_proof_execution"] == copy_packet["consumer_native_actions"] ==
         copy_packet["source_consumption"] == 0 and
         copy_packet["canonical_registry_modified"] is False and
         copy_packet["historical124_cache_modified"] is False and
         intake["copied_pair_map"] == pin(raw[prefix + "LOCAL_COPY_PACKET.json"]),
         "Copy packet or explicit non-admission scope changed")
    need(len(copied["copied"]) == 2 and
         [r["kind"] for r in copied["copied"]] == ["source", "object"],
         "Copy receipt must contain exactly one source/object pair")
    result = []
    for row, kind_name, folder, suffix, original in (
        (copied["copied"][0], "source", "sources", ".lean", F["observed_original_source_path"]),
        (copied["copied"][1], "object", "lib", ".olean",
         F["object_transport"]["observed_original_path"]),
    ):
        relative = MODULE.replace(".", "/") + suffix
        path = str(Path(CACHE) / folder / relative)
        need(row["original_path"] == original and row["destination_path"] == path and
             row["pin"] == F[kind_name] and row["mode"] == 0o444 and
             row["copy_equal"] is True,
             "Cached pair descriptor changed: " + kind_name)
        result.append({"module": MODULE, "kind": kind_name, "path": path,
                       "relative": relative, "pin": copy.deepcopy(F[kind_name])})
    return result


def _verify_plan_promotions(raw, intake, fixed, F, A, need, pin):
    need([c["id"] for c in intake["candidates"]] == ["646137", "41e334"],
         "Unexpected consumer metadata scope")
    for candidate in intake["candidates"]:
        label = candidate["id"]
        prefix = "targets/" + label + "/"
        old = _json(raw, prefix + "ORIGINAL_PLAN.json")
        current = _json(raw, prefix + "EFFECTIVE_125_PLAN.json")
        join = _json(raw, prefix + "JOIN.json")
        target = candidate["target"]
        need(candidate["original_plan"] == join["source_plan"] ==
             current["original_source_plan"] == pin(raw[prefix + "ORIGINAL_PLAN.json"]) and
             candidate["effective_plan"] == join["effective_plan"] ==
             pin(raw[prefix + "EFFECTIVE_125_PLAN.json"]) and
             candidate["join"] == pin(raw[prefix + "JOIN.json"]) and
             old["providers"] == fixed and
             old["pending_providers"] == {MODULE: F["original_frozen_record"]} and
             old["targets"] == current["targets"] == [target] and
             current["pending_providers"] == {} and
             set(current["providers"]) == set(fixed) | {MODULE} and
             all(current["providers"][m] == row for m, row in fixed.items()) and
             current["providers"][MODULE] == F,
             "Pending-to-local whole-row promotion differs: " + label)
        need(current["historical_provider_count"] == 124 and
             current["accepted_provider_count"] == 125 and
             current["local_four_gate_provider_count"] == 1 and
             current["pending_provider_count"] == 0 and
             current["target_count"] == 1 and current["node_count"] == 126 and
             current["project_import_edges"] == 194 and
             current["native_actions"] == current["provider_replays"] ==
             current["source_entries"] == 0,
             "Effective provider counts or action scope changed")
        need(current["graph"] == old["graph"] and
             current["topological_order"] == old["topological_order"] and
             current["standard_roots"] == old["standard_roots"] == ["Lean", "Std"],
             "Historical graph/topology was silently rewritten")
        # The existing 41e334 root graph is a project projection; preserve it.
        expected_root = [MODULE] if label == "41e334" else ["Lean", MODULE]
        graph = current["graph"]
        order = current["topological_order"]
        need(set(graph) == set(fixed) | {MODULE, target["module"]} and
             graph[target["module"]] == expected_root and
             graph[MODULE] == F["imports"] and
             len(order) == len(set(order)) == 126 and set(order) == set(graph) and
             sum(dep in graph for deps in graph.values() for dep in deps) == 194,
             "Exact case-specific graph projection changed")
        positions = {name: i for i, name in enumerate(order)}
        need(all(dep in current["standard_roots"] or
                 (dep in positions and positions[dep] < positions[name])
                 for name, deps in graph.items() for dep in deps),
             "Provider promotion has unresolved or non-topological edges")
        resolution = current["authority_resolution"]
        need(resolution["module"] == MODULE and
             resolution["original_pending_record"] == join["original_pending_record"] ==
             F["original_frozen_record"] and
             resolution["whole_selected_provider"] == join["selected_provider_pin"] ==
             pin(raw["input/f894_original/PROVIDER.json"]) and
             resolution["original_acceptance"] == join["authority_pin"] ==
             pin(raw["input/f894_original/ACCEPTANCE.json"]) and
             resolution["original_four_stage_outcome"] == A["outcome"] and
             resolution["original_source_plan_preserved"] is True and
             resolution["original_source_peer_scope_preserved"] is True and
             resolution["canonical_pool_admission"] is False and
             join["target"] == target and
             join["literal_original_provider_rows"] == 124 and
             join["graph_and_topological_order_unchanged"] is True and
             join["original_target_row_unchanged"] is True and
             join["canonical_pool_admission"] is False and join["actual_entry"] is False,
             "Original plan authority qualification changed")
        expected = [target["source"], target["audit"], target["imported_audit"]]
        need([pin(raw[prefix + p]) for p in
              ("SOURCE.lean.txt", "FULL.lean.txt", "IMPORTED.lean.txt")] ==
             expected == join["source_full_imported"] and
             join["stage_query_counts"] == candidate["ordered_queries"] ==
             [0, 0, target["full_theorem_count"], target["full_theorem_count"]] and
             target["status"] == "SOURCE_ONLY_UNCOMPILED" and target["object"] is None,
             "Existing unentered consumer text contract changed")


def verify_local_provider(I, original_providers, original_plan, need, pin, exact, safe, read):
    """Return (one normalized row, two exact cached pair descriptors).

    Callback contracts: need(condition, message) raises on false;
    pin(bytes) returns bytes/sha256/git_blob; exact(Path, pin) verifies raw identity;
    safe(absolute_root, relative_string) returns a contained non-symlink Path;
    read(Path) returns strict JSON.  The caller first invokes its unchanged
    original124 driver validator and passes that normalized dictionary/plan.

    This function reads only the pinned text intake.  It neither reads nor
    validates the current raw cache pair.  Before any copy, the caller must
    verify both returned paths as regular non-symlink files, mode0444, and all
    three raw identities.  It must preserve every old124 row and bind a fresh
    independent consumer authorization.  No reservation or entry is granted.
    """
    before_providers = copy.deepcopy(original_providers)
    before_plan = copy.deepcopy(original_plan)
    _, intake, raw = _load_metadata(I, need, pin, exact, safe, read)
    baseline = _json(raw, "input/old124/PLAN.json")
    fixed = _unchanged_original124(original_providers, original_plan, baseline, need)
    F, A, R = _verify_original_four_gates(raw, need, pin)
    _verify_original124_custody(R, fixed, need)
    pairs = _verify_copy_and_custody(raw, intake, F, A, need, pin)
    _verify_plan_promotions(raw, intake, fixed, F, A, need, pin)
    need(intake["original_full_export"] == pin(raw["input/f894_original/export.json"]) and
         F["authority"]["original_export"] == A["original_text_export"] and
         F["authority"]["outcome"] == A["outcome"] and
         F["authority"]["completion"] == A["completion"] and
         F["authority"]["source_consumption"] == A["source_entry"] and
         F["authority"]["original_query_counts"] == QUERY_COUNTS and
         R["required_stages"] == STAGES,
         "Full original authority join differs")
    row = {
        "module": MODULE,
        "imports": copy.deepcopy(F["imports"]),
        "raw_source": copy.deepcopy(F["source"]),
        "raw_object": copy.deepcopy(F["object"]),
        "destination": {item["kind"]: item["path"] for item in pairs},
        "selected_record": copy.deepcopy(F),
        "original_authority": copy.deepcopy(F["authority"]),
        "source_transport": copy.deepcopy(F["source_transport"]),
        "object_transport": copy.deepcopy(F["object_transport"]),
        "canonical_pool_admission": False,
        "qualification": "Original local four-gate F894 authority; copy-only reuse. "
                         "Raw object Git identity is logical; no new gate or canonical admission.",
    }
    need(original_providers == before_providers and original_plan == before_plan,
         "Original124 caller state changed")
    need(set(item["kind"] for item in pairs) == {"source", "object"} and
         all(set(item) == {"module", "kind", "path", "relative", "pin"} for item in pairs),
         "Unexpected descriptor interface")
    return row, pairs
