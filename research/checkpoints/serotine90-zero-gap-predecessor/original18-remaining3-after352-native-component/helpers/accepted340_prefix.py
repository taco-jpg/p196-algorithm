#!/usr/bin/env python3
"""Authenticate and restore the admitted actual340 first module without native work."""
import json
import os
from pathlib import Path
from decimal import Decimal, ROUND_CEILING

def pin(r):
    size = r["bytes"] if "bytes" in r else r["size"]
    if type(size) is not int or size < 0:
        raise ValueError("Invalid byte count in original record")
    if "bytes" in r and "size" in r and r["bytes"] != r["size"]:
        raise ValueError("Conflicting byte counts in original record")
    return {"bytes": size, "sha256": r["sha256"],
            "git_blob": r.get("git_blob", r.get("computed_git_blob"))}

def pins(rows):
    return {name: pin(rec) for name, rec in rows.items()}

def validate(g, gate, here, contract):
    values = {}
    for name, row in contract["originals"].items():
        raw = g.read_pinned(here, row["path"], row, row["bytes"], gate.protected_inputs)
        g.write_new(gate.evidence / "original340" / Path(row["path"]).name, raw, True)
        values[name] = json.loads(raw, parse_float=Decimal)
    root, peer, attempt = values["root"], values["peer"], values["attempt"]
    module, target = contract["module"], contract["retained_target"]
    g.require(root["schema"] == "p196-root179-actual340-first-module-scoped-admission-v1"
              and root["status"] == "ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE"
              and root["execution"] == contract["execution"]
              and root["original_terminal_outcome"] == "FAILURE"
              and root["module"] == module and root["explicit_arguments"] == 18
              and root["full_endpoints"] == 1
              and root["successful_stages"] == ["01-compile", "02-replay", "03-audit"]
              and root["full_six_accepted"] is False
              and root["remaining_five_accepted"] is False
              and root["canonical_replay_key"] is None
              and root["canonical_ledger_written"] is False,
              "Wrong scoped actual340 Root admission")
    g.require(pin(root["source"]) == pin(target["source"])
              and pin(root["audit"]) == pin(target["audit"])
              and pin(root["object"]) == contract["object"]
              and root["full_statement"] == target["full_statements"][0],
              "Actual340 source/full18/object identity differs")
    g.require(peer["status"] == "PASS_SCOPED_ONE_MODULE_FULL18_NATIVE_ORIGINAL_REVIEW"
              and peer["execution"] == contract["execution"]
              and peer["conclusion"]["completed_module"] == module
              and peer["conclusion"]["explicit_arguments"] == 18
              and peer["conclusion"]["full_six_acceptance"] is False
              and pin(peer["conclusion"]["object"]) == contract["object"]
              and root["independent_review"] == contract["originals"]["peer"]["git_blob"],
              "Wrong actual340 independent scoped authority")
    g.require(all(attempt[k] == v for k, v in contract["execution"].items())
              and attempt["status"] == "FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE"
              and attempt["last_started_stage"] == "04-compile"
              and set(attempt["accepted_fresh_modules"]) == {module}
              and attempt["canonical_ledger_written"] is False
              and attempt["retained_prefix_native_runs"] == 0
              and len(attempt["completed_stage_records"]) == 4,
              "Actual340 failed-batch scope or accepted prefix differs")
    accepted = attempt["accepted_fresh_modules"][module]
    g.require(accepted["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
              and pin(accepted["object"]) == contract["object"]
              and pin(accepted["source"]) == pin(target["source"])
              and accepted["full_statements"] == target["full_statements"]
              and accepted["canonical_replay_key"] is None and accepted["ledger_written"] is False
              and accepted["trace"] is None,
              "Actual340 accepted first object is not the full18 object")
    before = None
    for number, kind in enumerate(("compile", "replay", "audit"), 1):
        name = str(number).zfill(2) + "-" + kind
        stage = values[kind]
        old = attempt["completed_stage_records"][number - 1]
        g.require(old["name"] == name and old["module"] == module and old["status"] == "PASS"
                  and pin(old["record"]) == pin(contract["originals"][kind])
                  and stage["module"] == module and stage["kind"] == kind
                  and stage["status"] == "PASS" and stage["process"]["returncode"] == 0
                  and stage["process"]["name"] == name
                  and stage["canonical_replay_key"] is None and stage["ledger_written"] is False,
                  "Actual340 completed native triple differs")
        g.require(pin(stage["context_after"][target["context_object"]]) == contract["object"],
                  "Actual340 native stage object differs")
        if before is not None:
            g.require(stage["context_before"] == before and stage["context_after"] == before,
                      "Actual340 replay/audit did not preserve the same complete object epoch")
        before = stage["context_after"]
    g.require(pins({p: before[p] for p in contract["restored_context"]})
              == contract["restored_context"], "Actual340 retained29/74 projection differs")
    process = values["failed_process"]
    g.require(process["name"] == "04-compile"
              and process["source_commit"] == contract["execution"]["source_commit"]
              and process["status"] == "FAILED" and process["returncode"] == 1
              and process["timed_out"] is False and process["raw_streams_complete"] is True
              and process["elapsed_seconds"] == Decimal("72.53581813300002"),
              "Actual340 NextCell failure was not the recorded finite-heartbeat failure")
    costs = attempt["retry_cumulative_costs"]
    g.require(costs["conservative_prior_debit"] == {"wall_seconds": 76, "cpu_seconds": 76}
              and costs["prior_completed_child_cpu_seconds"] is None
              and costs["prior_debit_is_measurement"] is False
              and costs["current_attempt_wall_seconds"] == Decimal("144.072965109")
              and costs["current_measured_child_cpu_seconds"] == Decimal("125.831761")
              and costs["cumulative_charged_wall_seconds"] == Decimal("220.072965109")
              and costs["cumulative_charged_cpu_seconds"] == Decimal("201.831761"),
              "Actual340 cumulative cost or original329 CPU qualification differs")
    debit = gate.scope["retry_budget"]["aggregate_debit"]
    g.require(debit == {"wall_seconds": 221, "cpu_seconds": 202}
              and debit["wall_seconds"] == int(costs["cumulative_charged_wall_seconds"].to_integral_value(rounding=ROUND_CEILING))
              and debit["cpu_seconds"] == int(costs["cumulative_charged_cpu_seconds"].to_integral_value(rounding=ROUND_CEILING)),
              "Retry must charge the whole prior cumulative cost exactly once, rounded upward")
    result = {"schema": "p196-original18-remaining5-actual340-prior-validation-v1",
              "status": "SCOPED_FIRST_FULL18_ACCEPTED_FAILED_BATCH_AND_CUMULATIVE_COSTS_PRESERVED",
              "execution": contract["execution"], "module": module, "object": contract["object"],
              "originals": contract["originals"], "conservative_aggregate_debit": debit,
              "prior_charged_wall_decimal": "220.072965109",
              "prior_charged_cpu_decimal": "201.831761",
              "original329_cpu_is_measured": False,
              "whole_six_accepted": False, "remaining_five_accepted": False,
              "accepted_prefix_native_runs": 0}
    g.write_json(gate.evidence / "prior-original340-cost-validation.json", result)
    return result

def restore(g, gate, here, contract):
    g.require(gate.prior_cost_validation is not None, "Actual340 original validation is required")
    g.require(len(gate.objects) == 28 and len(gate.context_snapshot()) == 71,
              "Restore actual340 only after the unchanged exact28/71 supplier merge")
    target, module = contract["retained_target"], contract["module"]
    observed = gate.binding["accepted340_object"]
    g.require(observed["state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBER"
              and observed["current_source_commit"] == gate.binding["source_commit"]
              and type(observed["carrier_artifact_id"]) is int and observed["carrier_artifact_id"] > 0
              and isinstance(observed["carrier_custody_review"], str)
              and len(observed["carrier_custody_review"]) == 40,
              "Actual340 object has no separately bound current carrier")
    root = g.root_directory(observed["root_directory"])
    temporary = g.root_directory(os.environ["RUNNER_TEMP"])
    g.require(root.is_relative_to(temporary) and not root.is_relative_to(gate.context),
              "Actual340 input is outside owned runner storage or inside the output context")
    relative = observed["relative_path"]
    g.safe_relative(relative)
    body = g.read_pinned(root, relative, contract["object"],
                        contract["object"]["bytes"], gate.protected_inputs)
    source = g.read_pinned(here, target["source"]["path"], target["source"],
                           target["source"]["bytes"], gate.protected_inputs)
    audit = g.read_pinned(here, target["audit"]["path"], target["audit"],
                          target["audit"]["bytes"], gate.protected_inputs)
    g.require(module not in gate.objects and all(m in gate.objects for m in target["imports"]),
              "Actual340 dependency closure is unavailable or the object already exists")
    parts = {target["context_source"]: source, target["context_audit"]: audit,
             target["context_object"]: body}
    old_context, old_objects = gate.context_snapshot(), dict(gate.objects)
    for path, raw in parts.items():
        g.require(path not in old_context, "Actual340 restoration would replace an admitted file")
        g.require_identity(g.byte_identity(raw), contract["restored_context"][path], path)
        installed = gate.install(path, raw)
        if path == target["context_object"]:
            gate.objects[module] = installed
        else:
            gate.context_fixed[path] = installed
    current = gate.context_snapshot()
    g.require(len(current) == 74 and len(gate.objects) == 29
              and pins(current) == contract["restored_context"]
              and pins(gate.objects) == contract["restored_objects"]
              and all(current[p] == rec for p, rec in old_context.items())
              and all(gate.objects[m] == rec for m, rec in old_objects.items()),
              "Actual34029/74 restoration or earlier28/71 preservation failed")
    gate.protected_unchanged(full=True)
    result = {"schema": "p196-original18-remaining5-actual340-restoration-v1",
              "status": "EXACT29_ACCEPTED_OBJECTS_AND74_CONTEXT_FILES_RESTORED",
              "original_execution": contract["execution"], "object": contract["object"],
              "root_admission": contract["originals"]["root"],
              "independent_review": contract["originals"]["peer"],
              "current_carrier": observed, "current_context_epoch": current,
              "current_object_epoch": dict(gate.objects),
              "historical_epoch_relabelled": False, "accepted_prefix_compiles": 0,
              "accepted_prefix_replays": 0, "accepted_prefix_audits": 0,
              "canonical_ledger_entries_added": 0, "new_mathematical_credit": 0,
              "provider_requests": 0}
    g.write_json(gate.evidence / "accepted29-prefix340-validation.json", result)
    return result
