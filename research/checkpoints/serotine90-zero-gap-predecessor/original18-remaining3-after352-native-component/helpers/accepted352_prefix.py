#!/usr/bin/env python3
"""Restore the scoped actual352 two-module prefix; never run accepted Lean."""
import json
import os
import re
from pathlib import Path
from decimal import Decimal, ROUND_CEILING

def pin(r):
    size = r["bytes"] if "bytes" in r else r["size"]
    if type(size) is not int or size < 0 or ("size" in r and r["size"] != size):
        raise ValueError("Invalid or conflicting byte count")
    return {"bytes": size, "sha256": r["sha256"],
            "git_blob": r.get("git_blob", r.get("computed_git_blob"))}

def pins(rows):
    return {name: pin(record) for name, record in rows.items()}

def historical340_view(gate):
    class HistoricalView:
        pass
    view = HistoricalView()
    view.scope = dict(gate.scope)
    view.scope["retry_budget"] = gate.scope["original340_budget"]
    view.protected_inputs = gate.protected_inputs
    view.evidence = gate.evidence
    return view

def validate(g, gate, here, contract):
    require = g.require
    raw, values = {}, {}
    require(len(contract["originals"]) == 54
            and len([n for n in contract["originals"] if not n.startswith("host-bindings/")]) == 52,
            "Actual352 requires all52 native originals and both distinct original bindings")
    for name, row in contract["originals"].items():
        g.safe_relative(name)
        data = g.read_pinned(here, row["path"], row, row["bytes"], gate.protected_inputs)
        raw[name] = data
        g.write_new(gate.evidence / "original352" / g.safe_relative(name), data, True)
        if name.endswith(".json"):
            values[name] = json.loads(data, parse_float=Decimal)
    authority = {}
    for name in ("root", "peer"):
        row = contract["authority"][name]
        require(isinstance(row, dict) and row.get("checks"),
                "Actual352 final Root and independent admission remain unbound")
        data = g.read_pinned(here, row["path"], row, row["bytes"], gate.protected_inputs)
        # These pinned authored reports may contain lossless-number tags. They are
        # never used as replacement raw native epochs or exact decimal measurements.
        value = json.loads(data)
        for check in row["checks"]:
            leaf = value
            for key in check["path"]:
                leaf = leaf[key]
            require(leaf == check["equals"], "Actual352 " + name + " scoped authority differs")
        authority[name] = pin(row)
        g.write_new(gate.evidence / "original352-admission" / (name + ".json"), data, True)
    execution = contract["execution"]
    root_binding = values["host-bindings/root.json"]
    effective = values["host-bindings/effective.json"]
    for binding in (root_binding, effective):
        require(all(binding[k] == v for k, v in execution.items())
                and pin(binding["controller_record"]) == contract["controller"]
                and pin(binding["scope_record"]) == contract["scope"]
                and binding["provider_requests_by_component"] == 0,
                "Actual352 original control or execution binding differs")
    mutable = {"input_root", "runtime_root", "whole_current_carrier_custody"}
    require({k: v for k, v in root_binding.items() if k not in mutable}
            == {k: v for k, v in effective.items() if k not in mutable},
            "Actual352 materialization changed an authority field")
    attempt = values["attempt-result.json"]
    names = [row["module"] for row in contract["retained_targets"]]
    require(all(attempt[k] == v for k, v in execution.items())
            and attempt["status"] == "FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"
            and attempt["last_started_stage"] == "07-compile"
            and set(attempt["accepted_fresh_modules"]) == set(names)
            and len(attempt["completed_stage_records"]) == 7
            and attempt["canonical_ledger_written"] is False
            and attempt["retained_prefix_native_runs"] == 0
            and attempt["provider_requests_by_component"] == 0,
            "Actual352 failed-batch/two-module scope differs")
    compiler = values["compiler-before-native.json"]
    require(compiler["status"] == "EXACT_VERSION_PASSED"
            and compiler["phase"] == "before-native"
            and compiler["version"] == gate.scope["runtime"]["expected_version"]
            and compiler["lean_identity"]["sha256"] == gate.scope["runtime"]["lean_sha256"]
            and compiler["process"]["returncode"] == 0
            and "compiler-after-native.json" not in raw,
            "Actual352 compiler-before observation or absent after-native boundary differs")
    previous = None
    observations = {}
    for number in range(1, 7):
        row = contract["retained_targets"][(number - 1) // 3]
        kind = ("compile", "replay", "audit")[(number - 1) % 3]
        stage_name = str(number).zfill(2) + "-" + kind
        member = "stage-results/" + stage_name + ".json"
        stage = values[member]
        inp = values["stage-inputs/" + stage_name + ".json"]
        process = values["stages/" + stage_name + "/process-result.json"]
        old = attempt["completed_stage_records"][number - 1]
        require(old["name"] == stage_name and old["module"] == row["module"]
                and old["status"] == "PASS" and pin(old["record"]) == pin(contract["originals"][member])
                and stage["module"] == row["module"] and stage["kind"] == kind
                and stage["status"] == "PASS" and stage["classification"] == "NEW_SOURCE"
                and stage["error"] is None and stage["canonical_replay_key"] is None
                and stage["ledger_written"] is False and stage["trace_synthesized"] is False,
                "Actual352 completed triple or same-object qualification differs")
        require(stage["process"] == process and process["name"] == stage_name
                and process["source_commit"] == execution["source_commit"]
                and process["status"] == "PASS" and process["returncode"] == 0
                and process["timed_out"] is False and process["raw_streams_complete"] is True
                and process["failure"] is None and process["cleanup_error"] is None
                and process["stream_limit_exceeded"] is False
                and process["residual_group_after_leader_exit"] is False
                and process["interrupted_signal"] is None and process["warning_seen"] is False
                and process["virtual_memory_bytes"] == gate.scope["limits"]["virtual_memory_bytes"]
                and len(process["cpu_affinity"]) == 1,
                "Actual352 native process was not the exact successful bounded process")
        require(stage["command"] == process["command"] and inp["module"] == row["module"]
                and inp["classification"] == "NEW_SOURCE"
                and inp["context_before"] == stage["context_before"]
                and pin(inp["source"]) == pin(row["source"])
                and stage["direct_dependency_objects"] == inp["direct_dependency_objects"],
                "Actual352 source/full-audit/stage-input join differs")
        for stream in ("stdout", "stderr"):
            key = "stages/" + stage_name + "/" + stream + ".bin"
            require(pin(process[stream]) == pin(contract["originals"][key]),
                    "Actual352 complete raw stream identity differs")
        command = process["command"]
        if kind == "replay":
            require(command[0] == str(Path(effective["runtime_root"]) / gate.scope["runtime"]["checker_relative_path"])
                    and command[-1] == row["module"], "Actual352 same-object replay command differs")
        else:
            require(command[0] == str(Path(effective["runtime_root"]) / gate.scope["runtime"]["lean_relative_path"])
                    and all(flag in command for flag in ("-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"))
                    and command[-1] == row["context_source" if kind == "compile" else "context_audit"],
                    "Actual352 exact source/full-audit command differs")
            if kind == "compile":
                require(command[-3:] == ["-o", row["context_object"], row["context_source"]],
                        "Actual352 compiled a different object")
        before, after = stage["context_before"], stage["context_after"]
        if previous is not None:
            require(before == previous, "Actual352 full native epochs do not join losslessly")
        if kind == "compile":
            require(row["context_object"] not in before
                    and set(after) == set(before) | {row["context_object"]}
                    and all(after[p] == rec for p, rec in before.items()),
                    "Actual352 compile changed an earlier context file")
        else:
            require(after == before, "Actual352 replay/audit changed the full native epoch")
        require(pin(after[row["context_object"]]) == contract["objects"][row["module"]]
                and pin(after[row["context_source"]]) == pin(row["source"])
                and pin(after[row["context_audit"]]) == pin(row["audit"]),
                "Actual352 source/object/full-audit bytes differ")
        previous = after
        if kind != "replay":
            stream = raw["stages/" + stage_name + "/stdout.bin"] + b"\n" + raw["stages/" + stage_name + "/stderr.bin"]
            if number == 6:
                duplicate = values["fifteen-audit-print-observations.json"]
                found = re.findall(rb"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", stream)
                lists = [[v.strip().decode("utf-8") for v in axes.split(b",") if v.strip()] for _, axes in found]
                require(len(found) == 2 and all(n.decode("utf-8") == row["endpoints"][0] for n, _ in found)
                        and lists[0] == lists[1] and len(set(lists[0])) == len(lists[0])
                        and set(lists[0]) <= set(gate.scope["allowed_axioms"])
                        and duplicate["stage"] == 6 and duplicate["module"] == row["module"]
                        and duplicate["printed_lists"] == lists
                        and pin(duplicate["parser_input_identity"]) == pin(g.byte_identity(stream))
                        and pin(duplicate["audit"]) == pin(row["audit"])
                        and duplicate["full_endpoints"] == 1 and duplicate["original_audit_bytes_changed"] is False,
                        "Historical Fifteen requires exactly two identical full axiom observations")
                axes = {row["endpoints"][0]: sorted(lists[0])}
            else:
                axes = g.observed_axioms(stream, row["endpoints"], gate.scope["allowed_axioms"])
            require(axes == stage["observed_axioms"]
                    and axes == contract["observed_axioms"][row["module"]],
                    "Actual352 complete axiom observations differ")
            observations[(row["module"], kind)] = axes
        else:
            require(stage["observed_axioms"] is None, "Replay is not a source axiom query")
    require(len(previous) == 86 and sum(p.endswith(".olean") for p in previous) == 31,
            "Actual352 full stage06 epoch is not31/86")
    excluded = contract["excluded_uncompiled_source_audit_paths"]
    require(len(excluded) == 6 and len(set(excluded)) == 6
            and set(excluded) <= set(previous)
            and all(not p.endswith(".olean") for p in excluded),
            "Accepted-only projection must remove exactly six uncompiled source/audit files")
    selected = {p: rec for p, rec in previous.items() if p not in excluded}
    require(len(selected) == 80 and pins(selected) == contract["restored_context"],
            "Actual352 explicit accepted-only31/80 projection differs")
    require({p[:-6].replace("/", "."): pin(rec) for p, rec in selected.items() if p.endswith(".olean")}
            == contract["restored_objects"], "Actual352 retained31 objects differ")
    failed = values["stage-results/07-compile.json"]
    process7 = values["stages/07-compile/process-result.json"]
    require(failed["status"] == "FAILED" and failed["kind"] == "compile"
            and failed["module"] == contract["failed_module"]
            and failed["context_before"] == previous and failed["context_after"] is None
            and failed["process"] is None and failed["observed_axioms"] is None
            and process7["returncode"] == 1 and process7["timed_out"] is False
            and contract["failed_module"] not in names
            and contract["failed_module"] not in contract["restored_objects"]
            and b"sorryAx" in raw["stages/07-compile/stdout.bin"],
            "Failed seventh stage is diagnostic-only and supplies no accepted object or after-epoch")
    for row in contract["retained_targets"]:
        accepted = attempt["accepted_fresh_modules"][row["module"]]
        require(accepted["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
                and pin(accepted["source"]) == pin(row["source"])
                and pin(accepted["object"]) == contract["objects"][row["module"]]
                and accepted["full_statements"] == row["full_statements"]
                and accepted["endpoints"] == row["endpoints"]
                and accepted["observed_axioms"] == observations[(row["module"], "compile")]
                and accepted["observed_axioms"] == observations[(row["module"], "audit")]
                and accepted["canonical_replay_key"] is None
                and accepted["ledger_written"] is False and accepted["trace"] is None,
                "Actual352 accepted object/full18 record differs")
    costs = attempt["retry_cumulative_costs"]
    expected = gate.scope["retry_history"]["exact_observed_decimal_literals"]
    for field, literal in expected.items():
        require(costs[field] == Decimal(literal), "Original352 exact measured/charged decimal differs: " + field)
    require(costs["conservative_prior_debit"] == {"wall_seconds": 221, "cpu_seconds": 202}
            and costs["prior_completed_child_cpu_seconds"] is None
            and costs["prior_debit_is_measurement"] is False
            and costs["unchanged_aggregate_caps"] == {"wall_seconds": 1800, "cpu_seconds": 1800},
            "Original329/340 conservative history was reset or relabelled")
    debit = gate.scope["retry_budget"]["aggregate_debit"]
    require(debit == {"wall_seconds": 662, "cpu_seconds": 605}
            and debit["wall_seconds"] == int(costs["cumulative_charged_wall_seconds"].to_integral_value(rounding=ROUND_CEILING))
            and debit["cpu_seconds"] == int(costs["cumulative_charged_cpu_seconds"].to_integral_value(rounding=ROUND_CEILING)),
            "Retry must charge the entire observed cumulative cost once, rounded upward")
    report = {"schema": "p196-original18-remaining3-actual352-prior-validation-v1",
              "status": "SCOPED_TWO_FULL18_ACCEPTED_FAILED_STAGE07_EXCLUDED",
              "execution": execution, "authority": authority, "originals": contract["originals"],
              "retained_modules": names, "original_full_epoch_record": contract["originals"]["stage-results/06-audit.json"],
              "original_context_files": 86, "selected_context_files": 80, "selected_objects": 31,
              "excluded_uncompiled_source_audit_paths": excluded,
              "original_full86_preserved_as_raw": True, "after_native_compiler_observation": None,
              "failed_stage_context_after": None, "failed_stage_object_installed": False,
              "exact_observed_decimal_literals": expected, "current352_cpu_is_measured": True,
              "older329_cpu_is_measured": False, "cumulative_debit_is_exact_measurement": False,
              "conservative_aggregate_debit": debit, "accepted_prefix_native_runs": 0,
              "new_mathematical_credit": 0, "provider_requests": 0}
    g.write_json(gate.evidence / "prior-original352-cost-validation.json", report)
    return report

def restore(g, gate, here, contract):
    require = g.require
    require(gate.prior_cost_validation is not None and len(gate.objects) == 29
            and len(gate.context_snapshot()) == 74,
            "Restore actual352 only after exact25+3 suppliers+accepted34029/74")
    location = gate.binding["accepted352_objects"]
    require(location["state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBERS"
            and location["current_source_commit"] == gate.binding["source_commit"]
            and type(location["carrier_artifact_id"]) is int and location["carrier_artifact_id"] > 0
            and re.fullmatch("[0-9a-f]{40}", location["carrier_custody_review"])
            and set(location["relative_paths"]) == set(contract["objects"]),
            "Actual352 two objects have no exact separately bound current carrier")
    root = g.root_directory(location["root_directory"])
    temporary = g.root_directory(os.environ["RUNNER_TEMP"])
    require(root.is_relative_to(temporary) and not root.is_relative_to(gate.context)
            and not gate.context.is_relative_to(root),
            "Actual352 object inputs must be separate owned runner storage")
    old, old_objects = gate.context_snapshot(), dict(gate.objects)
    for row in contract["retained_targets"]:
        module = row["module"]
        require(module not in gate.objects and all(m in gate.objects for m in row["imports"]),
                "Actual352 dependency closure unavailable or duplicate installed module")
        relative = location["relative_paths"][module]
        g.safe_relative(relative)
        object_raw = g.read_pinned(root, relative, contract["objects"][module],
                                  contract["objects"][module]["bytes"], gate.protected_inputs)
        source = g.read_pinned(here, row["source"]["path"], row["source"],
                               row["source"]["bytes"], gate.protected_inputs)
        audit = g.read_pinned(here, row["audit"]["path"], row["audit"],
                              row["audit"]["bytes"], gate.protected_inputs)
        for path, data in ((row["context_source"], source), (row["context_audit"], audit),
                           (row["context_object"], object_raw)):
            require(path not in gate.context_snapshot(), "Actual352 restoration would replace an earlier file")
            g.require_identity(g.byte_identity(data), contract["restored_context"][path], path)
            installed = gate.install(path, data)
            if path == row["context_object"]:
                gate.objects[module] = installed
            else:
                gate.context_fixed[path] = installed
    current = gate.context_snapshot()
    require(len(current) == 80 and len(gate.objects) == 31
            and pins(current) == contract["restored_context"]
            and pins(gate.objects) == contract["restored_objects"]
            and all(current[p] == rec for p, rec in old.items())
            and all(gate.objects[m] == rec for m, rec in old_objects.items()),
            "Actual35231/80 restoration or retained29/74 epoch failed")
    gate.protected_unchanged(full=True)
    report = {"schema": "p196-original18-remaining3-actual352-restoration-v1",
              "status": "EXACT31_ACCEPTED_OBJECTS_AND80_CONTEXT_FILES_RESTORED",
              "original_execution": contract["execution"], "authority": contract["authority"],
              "current_carrier": location, "current_context_epoch": current,
              "current_object_epoch": dict(gate.objects),
              "original_full86_record": contract["originals"]["stage-results/06-audit.json"],
              "excluded_uncompiled_source_audit_paths": contract["excluded_uncompiled_source_audit_paths"],
              "original_full86_preserved_as_raw": True, "historical_epoch_relabelled": False,
              "failed_stage07_object_installed": False, "accepted_prefix_compiles": 0,
              "accepted_prefix_replays": 0, "accepted_prefix_audits": 0,
              "canonical_ledger_entries_added": 0, "new_mathematical_credit": 0,
              "provider_requests": 0}
    g.write_json(gate.evidence / "accepted31-prefix352-validation.json", report)
    return report
