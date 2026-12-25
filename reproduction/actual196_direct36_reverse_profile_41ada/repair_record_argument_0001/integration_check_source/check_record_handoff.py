#!/usr/bin/env python3
"""New source-bound regression for the original reverse-profile record handoff.

Parse the two pinned drivers. Evaluate only selected pure record helpers,
producer return expressions and the exact adapter record guards. No driver,
encoder, learner, transducer, proof guard, old control or query is invoked.
"""
import argparse
import ast
import copy
import hashlib
import json
from pathlib import Path
import traceback
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
PLAN_SHA = "0a99a4bce6798e9eb2527bbd091abea5b547de675a821a8b26ef76aadf1cf059"
PURE_BUILTINS = {
    "ValueError": ValueError, "type": type, "int": int, "dict": dict,
    "sum": sum, "len": len,
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False)


def dump(node):
    return ast.dump(node, annotate_fields=True, include_attributes=False)


def expression(text):
    return ast.parse(text, mode="eval").body


def dotted(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        parent = dotted(node.value)
        return parent + "." + node.attr if parent else None
    return None


def unique_function(tree, name):
    found = [n for n in tree.body
             if isinstance(n, ast.FunctionDef) and n.name == name]
    need(len(found) == 1, "Expected one top-level function: " + name)
    return found[0]


def literal(tree, name):
    found = [n.value for n in tree.body if isinstance(n, ast.Assign)
             and len(n.targets) == 1
             and isinstance(n.targets[0], ast.Name)
             and n.targets[0].id == name]
    need(len(found) == 1, "Expected one literal binding: " + name)
    return ast.literal_eval(found[0])


def calls_named(node, name):
    return [n for n in ast.walk(node)
            if isinstance(n, ast.Call) and dotted(n.func) == name]


def require_with_message(function, message):
    found = [n for n in ast.walk(function)
             if isinstance(n, ast.Call) and dotted(n.func) == "require"
             and len(n.args) == 2 and not n.keywords
             and isinstance(n.args[1], ast.Constant)
             and n.args[1].value == message]
    need(len(found) == 1, "Expected one exact source guard: " + message)
    return found[0]


def validate_pure(node, allowed_calls):
    forbidden = (ast.Import, ast.ImportFrom, ast.ClassDef, ast.AsyncFunctionDef,
                 ast.Global, ast.Nonlocal, ast.With, ast.AsyncWith,
                 ast.Await, ast.Yield, ast.YieldFrom, ast.Delete,
                 ast.Lambda, ast.NamedExpr)
    for item in ast.walk(node):
        need(not isinstance(item, forbidden),
             "Non-pure construct in selected source slice")
        if isinstance(item, ast.Call):
            need(dotted(item.func) in allowed_calls,
                 "Unapproved selected-slice call: " + str(dotted(item.func)))
        if isinstance(item, ast.Attribute):
            need(not isinstance(item.ctx, ast.Store),
                 "Selected source slice mutates an attribute")


def load_helpers(source, tree, specifications, initial, audit, label):
    namespace = dict(initial)
    namespace["__builtins__"] = PURE_BUILTINS
    for name, allowed_calls in specifications:
        function = unique_function(tree, name)
        need(not function.decorator_list and function.returns is None
             and not function.args.defaults and not function.args.kw_defaults
             and function.args.vararg is None and function.args.kwarg is None
             and not function.args.kwonlyargs and not function.args.posonlyargs
             and all(a.annotation is None for a in function.args.args),
             "Unexpected function signature: " + label + "." + name)
        need(not any(isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))
                     and n is not function for n in ast.walk(function)),
             "Nested function in selected metadata helper")
        validate_pure(function, allowed_calls)
        segment = ast.get_source_segment(source, function)
        need(segment is not None, "Missing exact helper source segment")
        audit.append({"module": label, "function": name,
                      "source_segment_sha256": digest(segment.encode("utf-8")),
                      "source_segment_bytes": len(segment.encode("utf-8"))})
        module = ast.Module(body=[copy.deepcopy(function)], type_ignores=[])
        exec(compile(ast.fix_missing_locations(module),
                     "<pinned-record-helper:" + label + "." + name + ">", "exec"),
             namespace)
    return namespace


def evaluate_slice(node, namespace, allowed_calls, label):
    validate_pure(node, allowed_calls)
    scope = dict(namespace)
    scope["__builtins__"] = PURE_BUILTINS
    return eval(compile(ast.fix_missing_locations(
        ast.Expression(body=copy.deepcopy(node))), label, "eval"), scope)


def final_return(function):
    need(function.body and isinstance(function.body[-1], ast.Return)
         and function.body[-1].value is not None,
         "Producer has no final direct return")
    return function.body[-1].value


def constant_dict_keys(node):
    need(isinstance(node, ast.Dict)
         and all(isinstance(k, ast.Constant) and type(k.value) is str
                 for k in node.keys), "Expected a literal-key record return")
    names = [k.value for k in node.keys]
    need(len(names) == len(set(names)), "Duplicate source return key")
    return set(names)


def check_accounting_guard(function, message):
    guard = require_with_message(function, message)
    wanted = dump(expression("counts == expected"))
    need(any(dump(n) == wanted for n in ast.walk(guard.args[0])),
         "Producer return is not preceded by exact count equality")
    return guard


def check_driver_sources(texts, trees, plan):
    before, after = texts["driver"], texts["fixed"]
    delta = plan["exact_text_delta"]
    need(before.count(delta["before"]) == after.count(delta["after"]) == 1,
         "The one-line handoff is not unique")
    need(before.replace(delta["before"], delta["after"], 1) == after
         and after.replace(delta["after"], delta["before"], 1) == before,
         "The complete source inverse is not exact")
    call_name = plan["callee"]
    result = {}
    for version in ("driver", "fixed"):
        worker = unique_function(trees[version], "worker")
        calls = calls_named(worker, call_name)
        need(len(calls) == 1 and len(calls[0].args) == 5
             and not calls[0].keywords, "Unexpected reverse call shape")
        call = calls[0]
        expected_name = "profile_support" if version == "driver" else "closure_extension"
        need(dump(call.args[3]) == dump(expression(expected_name))
             and dump(call.args[4]) == dump(expression("collector_support")),
             "Unexpected reverse-record argument")
        expected_producers = {
            "closure_extension":
                "incoming_profile_adapter.add_source_union_closure(learner, ROOT/'vendor')",
            "profile_support":
                "inactive_profile_adapter.add_inactive_profile_guards("
                "learner, ROOT/'vendor', reachable_extension, inactive_extension, "
                "closure_extension, extension)",
            "collector_support":
                "inactive_collector_adapter.add_inactive_collector_guards("
                "learner, ROOT/'vendor', profile_support)",
        }
        positions = {}
        for name, wanted in expected_producers.items():
            stores = [n for n in ast.walk(worker) if isinstance(n, ast.Name)
                      and isinstance(n.ctx, ast.Store) and n.id == name]
            assignments = [(i, n) for i, n in enumerate(worker.body)
                           if isinstance(n, ast.Assign) and len(n.targets) == 1
                           and isinstance(n.targets[0], ast.Name)
                           and n.targets[0].id == name]
            need(len(stores) == len(assignments) == 1,
                 "Producer is conditional, reassigned or not unique: " + name)
            index, assignment = assignments[0]
            need(dump(assignment.value) == dump(expression(wanted)),
                 "Unexpected exact producer: " + name)
            positions[name] = index
        reverse_assignments = [(i, n) for i, n in enumerate(worker.body)
                               if isinstance(n, ast.Assign) and n.value is call]
        need(len(reverse_assignments) == 1
             and positions["closure_extension"] < positions["profile_support"]
             < positions["collector_support"] < reverse_assignments[0][0],
             "Record production order differs")
        result[version] = {"selected_profile_name": expected_name,
                           "selected_collector_name": "collector_support",
                           "producer_statement_indices": positions}
    comparison = copy.deepcopy(trees["driver"])
    compare_worker = unique_function(comparison, "worker")
    compare_call = calls_named(compare_worker, call_name)[0]
    compare_call.args[3] = ast.Name(id="closure_extension", ctx=ast.Load())
    need(dump(comparison) == dump(trees["fixed"]),
         "Complete AST differs beyond the one argument Name")
    result["whole_AST_single_Name_change"] = True
    result["whole_text_one_line_inverse"] = True
    return result


def check_records(texts, trees, driver_binding, plan):
    n = plan["states"]
    need(type(n) is int and n == 36, "This regression is for exact N=36")
    audit = []
    constant_names = ("ANCHORS", "NATIVE_STATES", "PROFILE_STATES",
                      "MONITOR_STATES", "ORDER", "FOLDED_SHA",
                      "ROW_TABLE_SHA", "QUOTIENT_ROWS_SHA")
    narrow_constants = {name: literal(trees["narrow"], name)
                        for name in constant_names}
    cutoff = literal(trees["reachable"], "CUTOFF_TAG")
    need(cutoff == "P196AnchoredReachableCutoffV1",
         "Pinned cutoff literal differs")
    narrow_constants.update(json=json,
                            reachable=SimpleNamespace(CUTOFF_TAG=cutoff))
    narrow_specs = [
        ("require", {"ValueError"}),
        ("canonical", {"json.dumps"}),
        ("expected_accounting", {"require", "type", "sum", "families.values"}),
        ("expected_profile_record", {"sum", "families.values"}),
    ]
    narrow_ns = load_helpers(texts["narrow"], trees["narrow"], narrow_specs,
                             narrow_constants, audit, "narrow")
    narrow = SimpleNamespace(**{k: v for k, v in narrow_ns.items()
                                if k != "__builtins__"})
    collector_initial = {
        "SPECS": literal(trees["collectors"], "SPECS"),
        "ORDER": literal(trees["collectors"], "ORDER"),
        "narrow": narrow, "require": narrow.require,
    }
    collector_specs = [
        ("expected_accounting",
         {"require", "type", "len", "sum", "SPECS.items", "families.values"}),
        ("expected_narrow_record",
         {"narrow.expected_accounting", "sum", "families.values"}),
    ]
    collector_ns = load_helpers(texts["collectors"], trees["collectors"],
                               collector_specs, collector_initial,
                               audit, "collectors")
    collectors = SimpleNamespace(**{k: v for k, v in collector_ns.items()
                                    if k != "__builtins__"})
    reverse_initial = {
        "narrow": narrow, "collectors": collectors,
        "require": narrow.require, "canonical": narrow.canonical,
    }
    reverse_ns = load_helpers(
        texts["adapter"], trees["adapter"],
        [("expected_collector_record",
          {"collectors.expected_accounting", "sum", "families.values"})],
        reverse_initial, audit, "reverse")

    # Bind the good fixture to the actual earlier canonical contract.
    # No full incoming encoder is imported or evaluated.
    narrow_producer = unique_function(trees["narrow"], "add_inactive_profile_guards")
    record_loops = [node for node in narrow_producer.body
                    if isinstance(node, ast.For)
                    and dump(node.target) == dump(ast.parse(
                        "for record, wanted, label in ():\n    pass\n").body[0].target)]
    need(len(record_loops) == 1, "Missing prior record-contract loop")
    record_loop = record_loops[0]
    need(isinstance(record_loop.iter, ast.Tuple)
         and len(record_loop.iter.elts) == 4
         and dump(record_loop.iter.elts[2]) ==
         dump(expression("(profile_record, expected_profile_record(n), 'profile')")),
         "The prior profile contract differs")
    need(len(record_loop.body) == 1
         and isinstance(record_loop.body[0], ast.Expr)
         and isinstance(record_loop.body[0].value, ast.Call),
         "Unexpected prior contract-loop body")
    prior_guard = record_loop.body[0].value
    need(dotted(prior_guard.func) == "require" and len(prior_guard.args) == 2
         and not prior_guard.keywords
         and dump(prior_guard.args[0]) ==
         dump(expression("type(record) is dict and canonical(record) == canonical(wanted)")),
         "The earlier exact profile comparison changed")
    full_record = narrow.expected_profile_record(n)
    incoming_producer = unique_function(trees["incoming"], "add_source_union_closure")
    need(constant_dict_keys(final_return(incoming_producer)) == set(full_record),
         "Full closure contract and producer record keys differ")
    for constant in ("FOLDED_SHA", "ROW_TABLE_SHA", "QUOTIENT_ROWS_SHA"):
        need(literal(trees["incoming"], constant) == narrow_constants[constant],
             "Closure and contract literal differ: " + constant)
    need(full_record["closure_clauses"] == 15247441
         and full_record["new_variables"] == 447804,
         "N=36 full-closure metadata accounting differs")

    # Evaluate only the actual final return expression under its own checked
    # counts == expected metadata premise, never the emitter function.
    check_accounting_guard(narrow_producer,
                           "Inactive-profile clause-family accounting differs")
    families, literals, longest = narrow.expected_accounting(n)
    narrow_return_ns = dict(narrow_ns, n=n, counts=families,
                            literals=literals, longest=longest)
    support_record = evaluate_slice(final_return(narrow_producer),
                                    narrow_return_ns, {"sum", "counts.values"},
                                    "<pinned-Rc/raw-return-expression>")
    expected_support = collectors.expected_narrow_record(n)
    need(canonical(support_record) == canonical(expected_support),
         "Actual Rc/raw return shape differs from the existing record helper")
    need(support_record["clauses"] == 30736
         and support_record["new_variables"] == 0,
         "N=36 Rc/raw metadata accounting differs")

    collector_producer = unique_function(trees["collectors"],
                                         "add_inactive_collector_guards")
    check_accounting_guard(collector_producer,
                           "Collector guard emission accounting differs")
    inventory_guard = require_with_message(
        collector_producer, "Exact allocated collector-family inventory differs")
    comparison = inventory_guard.args[0]
    need(isinstance(comparison, ast.Compare) and len(comparison.ops) == 1
         and isinstance(comparison.ops[0], ast.Eq)
         and dump(comparison.left) == dump(expression("inventory"))
         and len(comparison.comparators) == 1,
         "Unexpected exact collector inventory premise")
    inventory = evaluate_slice(comparison.comparators[0],
                               dict(collector_ns, n=n),
                               {"len", "SPECS.items"},
                               "<pinned-collector-inventory-expression>")
    collector_families, collector_literals, collector_longest = \
        collectors.expected_accounting(n)
    collector_record = evaluate_slice(
        final_return(collector_producer),
        dict(collector_ns, n=n, inventory=inventory, counts=collector_families,
             literals=collector_literals, longest=collector_longest),
        {"sum", "counts.values"}, "<pinned-collector-return-expression>")
    expected_collector = reverse_ns["expected_collector_record"](n)
    need(canonical(collector_record) == canonical(expected_collector),
         "Actual collector return and reverse-input contract differ")
    need(collector_record["clauses"] == 361552
         and collector_record["new_variables"] == 0,
         "N=36 collector metadata accounting differs")

    reverse_producer = unique_function(trees["adapter"],
                                       "add_reverse_profile_collectors")
    profile_guard = require_with_message(
        reverse_producer, plan["expected_original_error"])
    collector_guard = require_with_message(
        reverse_producer, "The exact simultaneous collector-support record differs")
    need(dump(profile_guard.args[0]) == dump(expression(
        "type(profile_record) is dict and "
        "canonical(profile_record) == canonical(narrow.expected_profile_record(n))")),
         "The actual reverse full-profile guard differs")
    need(dump(collector_guard.args[0]) == dump(expression(
        "type(collector_record) is dict and "
        "canonical(collector_record) == canonical(expected_collector_record(n))")),
         "The actual reverse collector guard differs")

    fixtures = {"closure_extension": full_record,
                "profile_support": support_record,
                "collector_support": collector_record}
    outcomes = {}
    for version in ("driver", "fixed"):
        selected = driver_binding[version]["selected_profile_name"]
        scope = dict(reverse_ns, n=n, profile_record=fixtures[selected],
                     collector_record=collector_record)
        rejected = None
        try:
            evaluate_slice(profile_guard, scope,
                           {"require", "type", "canonical",
                            "narrow.expected_profile_record"},
                           "<exact-profile-record-require>")
        except ValueError as error:
            rejected = str(error)
        if version == "driver":
            need(rejected == plan["expected_original_error"],
                 "Original wiring did not fail at the exact original guard")
            profile_status = "EXPECTED_ORIGINAL_RECORD_REJECTION"
        else:
            need(rejected is None, "Fixed wiring failed its exact record guard")
            profile_status = "PROFILE_RECORD_ACCEPTED"
        evaluate_slice(collector_guard, scope,
                       {"require", "type", "canonical", "expected_collector_record"},
                       "<exact-collector-record-require>")
        outcomes[version] = {
            "selected_profile_name": selected,
            "profile_status": profile_status,
            "error": rejected,
            "collector_status": "UNCHANGED_COLLECTOR_RECORD_ACCEPTED",
        }
    records = {}
    for name, record in fixtures.items():
        encoded = canonical(record).encode("ascii")
        records[name] = {"value": record, "canonical_ascii": encoded.decode("ascii"),
                         "sha256": digest(encoded), "bytes": len(encoded)}
    return {
        "pure_helper_slices": audit, "records": records, "outcomes": outcomes,
        "earlier_profile_contract_source_bound": True,
        "producer_return_expression_and_count_premises_bound": True,
        "fixture_limitation": plan["fixture_boundary"],
        "result": plan["expected_fixed_result"],
    }


def write_json(directory, name, value):
    payload = (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True,
                          allow_nan=False) + "\n").encode("ascii")
    with (directory / name).open("xb") as stream:
        stream.write(payload)
    return {"path": name, "bytes": len(payload), "sha256": digest(payload)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=HERE / "inputs")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(args.output.parent.is_dir() and not args.output.exists()
         and not args.output.is_symlink(), "A fresh output directory is required")
    args.output.mkdir()
    program_raw = Path(__file__).read_bytes()
    started = {
        "schema": "p196-reverse-record-handoff-integration-start-v1",
        "program_sha256": digest(program_raw),
        "plan_sha256": PLAN_SHA,
        "original_driver_invocations": 0,
        "fixed_driver_invocations": 0,
        "emitter_invocations": 0,
        "old_control_invocations": 0,
        "proof_invocations": 0,
        "native_queries": 0,
    }
    write_json(args.output, "started.json", started)
    try:
        plan_path = HERE / "plan.json"
        need(plan_path.is_file() and not plan_path.is_symlink(),
             "The frozen local plan is absent")
        plan_raw = plan_path.read_bytes()
        need(digest(plan_raw) == PLAN_SHA, "Frozen plan bytes differ")
        plan = json.loads(plan_raw)
        need(plan["schema"] ==
             "p196-reverse-profile-record-handoff-targeted-integration-plan-v1"
             and plan["status"] == "SOURCE_ONLY_UNEXECUTED",
             "Unexpected source plan")
        need(args.inputs.is_dir() and not args.inputs.is_symlink(),
             "A regular immutable input directory is required")
        input_root = args.inputs.resolve(strict=True)
        texts, trees, actual, paths = {}, {}, {}, {}
        for row in plan["inputs"]:
            name, filename = row["name"], row["filename"]
            need(name not in texts and Path(filename).name == filename
                 and filename not in (".", ".."),
                 "Duplicate or unsafe frozen input")
            path = input_root / filename
            need(path.is_file() and not path.is_symlink()
                 and path.stat().st_size == row["bytes"],
                 "Missing or wrong-size frozen input: " + name)
            raw = path.read_bytes()
            need(digest(raw) == row["sha256"],
                 "Frozen source bytes differ: " + name)
            texts[name] = raw.decode("utf-8")
            trees[name] = ast.parse(texts[name], filename=filename)
            actual[name] = {"filename": filename, "bytes": len(raw),
                            "sha256": digest(raw), "git_blob": row["git_blob"]}
            paths[name] = path
        need(set(texts) == {"driver", "fixed", "adapter", "narrow",
                            "incoming", "collectors", "reachable"},
             "Unexpected source input set")
        source_binding = check_driver_sources(texts, trees, plan)
        record_check = check_records(texts, trees, source_binding, plan)
        for name, path in paths.items():
            need(digest(path.read_bytes()) == actual[name]["sha256"],
                 "A frozen input changed during the new check: " + name)
        need(Path(__file__).read_bytes() == program_raw
             and plan_path.read_bytes() == plan_raw,
             "Program or plan changed during the new check")
        result = {
            "schema": "p196-reverse-record-handoff-integration-result-v1",
            "status": "PASS_EXACT_ORIGINAL_REJECT_FIXED_ACCEPT_RECORD_HANDOFF",
            "program_sha256": digest(program_raw), "plan_sha256": PLAN_SHA,
            "original_commit": plan["original_commit"],
            "fixed_commit": plan["fixed_commit"],
            "original_run": plan["original_run"], "states": plan["states"],
            "inputs": actual, "source_binding": source_binding,
            "record_check": record_check,
            "all_input_program_and_plan_bytes_unchanged": True,
            "execution": {
                "driver_imports": 0, "driver_invocations": 0,
                "full_adapter_imports": 0, "emitter_invocations": 0,
                "learner_instances": 0, "transducer_step_or_finish_calls": 0,
                "proof_guard_invocations": 0, "old_control_invocations": 0,
                "clause_emissions": 0, "ID_allocations": 0,
                "solver_calls": 0, "native_queries": 0,
                "Lean_calls": 0, "proof_replays": 0,
                "artifact_intakes": 0,
                "pure_record_helper_and_expression_checks":
                    "only the source slices listed in record_check",
            },
            "complete_encoding_validated": False,
            "mathematical_claim_added": False,
            "P196": "UNRESOLVED",
        }
        output = write_json(args.output, "result.json", result)
        print(json.dumps({"status": result["status"], "result": output},
                         sort_keys=True), flush=True)
    except BaseException as error:
        failure = {
            "schema": "p196-reverse-record-handoff-integration-failure-v1",
            "status": "FAILED_NEW_RECORD_HANDOFF_CHECK",
            "program_sha256": digest(program_raw), "plan_sha256": PLAN_SHA,
            "error_type": type(error).__name__, "error": str(error),
            "traceback": traceback.format_exc(),
            "complete_encoding_validated": False,
            "P196": "UNRESOLVED",
        }
        write_json(args.output, "failure.json", failure)
        raise


if __name__ == "__main__":
    main()
