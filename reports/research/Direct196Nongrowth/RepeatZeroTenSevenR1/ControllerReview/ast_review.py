#!/usr/bin/env python3
"""Independent syntax/structural/data review. No supplied Python module is executed."""
import ast
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath
import sys

data = json.load(sys.stdin)
checks = []
def check(name, ok, detail=None):
    row = {"id": name, "pass": bool(ok)}
    if detail is not None:
        row["detail"] = detail
    checks.append(row)
    if not ok:
        raise AssertionError(name)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def functions(tree):
    answer = {}
    def visit(nodes, prefix=""):
        for node in nodes:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                answer[prefix + node.name] = node
            elif isinstance(node, ast.ClassDef):
                visit(node.body, prefix + node.name + ".")
    visit(tree.body)
    return answer

def exact_node(a, b):
    return ast.dump(a, include_attributes=False) == ast.dump(b, include_attributes=False)

trees = {}
for name, body in data["current"].items():
    trees[name] = ast.parse(body, filename=name)
    check("actual_python_ast:" + name, True)
base_trees = {name: ast.parse(body, filename="original/" + name)
              for name, body in data["baseline"].items()}
base_trees["source_authority_binding.py"] = ast.parse(data["original_source_adapter"])
unchanged = ["successor_gate.py", "consumer_runtime_hydrate.py", "lean_source.py",
             "accepted_context_binding.py"]
unchanged_count = 0
for name in unchanged:
    check("whole_protected_python:" + name, data["current"][name] == data["baseline"][name])
    current, previous = functions(trees[name]), functions(base_trees[name])
    check("protected_function_set:" + name, set(current) == set(previous))
    for fn in current:
        check("protected_function_ast:" + name + ":" + fn, exact_node(current[fn], previous[fn]))
        unchanged_count += 1

pairs = [("ten_seven_retry_gate.py", "whole_parent_fifteen_gate.py", {"main"}),
         ("prepare_ten_seven_retry.py", "prepare_whole_parent_fifteen.py", {"main"}),
         ("export_console_evidence.py", "export_console_evidence.py", set()),
         ("save_job_outcomes.py", "save_job_outcomes.py", {"main"}),
         ("source_authority_binding.py", "source_authority_binding.py", {"expected_audit", "validate_sources"})]
changed_functions = []
for name, old_name, permitted in pairs:
    now, old = functions(trees[name]), functions(base_trees[old_name])
    check("inherited_function_membership:" + name, set(now) == set(old))
    for fn in now:
        if fn not in permitted:
            check("inherited_function_ast:" + name + ":" + fn, exact_node(now[fn], old[fn]))
            unchanged_count += 1
        elif not exact_node(now[fn], old[fn]):
            changed_functions.append({"file": name, "function": fn})
    check("only_listed_changed_functions:" + name,
          {fn for fn in now if not exact_node(now[fn], old[fn])} <= permitted)

for name in ("source_authority_binding.py", "native15_prefix_binding.py"):
    tree = trees[name]
    imports = []
    for node in tree.body:
        if isinstance(node, ast.Import):
            imports.extend(alias.name for alias in node.names)
        else:
            check("new_adapter_top_level_data_or_definition:" + name + ":" + str(node.lineno),
                  isinstance(node, (ast.FunctionDef, ast.Assign))
                  or isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant)
                  and isinstance(node.value.value, str))
    check("new_adapter_only_hashlib_json:" + name, imports == ["hashlib", "json"])
    forbidden = {"exec", "eval", "compile", "open", "__import__", "getattr", "setattr",
                 "system", "Popen", "run", "request", "urlopen", "write_text", "write_bytes"}
    calls = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            leaf = node.func.id if isinstance(node.func, ast.Name) else (
                node.func.attr if isinstance(node.func, ast.Attribute) else "<dynamic>")
            calls.append(leaf)
    check("new_adapter_no_execution_or_io_calls:" + name, not (set(calls) & forbidden)
          and "<dynamic>" not in calls)

control = json.loads(data["control_raw"])
def constants(tree):
    result = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                result[node.targets[0].id] = ast.literal_eval(node.value)
            except (ValueError, TypeError):
                pass
    return result
driver = constants(trees["ten_seven_retry_gate.py"])
preparer = constants(trees["prepare_ten_seven_retry.py"])
check("actual_ast_single_new_module", driver["MODULES"] == preparer["MODULES"]
      == [row["module"] for row in control["modules"]] and len(driver["MODULES"]) == 1)
check("actual_ast_endpoint_counts", driver["COUNTS"] == preparer["COUNTS"] == [1])
check("actual_ast57_old_disjoint", driver["OLD_MODULES"] == preparer["OLD_MODULES"]
      and len(driver["OLD_MODULES"]) == len(set(driver["OLD_MODULES"])) == 57
      and driver["OLD_MODULES"] == driver["BASE_OLD_MODULES"] + driver["PREFIX_MODULES"]
      and set(driver["MODULES"]).isdisjoint(driver["OLD_MODULES"]))
check("actual_ast_copy_dependency_sets", set(driver["OLD_MODULES"]) == set(control["dependencies"])
      and len(driver["BASE_OLD_MODULES"]) == 43 and len(driver["PREFIX_MODULES"]) == 14)
check("actual_ast_authority_pins",
      driver["BINDING_PINS"] == {"accepted_imports": control["accepted_imports"]["spec"],
                                 "source_authorities": control["source_authorities"]["spec"],
                                 "accepted_prefix": control["accepted_prefix"]["spec"]})
check("actual_ast_source_authority_binding",
      all(all(control["source_origins"][name][k] == v for k, v in authority.items())
          for name, authority in driver["SOURCE_AUTHORITIES"].items()))
prefix_constants = constants(trees["native15_prefix_binding.py"])
check("actual_ast_original_constants", prefix_constants["ORIGINAL_HEAD"] == "5f4d64d5b56c921a2e21beba0ed86e087d231f70"
      and prefix_constants["ORIGINAL_RUN"] == "51948832002" and prefix_constants["ORIGINAL_JOB"] == 160615882341)
check("actual_ast_original_limits", prefix_constants["LIMITS"] ==
      {"cpu_seconds": 1200, "memory_bytes": 8589934592, "wall_seconds": 1200})
ordered = copy.deepcopy(control)
ordered["files"] = {path: control["files"][path] for path in sorted(control["files"], key=PurePosixPath)}
raw = (json.dumps(ordered, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
check("actual_python_component_sort_exact_bytes", raw == data["control_raw"].encode("utf-8"))
check("actual_python_prepared_control_pin", pin(raw) == data["control_pin"])

current_driver = data["current"]["ten_seven_retry_gate.py"]
previous_driver = data["baseline"]["whole_parent_fifteen_gate.py"]
start = '            records.append(h.run_stage("compile",'
end = '            axioms = h.parse_axioms'
current_span = current_driver[current_driver.index(start):current_driver.index(end)]
old_span = previous_driver[previous_driver.index(start):previous_driver.index(end)]
check("actual_literal_native_span_exact", current_span == old_span)
helper_fn = functions(trees["successor_gate.py"])["run_stage"]
helper_lines = data["current"]["successor_gate.py"].splitlines(keepends=True)
run_stage_raw = "".join(helper_lines[helper_fn.lineno - 1:helper_fn.end_lineno])
report = {"schema": "p196-support-ten-seven-controller-independent-python-ast-v1",
          "status": "PASS_AST_AND_SERIALIZATION_NO_PAYLOAD_EXECUTION",
          "python_version": sys.version.split()[0], "checks": checks, "check_count": len(checks),
          "unchanged_function_count": unchanged_count, "changed_functions": changed_functions,
          "native_span": pin(current_span.strip().encode("utf-8")),
          "run_stage": pin(run_stage_raw.encode("utf-8")),
          "prepared_control": pin(raw),
          "qualification": "Only ast.parse, ast.literal_eval and JSON serialization were used on supplied Python text. No supplied module, validator, preparer, driver, compiler, checker, network or ref function was executed. No binary bodies were read or fabricated.",
          "payload_executions": 0, "native_processes": 0, "provider_original_acquisitions": 0,
          "ref_mutations": 0}
output = Path(sys.argv[1])
output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
print(json.dumps({"status": report["status"], "checks": len(checks),
                  "unchanged_functions": unchanged_count, "control": report["prepared_control"]}))
