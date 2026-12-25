#!/usr/bin/env python3
"""Inspect only new source bytes, Python syntax, and JSON metadata."""
import ast, hashlib, json
from pathlib import Path
P = Path(__file__).parent
checks = []
def check(name, ok):
    checks.append({"name": name, "pass": bool(ok)})
    if not ok:
        raise RuntimeError(name)
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
expected = json.loads((P / "expected_source_bytes.json").read_bytes())
for row in expected["files"]:
    raw = (P / row["path"]).read_bytes()
    check("bytes:" + row["path"], len(raw) == row["bytes"] and digest(raw) == row["sha256"])
programs = ["require_actual_dependencies.py", "run_first_compile.py", "restore_inputs.py",
            "install_new_source.py", "print_retained_diagnostics.py",
            "compile_source/harness/compile_new_module.py"]
trees = {}
for name in programs:
    trees[name] = ast.parse((P / name).read_text(), filename=name)
    check("syntax:" + name, True)
plan = json.loads((P / "plan.json").read_bytes())
request = json.loads((P / "review_request.json").read_bytes())
contract = json.loads((P / "compile_source/first_compile_contract.json").read_bytes())
inventory = json.loads((P / "compile_source/harness/import_inventory.json").read_bytes())
inputs = json.loads((P / "compile_source/harness/execution_inputs.json").read_bytes())
requirements = json.loads((P / "requirements.json").read_bytes())
original = json.loads((P / "history/accepted_compact_official/requirements.json").read_bytes())
source_inventory = json.loads((P / "history/source_preparation/import_inventory.json").read_bytes())
review = json.loads((P / "compile_source/independent_source_API_review.json").read_bytes())
boundary = json.loads((P / "history/source_preparation/endpoint_plan.json").read_bytes())
binding = json.loads((P / "dependency_binding.json").read_bytes())
paths = {r["path"]: r["sha256"] for r in inputs["protected_files"]}
destinations = {r["path"]: r for r in requirements["destinations"]}
check("exact boundary counts", len(paths) == len(inputs["protected_files"]) == len(destinations) == 1797 and len(requirements["contents"]) == 1178)
check("same protection map", paths == {p: r["sha256"] for p, r in destinations.items()})
for row in original["destinations"]:
    check("original destination:" + row["path"], destinations[row["path"]] == row)
for key, item in original["contents"].items():
    check("original content locator:" + key, requirements["contents"][key] == item)
for row in requirements["destinations"]:
    item = requirements["contents"][row["content_key"]]
    check("destination-content:" + row["path"], row["sha256"] == row["content_key"] == item["sha256"] and row["bytes"] == item["bytes"])
check("original runtime artifacts", requirements["runtime"] == original["runtime"] and requirements["artifacts"] == original["artifacts"])
runtime = requirements["new_runtime_destination"]
check("fresh runtime disjoint", not any(p == runtime or p.startswith(runtime + "/") for p in paths))
check("source review schema", review["status"] == "PASS_PROFILE_LOCALIZED_COMPACT_SEPARATOR_SOURCE_API" and review["accepted_imports"] == 85 and review["target_closure"] == 86 and review["endpoint_count"] == 4 and review["source_calls"] == 0 and review["execution_authorized"] is False)
check("reviewed source unchanged", digest((P / "compile_source/ProfileLocalizedCompactSeparator.lean.txt").read_bytes()) == review["source_sha256"] == plan["source_sha256"])
check("original source inventory schema", source_inventory["schema"] == "p196-localized-compact-separator-import-inventory-v1" and source_inventory["status"] == "ACCEPTED_CUSTODY_SOURCE_ONLY" and source_inventory["accepted_dependencies"] == 85 and source_inventory["target_closure"] == 86 and source_inventory["target_compiles"] == 0)
check("exact original 85 rows", inventory["modules"] == source_inventory["modules"] and len(inventory["modules"]) == 85)
rows = {r["module"]: r for r in inventory["modules"]}
reached, todo = set(), list(inventory["direct_p196_imports"])
while todo:
    name = todo.pop()
    if name in reached:
        continue
    check("import closure:" + name, name in rows)
    reached.add(name)
    todo.extend(rows[name]["direct_p196_imports"])
check("exact transitive graph", reached == set(rows) and len(reached) == 85 and inventory["module"] not in reached)
check("single actual parent", set(binding["groups"]) == {"compact"})
check("four exact endpoints", plan["module_count"] == 1 and plan["endpoint_count"] == 4 and plan["endpoints"] == contract["endpoints"] == boundary["endpoints"])
check("strict bounds", plan["first_timeout_seconds"] == 60 and plan["per_attempt_maximum_seconds"] == 1200 and plan["address_space_limit_bytes"] == 8589934592 and plan["lean_threads"] == 1 and plan["stack_kib"] == 262144)
for key in ["first_compile_run_id", "first_compile_job_id", "first_compile_source_commit", "first_compile_artifact_id",
            "actual_compile_receipt", "actual_object", "actual_compiled_only_report", "independent_hosted_review_sha256"]:
    check("future-null:" + key, plan[key] is None)
pins = {"plan_sha256": "plan.json", "coordinator_sha256": "run_first_compile.py",
        "restorer_sha256": "restore_inputs.py", "installer_sha256": "install_new_source.py",
        "requirements_sha256": "requirements.json", "harness_sha256": "compile_source/harness/compile_new_module.py",
        "execution_inputs_sha256": "compile_source/harness/execution_inputs.json", "workflow_sha256": "workflow.yml.draft",
        "dependency_guard_sha256": "require_actual_dependencies.py", "dependency_binding_sha256": "dependency_binding.json",
        "compile_contract_sha256": "compile_source/first_compile_contract.json", "acceptance_contracts_sha256": "acceptance_contracts.json"}
for key, name in pins.items():
    actual = digest((P / name).read_bytes())
    check("request pin:" + key, request["expected"][key] == actual)
    if key in plan:
        check("plan pin:" + key, plan[key] == actual)
named = {"run_first_compile.py": {"PLAN_SHA": "plan.json"},
         "restore_inputs.py": {"REQUIREMENTS_SHA": "requirements.json"},
         "require_actual_dependencies.py": {"BOUNDARY_SHA": "history/source_preparation/endpoint_plan.json",
            "INVENTORY_SHA": "history/accepted_compact_compile/import_inventory.json",
            "IMPORT_PINS_SHA": "history/source_preparation/import_inventory.json",
            "BASE_REQUIREMENTS_SHA": "history/accepted_compact_official/requirements.json",
            "SOURCE_REVIEW_SHA": "compile_source/independent_source_API_review.json"}}
for name, pairs in named.items():
    constants = {node.targets[0].id: node.value.value for node in trees[name].body
                 if isinstance(node, ast.Assign) and len(node.targets) == 1
                 and isinstance(node.targets[0], ast.Name) and isinstance(node.value, ast.Constant)}
    for key, path in pairs.items():
        check("named file literal:" + name + ":" + key, constants[key] == digest((P / path).read_bytes()))
source_raw = (P / "compile_source/ProfileLocalizedCompactSeparator.lean.txt").read_bytes()
parent_inventory = json.loads((P / "history/parent_source_inventory.json").read_bytes())
check("source byte counts agree", len(source_raw) == plan["source_bytes"] == contract["source_bytes"] == boundary["source_bytes"] == review["source_bytes"] == inventory["source_bytes"] == inputs["source_bytes"] == 6302)
check("parent source inventory count", plan["parent_source_files"] == len(parent_inventory["files"]) == 12)
check("parent source inventory identity", plan["compile_preparation_commit"] == parent_inventory["commit"] == review["reviewed_commit"] and plan["parent_source_prefix"] == parent_inventory["prefix"] and plan["parent_source_inventory_sha256"] == digest((P / "history/parent_source_inventory.json").read_bytes()))
coordinator = (P / "run_first_compile.py").read_text()
check("exact final manifest schema contract", "manifest['schema'] == '" + expected["required_manifest_schema"] + "'" in coordinator)
check("exact source inventory schema consumer", "source_inventory['schema'] == '" + source_inventory["schema"] + "'" in (P / "require_actual_dependencies.py").read_text())
check("exact original endpoint schema consumer", "boundary['schema'] == '" + boundary["schema"] + "'" in (P / "require_actual_dependencies.py").read_text())
check("required byte totals", requirements["required_bytes"] == sum(r["bytes"] for r in requirements["destinations"]) and requirements["unique_bytes"] == sum(r["bytes"] for r in requirements["contents"].values()))
check("direct source import", [line.split("import ", 1)[1] for line in source_raw.decode().splitlines() if line.startswith("import P196.")] == inventory["direct_p196_imports"])
check("four original axiom print declarations", [line.split("#print axioms ", 1)[1] for line in source_raw.decode().splitlines() if line.startswith("#print axioms ")] == [name.rsplit(".", 1)[1] for name in plan["endpoints"]])
check("source compile-copy rows", all((P / "compile_source" / r["path"]).stat().st_size == r["bytes"] and digest((P / "compile_source" / r["path"]).read_bytes()) == r["sha256"] for r in plan["compile_source_files"]))
check("inline installer contract pin", contract["schema"] in (P / "install_new_source.py").read_text() and digest((P / "compile_source/first_compile_contract.json").read_bytes()) in (P / "install_new_source.py").read_text())
check("inline harness input pin", digest((P / "compile_source/harness/execution_inputs.json").read_bytes()) in (P / "compile_source/harness/compile_new_module.py").read_text())
def literal_path(node):
    if isinstance(node, ast.Name):
        return node.id, []
    if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, str):
        parent = literal_path(node.value)
        if parent is not None:
            return parent[0], parent[1] + [node.slice.value]
    return None
values = {"plan": plan, "boundary": boundary, "source_inventory": source_inventory, "source_review": review,
          "binding": binding, "contracts": json.loads((P / "acceptance_contracts.json").read_bytes()),
          "inventory": inventory, "inputs": inputs, "requirements": requirements,
          "original": json.loads((P / "history/accepted_compact_compile/import_inventory.json").read_bytes())}
guard_function = next(n for n in trees["require_actual_dependencies.py"].body if isinstance(n, ast.FunctionDef) and n.name == "require_dependencies")
seen_accesses = set()
for node in ast.walk(guard_function):
    path = literal_path(node)
    if path is None or not path[1] or path[0] not in values:
        continue
    marker = path[0] + "." + ".".join(path[1])
    if marker in seen_accesses:
        continue
    seen_accesses.add(marker)
    value = values[path[0]]
    for key in path[1]:
        check("guard literal field:" + marker + ":" + key, isinstance(value, dict) and key in value)
        value = value[key]
role_paths = {"compile_harness": "compile_source/harness/compile_new_module.py",
              "dependency_guard": "require_actual_dependencies.py", "installer": "install_new_source.py",
              "restorer": "restore_inputs.py", "bounded_stdout_printer": "print_retained_diagnostics.py",
              "workflow": "workflow.yml.draft", "coordinator": "run_first_compile.py"}
for file in sorted((P / "derivations").glob("*.json")):
    data = json.loads(file.read_bytes())
    if "edits" not in data:
        check("unchanged helper declarations", data["function_count"] == 33 and all(r["byte_equal"] is True for r in data["functions"]))
        continue
    path = role_paths[file.stem]
    old = (P / "history/parent_operations" / path).read_text()
    current = (P / path).read_text()
    check("derivation parent pin:" + path, digest(old.encode()) == data["parent_sha256"])
    forward = old
    for edit in data["edits"]:
        check("forward occurrence:" + path, forward.count(edit["old"]) == edit["count"])
        forward = forward.replace(edit["old"], edit["new"])
    check("forward exact:" + path, forward == current)
    inverse = current
    for edit in reversed(data["edits"]):
        check("inverse occurrence:" + path, inverse.count(edit["new"]) == edit["count"])
        inverse = inverse.replace(edit["new"], edit["old"])
    check("inverse exact:" + path, inverse == old and data["inverse_exact"] is True and data["subject_execution_calls"] == 0 and digest(current.encode()) == data["source_sha256"])
report = {"schema": "p196-localized-compact-source-preparation-validation-v1",
          "status": "SOURCE_METADATA_AND_SYNTAX_PASS", "checks": checks, "check_count": len(checks),
          "new_python_sources_parsed_as_data": len(trees), "Lean_compiler_calls": 0,
          "subject_imports": 0, "subject_program_calls": 0, "restorations": 0, "compiler_calls": 0,
          "checker_calls": 0, "adapter_calls": 0, "controls": 0, "native_queries": 0}
out = P / "metadata_validation.json"
with out.open("x") as stream:
    json.dump(report, stream, indent=2)
    stream.write("\n")
print(json.dumps({"status": report["status"], "checks": len(checks), "source_AST_parses": len(trees),
                  "subject_calls": 0, "report_sha256": digest(out.read_bytes())}))
