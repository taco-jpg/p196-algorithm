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
check("source review schema", review["status"] == "PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_SOURCE_API" and review["accepted_dependency_modules"] == 85 and review["target_closure"] == 86 and review["endpoint_count"] == 6 and review["target_calls"] == 0)
check("reviewed source unchanged", digest((P / "compile_source/ProfileCompactNumericClause.lean.txt").read_bytes()) == review["source_sha256"] == plan["source_sha256"])
check("original source inventory schema", source_inventory["schema"] == "p196-compact-numeric-clause-source-import-inventory-v1" and source_inventory["status"] == "SOURCE_ONLY_ORIGINAL_ACCEPTED_CLOSURE" and source_inventory["pending_family_theorem_imported"] is False)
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
check("six exact endpoints", plan["module_count"] == 1 and plan["endpoint_count"] == 6 and plan["endpoints"] == contract["endpoints"] == boundary["endpoints"])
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
for p in sorted((P / "derivations").glob("*.json")):
    data = json.loads(p.read_bytes())
    check("derivation exact declaration:" + p.name, data["inverse_exact"] is True and data["subject_execution_calls"] == 0)
report = {"schema": "p196-compact-numeric-source-preparation-validation-v1",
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
