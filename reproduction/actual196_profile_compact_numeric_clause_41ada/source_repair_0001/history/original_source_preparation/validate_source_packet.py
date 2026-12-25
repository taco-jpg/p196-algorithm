"""Source/metadata inspection only. No subject module is imported or called."""
import ast
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
checks = []

def need(ok, name):
    checks.append({"check": name, "pass": bool(ok)})
    if not ok:
        raise AssertionError(name)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def read_json(path):
    return json.loads((ROOT / path).read_bytes())

def chain(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        return chain(node.value) + "." + node.attr
    return "other"

def main():
    expected = read_json("expected_source_bytes.json")
    for row in expected["files"]:
        p = ROOT / row["path"]
        raw = p.read_bytes()
        need(len(raw) == row["bytes"], "exact size: " + row["path"])
        need(sha(raw) == row["sha256"], "exact SHA: " + row["path"])
    plan = read_json("endpoint_plan.json")
    lean = (ROOT / plan["source"]).read_text()
    adapter = (ROOT / "profile_compact_numeric_adapter.py").read_text()
    request = read_json("review_request.json")
    need(sha(lean.encode()) == request["source_sha256"], "source request pin")
    need(sha(adapter.encode()) == request["adapter_sha256"], "adapter request pin")
    for field, path in [
        ("semantic_contract_sha256", "semantic_contract.json"),
        ("endpoint_plan_sha256", "endpoint_plan.json"),
        ("import_inventory_sha256", "import_inventory.json"),
        ("reference_inventory_sha256", "reference_inventory.json"),
        ("controls_plan_sha256", "new_family_controls_plan.unbound.json")]:
        need(sha((ROOT / path).read_bytes()) == request[field], "named file digest: " + field)
    need(re.findall(r"^import (\S+)$", lean, re.M) == plan["direct_imports"],
         "one exact accepted Compact import")
    printed = re.findall(r"^#print axioms (\w+)$", lean, re.M)
    public = re.findall(r"^theorem (\w+)", lean, re.M)
    need([plan["namespace"] + "." + s for s in printed] == plan["endpoints"],
         "six exact ordered audit names")
    need(public == printed and len(public) == 6, "six public endpoints only")
    need(not re.search(r"^\s*(?:axiom|unsafe)\b|\b(?:sorry|admit|native_decide)\b", lean, re.M),
         "no forbidden Lean proof escape")
    inventory = read_json("import_inventory.json")
    original = read_json("references/compact_original84_import_inventory.json")
    need(inventory["modules"][:-1] == original["modules"], "all original 84 rows unchanged")
    need(len(inventory["modules"]) == 85, "85 dependency rows")
    modules = {r["module"]: r for r in inventory["modules"]}
    need(len(modules) == 85, "85 distinct dependency modules")
    for name, row in modules.items():
        need(all(i in modules for i in row["direct_p196_imports"]), "closed imports: " + name)
    reached = set()
    def visit(name):
        if name in reached:
            return
        reached.add(name)
        for parent in modules[name]["direct_p196_imports"]:
            visit(parent)
    visit(plan["direct_imports"][0])
    need(reached == set(modules), "exact transitive import closure without extras")
    compact = read_json("references/compact_full_acceptance.json")
    last = inventory["modules"][-1]
    need(compact["full_kernel_acceptance"] is True and compact["endpoint_count"] == 2,
         "genuine accepted Compact parent")
    for key in ["source_sha256", "source_git_blob", "object_sha256", "object_git_blob", "object_bytes"]:
        need(last[key] == compact[key], "accepted Compact identity: " + key)
    need(not any(n.endswith("ProfileCompactClauseCharacterization") for n in modules),
         "pending family theorem excluded")
    table = read_json("references/native/incoming_profile_proof_quotient_table.json")
    table_lean = (ROOT / "references/lean/IncomingProfileQuotientTable.lean.txt").read_text()
    literal = re.search(r"private def routeRowsCached[^\n]*:=\s*(\[[\s\S]*?\])\n", table_lean)
    need(literal is not None, "retained accepted cached-route literal located")
    route_literal = json.loads(json.dumps(ast.literal_eval(literal.group(1))))
    need(route_literal == table["routes"], "all ordered JSON routes equal accepted Lean literal")
    need(len(route_literal) == 314, "original route count")
    need(sum(len(row[1][0]) for row in route_literal) == 503, "original route/source memberships")
    parent_route = ast.parse((ROOT / "references/native/profile_rc_route_projection_adapter.py").read_text())
    parent_constants = {}
    for item in parent_route.body:
        if isinstance(item, ast.Assign) and len(item.targets) == 1 and isinstance(item.targets[0], ast.Name):
            if item.targets[0].id in {"REPRESENTATIVES", "QUOTIENT_ROWS_SHA"}:
                parent_constants[item.targets[0].id] = ast.literal_eval(item.value)
    need(tuple(table["representative_map"]) == parent_constants["REPRESENTATIVES"],
         "exact original representative map")
    need(table["canonical_quotient_rows_sha256"] == parent_constants["QUOTIENT_ROWS_SHA"],
         "canonical quotient table identity")
    tree = ast.parse(adapter)
    functions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    constants = {node.targets[0].id: ast.literal_eval(node.value) for node in tree.body
                 if isinstance(node, ast.Assign) and len(node.targets) == 1
                 and isinstance(node.targets[0], ast.Name) and isinstance(node.value, ast.Constant)}
    need(constants["NATIVE_ENABLEMENT"] is None, "frozen append gate remains null")
    need(constants["TABLE_SHA256"] == sha((ROOT / "references/native/incoming_profile_proof_quotient_table.json").read_bytes()),
         "adapter exact table digest constant")
    for constant, path in [
        ("ROUTE_SHA256", "references/native/profile_rc_route_projection_adapter.py"),
        ("PROFILE_SHA256", "references/native/incoming_profile_adapter.py"),
        ("NARROW_SHA256", "references/native/inactive_profile_adapter.py"),
        ("ICE_SOURCE_SHA256", "references/ice_sat.py.txt"),
        ("COMPACT_SOURCE_SHA256", "references/lean/ProfileCompactTransitionSeparator.lean.txt"),
        ("COMPACT_ACCEPTANCE_SHA256", "references/compact_full_acceptance.json")]:
        need(constants[constant] == sha((ROOT / path).read_bytes()), "adapter named file digest: " + constant)
    for name in ["prepare_compact_transition_clause", "append_compact_transition_clause_once"]:
        need([a.arg for a in functions[name].args.kwonlyargs] ==
             ["closure_record", "reference_delta", "pivot", "closed_cells", "reference_model"],
             "keyword-only complete data: " + name)
    calls = [chain(n.func) for n in ast.walk(tree) if isinstance(n, ast.Call)]
    need(not any(c.rsplit(".", 1)[-1] in {"id", "d", "onehot", "refine", "solve", "new_var",
                                       "eval", "exec", "compile", "__import__"} for c in calls),
         "no allocator, old d emitter, solver or dynamic execution calls")
    prepare_calls = [chain(n.func) for n in ast.walk(functions["prepare_compact_transition_clause"])
                     if isinstance(n, ast.Call)]
    need("learner.clause" not in prepare_calls, "builder has no clause append")
    append = functions["append_compact_transition_clause_once"]
    body = append.body[1:]
    need(isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Call)
         and chain(body[0].value.func) == "need"
         and ast.unparse(body[0].value.args[0]) == "NATIVE_ENABLEMENT is not None",
         "first append action refuses unbound source")
    mutation_lines = [n.lineno for n in ast.walk(append) if isinstance(n, ast.Assign)
                      and any(chain(t) == "learner._compact_transition_clause_started" for t in n.targets)]
    append_lines = [n.lineno for n in ast.walk(append) if isinstance(n, ast.Call) and chain(n.func) == "learner.clause"]
    need(len(mutation_lines) == len(append_lines) == 1 and mutation_lines[0] < append_lines[0],
         "started marker precedes the sole prospective append")
    need(not any(isinstance(n, ast.Assign) and any(chain(t) == "learner._compact_transition_clause_started" for t in n.targets)
                 and isinstance(n.value, ast.Constant) and n.value.value is False for n in ast.walk(tree)),
         "partial-failure marker never cleared")
    ice = ast.parse((ROOT / "references/ice_sat.py.txt").read_text())
    learner = next(n for n in ice.body if isinstance(n, ast.ClassDef) and n.name == "Learner")
    methods = {n.name: n for n in learner.body if isinstance(n, ast.FunctionDef)}
    ret = next(n for n in methods["d"].body if isinstance(n, ast.Return))
    need(isinstance(ret.value, ast.Call) and chain(ret.value.func) == "self.v"
         and [ast.unparse(a) for a in ret.value.args] == ["'d'", "q", "p", "r"],
         "original learner exact d key coordinates")
    clause_calls = [chain(n.func) for n in ast.walk(methods["clause"]) if isinstance(n, ast.Call)]
    need("self.solver.add_clause" in clause_calls and "self.cnf.append" in clause_calls,
         "original clause method explains the two preserved stores")
    semantic = read_json("semantic_contract.json")
    need(all(value is None for value in semantic["actual"].values()), "all future actual receipts null")
    need(semantic["numeric_clause"]["native_N36_prospective_literals"] == 1 + 19*36,
         "prospective 685-literal arithmetic only")
    need(semantic["numeric_clause"]["observed_emissions"] == 0, "no observed emission asserted")
    result = {
        "schema": "p196-compact-numeric-source-metadata-validation-v1",
        "status": "PASS_SOURCE_METADATA_ONLY", "not_an_independent_review": True,
        "checks": checks, "check_count": len(checks),
        "input_files": len(expected["files"]),
        "source_sha256": request["source_sha256"], "adapter_sha256": request["adapter_sha256"],
        "python_AST_parse_only": True, "literal_data_parse_only": True, "Lean_parser_invocations": 0,
        "subject_imports": 0, "adapter_calls": 0, "producer_calls": 0, "emissions": 0,
        "compiler_calls": 0, "checker_calls": 0, "solver_calls": 0, "native_query_calls": 0
    }
    out = ROOT / "metadata_validation.json"
    with out.open("x", encoding="utf-8") as f:
        f.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "checks": len(checks), "subject_calls": 0}))

if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        out = ROOT / "history" / "metadata_validation_failure_0001.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("x", encoding="utf-8") as f:
            f.write(json.dumps({"status": "METADATA_CHECK_FAILED", "exception_type": type(exc).__name__,
                                "message": str(exc), "checks": checks, "subject_calls": 0},
                               indent=2, sort_keys=True) + "\n")
        raise
