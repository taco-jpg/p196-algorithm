"""Static source/metadata checks only; no retained controller or proof execution."""
import ast
import hashlib
import json
from pathlib import Path
import re
import textwrap

ROOT = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name):
    return json.loads((ROOT / name).read_text())
def need(ok, msg):
    if not ok:
        raise AssertionError(msg)
def functions(node, prefix=""):
    result = {}
    for child in ast.iter_child_nodes(node):
        if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
            name = prefix + child.name
            result[name] = ast.dump(child, include_attributes=False)
            result.update(functions(child, name + "."))
        else:
            result.update(functions(child, prefix))
    return result
def inverse(name, oldname, substitutions):
    new = (ROOT / name).read_text()
    old = (ROOT / oldname).read_text()
    rows = read(substitutions)["substitutions"]
    restored = new
    for row in reversed(rows):
        count = row.get("count", 1)
        need(restored.count(row["after"]) == count, "inverse occurrence: " + name)
        restored = restored.replace(row["after"], row["before"])
    need(restored == old, "inverse source identity: " + name)
    return len(rows)

controller = ROOT / "run_gate.py"
old_controller = ROOT / "prior_two/run_gate.py"
new_ast = ast.parse(controller.read_text())
old_ast = ast.parse(old_controller.read_text())
helper_ast = ast.parse((ROOT / "prior_k3_imports.py").read_text())
old_functions, new_functions = functions(old_ast), functions(new_ast)
need(set(old_functions) == set(new_functions), "controller function set changed")
changed = sorted(n for n in old_functions if old_functions[n] != new_functions[n])
need(changed == ["bind_imports", "global_project_search_path", "main", "preflight"],
     "unexpected controller function delta")
need("main.stage" in new_functions and old_functions["main.stage"] == new_functions["main.stage"],
     "native stage implementation changed")
need(old_functions["limits"] == new_functions["limits"], "native limits implementation changed")
need(not any(isinstance(n, (ast.Import, ast.ImportFrom)) and
             any(x.name.split(".")[0] in {"subprocess", "ctypes", "socket"} for x in getattr(n, "names", []))
             for n in ast.walk(helper_ast)), "new helper imports an execution primitive")
need(not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in
             {"eval", "exec", "compile", "__import__"} for n in ast.walk(helper_ast)),
     "new helper contains dynamic code execution")
controller_count = inverse("run_gate.py", "prior_two/run_gate.py", "CONTROLLER_SUBSTITUTIONS.json")
workflow_count = inverse("WORKFLOW.yml", "prior_two/WORKFLOW.yml", "WORKFLOW_SUBSTITUTIONS.json")
workflow = (ROOT / "WORKFLOW.yml").read_text()
embedded = re.findall(r"(?ms)^\s*python3 - <<'PY'\n(.*?)^\s*PY\n", workflow)
need(len(embedded) == 3, "workflow Python block count")
for block in embedded:
    ast.parse(textwrap.dedent(block))
need("contents: read" in workflow and "actions: read" in workflow and "contents: write" not in workflow,
     "workflow permissions")
need("prior_k3_imports.py" in workflow and "P196_K3_PRIOR_TWO_ROOT" in workflow,
     "accepted-two custody route absent")
need(not (ROOT / ".github").exists(), "active workflow staged in inactive packet")
target = "P196.Direct196Nongrowth.K3NotNinePredecessorRefinement"
source = ROOT / "sources/K3NotNinePredecessorRefinement.lean.txt"
audit = ROOT / "audits/K3NotNinePredecessorRefinement.lean.txt"
need(sha(source) == "058d38835d023de612877dfb13bf07908fb84960afbda27360db7382d24bc10c"
     and source.stat().st_size == 10478, "original predecessor bytes")
need(sha(audit) == "7836878660e25d135b2a8f918b7bc1f11007ab8e909c07ac9499332a62aeb8ab"
     and audit.stat().st_size == 1685, "original full-type audit bytes")
closure = read("EXACT_SOURCE_CLOSURE.json")
old_closure = read("prior_two/EXACT_SOURCE_CLOSURE.json")
graph = closure["graph"]
need(graph == dict(old_closure["graph"], **{
     target: ["P196.Direct196Nongrowth.K3NotNineForwardRefinement"]}),
     "source graph delta exceeds predecessor edge")
project = lambda n: n.startswith(("P196.", "P196Research13."))
seen, active = set(), set()
def visit(name):
    need(name in graph and name not in active, "missing/cyclic project source")
    if name in seen:
        return
    active.add(name)
    for dep in graph[name]:
        if project(dep):
            visit(dep)
    active.remove(name)
    seen.add(name)
visit(target)
need(len(seen) == len(graph) == 215 and
     set(closure["accepted_import_names"]) == seen - {target} and
     closure["required_accepted_imports"] == 214, "exact 214-import closure")
pending = read("PRIOR_K3_INPUTS.json")
need(pending["enabled"] is False and pending["custody_bound"] is False and
     pending["authority"]["run_id"] is None and pending["authority"]["job_id"] is None and
     all(r["object"]["sha256"] is None and r["object"]["bytes"] is None for r in pending["imports"]),
     "unobserved acceptance/object data were filled")
need(pending["new_native_commands_permitted"] == 0 and
     all(r["trace"] is None and r["replay_key"] is None for r in pending["imports"]),
     "prior-two proof execution or ledger key introduced")
need(read("PRIOR_TWO_ACTUAL_REVIEW.json")["status"].startswith("PENDING"),
     "unobserved actual review claimed")
reuse = read("SOURCE_REUSE.json")["files"]
oldpins = read("prior_two/gate_pins.json")
need(len(reuse) == 100 and all(r["sha256"] == oldpins["files"][r["path"]] for r in reuse),
     "old source-reuse map changed")
for name in ["restore_imports.py", "additional_imports.py", "consumer_runtime_hydrate.py",
             "accepted_imports.json", "dependency_bindings.json", "runtime_manifest.json",
             "ADDITIONAL_INPUTS.json"]:
    if (ROOT / name).exists():
        need(sha(ROOT / name) == oldpins["files"][name], "reused body changed: " + name)
receipt = {
    "status": "PASS_STATIC_SOURCE_BINDINGS_ONLY",
    "controller_sha256": sha(controller),
    "prior_k3_helper_sha256": sha(ROOT / "prior_k3_imports.py"),
    "workflow_sha256": sha(ROOT / "WORKFLOW.yml"),
    "audit_script_sha256": sha(Path(__file__)),
    "controller_inverse_substitutions": controller_count,
    "workflow_inverse_substitutions": workflow_count,
    "controller_changed_functions": changed,
    "unchanged_controller_functions": len(old_functions) - len(changed),
    "native_stage_and_limits_ast_identical": True,
    "embedded_workflow_python_ast_blocks": len(embedded),
    "new_helper_ast_parsed_without_import_or_execution": True,
    "source_graph_nodes": 215,
    "prior_imports": 214,
    "source_sha256": sha(source),
    "full_type_audit_sha256": sha(audit),
    "original_reuse_records": 100,
    "prior_k3_acceptance_and_object_custody_pending": True,
    "mathematical_or_runtime_execution_performed": False,
    "artifact_acquisitions": 0,
    "active_workflow_or_ref_actions": 0,
    "theorem_acceptance_claimed": False
}
(ROOT / "STATIC_BINDING_CHECKS.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
