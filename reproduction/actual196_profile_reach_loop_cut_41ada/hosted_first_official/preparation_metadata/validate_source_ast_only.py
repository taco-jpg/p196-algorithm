import ast, hashlib, json
from pathlib import Path
ROOT = Path('/workspace/scratch/41adaf5a294f/loop_cut_first_official_preparation_0001/hosted_source')
PINS = {"run_first_official.py":"99640bb193c4c295517ed7fc0790fc95eaf9e631465eda5965a8ef0345a9e367","restore_inputs.py":"33ba159840c81d19df080e627c9cce333633f9d694b7de112f555f6d0411e75e","print_retained_diagnostics.py":"9f3e06deab2449cce10aaf26f28fa1814ab1b7d21912cb6be646a2bb21a54735","expected/run_first_replay.py":"1fa4b0df972dfa7a3cff3c2cb4b08b589ef3534693edb73879379da511a125c2","history/accepted_depth_hosted/run_first_official.py":"7fd5ead753891ce102cca9406626fb511fa6c0391707e431ba71d5a346d1e6f3","history/accepted_depth_hosted/restore_inputs.py":"32a3249bd668bdd418bb3d06f0f6faa923aee6606176d3a7cfeecfcd78ae500e","history/accepted_depth_hosted/print_retained_diagnostics.py":"ce1cf97c6941fa5b0babf2a7819b95736a3b4122869e7c890500e0d50314e27a","history/accepted_loop_cut_transport/restore_inputs.py":"cc8abe40faaad3d58101fd4d62b182cd3e05d60d7c29872e138923d9ab7d7703"}
texts = {}
trees = {}
for name, pin in PINS.items():
    data = (ROOT / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == pin, name
    texts[name] = data.decode('utf-8')
    trees[name] = ast.parse(texts[name])
def functions(tree, source):
    out = {}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            out[node.name] = (ast.dump(node, include_attributes=False), ast.get_source_segment(source, node))
        elif isinstance(node, ast.ClassDef):
            for child in node.body:
                if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    out[node.name + '.' + child.name] = (ast.dump(child, include_attributes=False), ast.get_source_segment(source, child))
    return out
comparisons = {}
expected_changed = {
 'run_first_official.py': ['context', 'execute', 'installed_closure', 'main', 'old_snapshot', 'safe_metadata_http_failure', 'validate_official_result'],
 'restore_inputs.py': ['Restorer.__init__', 'Restorer.blob', 'Restorer.restore_inputs', 'Restorer.restore_runtime', 'main'],
 'print_retained_diagnostics.py': ['main'],
}
for name, expected in expected_changed.items():
    old_name = 'history/accepted_depth_hosted/' + name
    old = functions(trees[old_name], texts[old_name])
    new = functions(trees[name], texts[name])
    changed = sorted(key for key in old if key not in new or old[key] != new[key])
    assert changed == expected, (name, changed)
    comparisons[name] = {'changed_functions': changed, 'unchanged_functions': sorted(key for key in old if key in new and old[key] == new[key]), 'added_functions': sorted(set(new) - set(old))}
transport = functions(trees['history/accepted_loop_cut_transport/restore_inputs.py'], texts['history/accepted_loop_cut_transport/restore_inputs.py'])['Restorer.blob_response']
assert functions(trees['restore_inputs.py'], texts['restore_inputs.py'])['Restorer.blob_response'] == transport
assert "lean-4.19.0-linux/bin/lean" in texts['run_first_official.py']
assert '__HOSTED_PLAN_SHA__' not in texts['run_first_official.py']
assert '__ACTUAL_PLAN_SHA__' not in texts['expected/run_first_replay.py']
main = next(n for n in trees['print_retained_diagnostics.py'].body if isinstance(n, ast.FunctionDef) and n.name == 'main')
selection = next(n.value for n in main.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'selections' for t in n.targets))
roles = [n.elts[0].value for n in selection.elts]
assert len(roles) == len(set(roles)) == 25
out = {'schema':'p196-loop-cut-hosted-first-official-source-ast-readback-v1','status':'PASS_SOURCE_SYNTAX_AND_UNCHANGED_FUNCTIONS_ONLY','source_files':len(PINS),'pins':PINS,'comparisons':comparisons,'accepted_transport_method_exact':True,'ordered_diagnostic_roles':roles,'Python_AST_parse_count':len(PINS),'subject_module_imports':0,'freezer_calls':0,'restoration_calls':0,'compiler_calls':0,'checker_calls':0,'old_proof_replays':0}
(ROOT/'source_ast_validation.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps(out))
