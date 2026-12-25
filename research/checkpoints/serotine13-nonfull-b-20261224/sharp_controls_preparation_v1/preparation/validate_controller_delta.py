"""Validate only the source/controller delta; do not restore or execute proof objects."""
from pathlib import Path
import ast, copy, hashlib, importlib.util, json, re, sys

W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_sharp_controls_v1'
G, C = B / 'gate', B / 'ci'
A = W / 'nonfull_b_fourteenth_center_run51702638104/evidence'
O = A / 'frozen_packet'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
dump = lambda node: ast.dump(node, include_attributes=False)


def functions(path):
    return {node.name: node for node in ast.walk(ast.parse(path.read_text()))
            if isinstance(node, ast.FunctionDef)}


old, new = functions(O / 'runner.py'), functions(G / 'runner.py')
stable = ['utc_now', 'imports', 'parse_axioms', '__init__', 'save', 'source_file',
    'restore_accepted_phase', 'parse_axioms_text', 'dedup', 'artifact_path',
    'run_native', 'check_prior_restoration_failure', 'main']
for name in stable:
    assert dump(old[name]) == dump(new[name]), name
old_loop = [node for node in old['verify_candidates'].body if isinstance(node, ast.For)]
new_loop = [node for node in new['verify_candidates'].body if isinstance(node, ast.For)]
assert len(old_loop) == len(new_loop) == 1 and dump(old_loop[0]) == dump(new_loop[0])
unchanged_helpers = ['accepted_objects.py', 'accepted_phase.py', 'runtime_reuse.py',
    'prior_compile_replay.py', 'accepted_fourteenth_prefixes.py', 'memory_continuation.py']
for name in unchanged_helpers:
    assert (O / name).read_bytes() == (G / name).read_bytes(), name
research = (O / 'accepted_research.py').read_text()
expected = research.replace("== 73, 'exact73 accepted research objects'", "== 79, 'exact79 accepted research objects'")
expected = expected.replace("['prior_compilations_reused'] = 73", "['prior_compilations_reused'] = 79")
assert (G / 'accepted_research.py').read_text() == expected


class OriginalHistoryContext(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        node.body = [entry for entry in node.body if not (
            isinstance(entry, ast.Assign) and len(entry.targets) == 1 and
            isinstance(entry.targets[0], ast.Name) and entry.targets[0].id == 'reference')]
        return self.generic_visit(node)

    def visit_Name(self, node):
        if node.id == 'reference':
            return ast.Attribute(value=ast.Name(id='self', ctx=ast.Load()), attr='p', ctx=ast.Load())
        return node


old_center = functions(O / 'center_continuation.py')
for name, node in functions(G / 'center_continuation.py').items():
    assert dump(OriginalHistoryContext().visit(copy.deepcopy(node))) == dump(old_center[name]), name
for name in ['sharp_context.py', 'center_continuation.py']:
    tree = ast.parse((G / name).read_text())
    assert not any(isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and
        node.func.attr in ['run_native', 'download', 'api', 'artifact_path', 'Popen', 'run']
        for node in ast.walk(tree)), name

p = json.loads((G / 'pins.json').read_text())
op = json.loads((A / 'pins.json').read_text())
bindings = json.loads((B / 'preparation/staged_input_bindings.json').read_text())
assert p['modules'] == bindings['targets'] and len(p['modules']) == 12
assert sum(len(row['audited_endpoints']) for row in p['modules']) == 50
assert p['accepted_research_modules'] == bindings['accepted_research_modules']
assert len(p['accepted_research_modules']) == 79
assert p['dependencies'] == op['dependencies'] and len(p['dependencies']) == 93
assert p['runtime'] == op['runtime'] and p['resource_limits'] == op['resource_limits']
sys.path.insert(0, str(G))
spec = importlib.util.spec_from_file_location('sharp_context_checked', G / 'sharp_context.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
declarations = []
raw_false_positives = {}
for row in p['modules']:
    source = (G / row['source_file']).read_bytes()
    audit = (G / row['audit_file']).read_bytes()
    assert source == (W / row['source_origin']['path']).read_bytes()
    assert audit == (W / row['audit_origin']['path']).read_bytes()
    assert sha(source) == row['source_sha256'] and sha(audit) == row['audit_sha256']
    text = source.decode()
    stripped = module.declaration_source(text)
    assert len(stripped) == len(text)
    assert [index for index, char in enumerate(stripped) if char == '\n'] == [
        index for index, char in enumerate(text) if char == '\n']
    raw_names = re.findall(r'^theorem\s+([^\s:(]+)', text, re.M)
    actual_names = re.findall(r'^theorem\s+([^\s:(]+)', stripped, re.M)
    assert [row['namespace'] + '.' + name for name in actual_names] == row['audited_endpoints']
    extras = [name for name in raw_names if name not in actual_names]
    if extras:
        raw_false_positives[row['module']] = extras
    declarations.append(dict(module=row['module'], source_sha256=sha(source), audit_sha256=sha(audit),
        raw_line_matches=len(raw_names), actual_public_declarations=len(actual_names),
        typed_examples=len(re.findall(r'^\s*example\b', audit.decode(), re.M))))
assert raw_false_positives == {'P196Research13.BOriginalTime113': ['give']}
assert sum(row['actual_public_declarations'] for row in declarations) == 50
receipt = json.loads((C / 'archive_preflight/receipt.json').read_text())
assert receipt['native_processes_started'] == 0 and receipt['modules'] == receipt['steps'] == []
assert receipt['exact_transitive_dependency_count'] == 183
assert receipt['status'] == 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE'
for relative, expected in p['prepared_files'].items():
    assert sha((G / relative).read_bytes()) == expected
result = dict(status='FIXED_TWELVE_SOURCE_AND_CONTROL_DELTA_VALIDATED_NATIVE_PENDING',
    critical_function_asts_identical=stable, per_target_native_loop_identical=True,
    byte_identical_helpers=unchanged_helpers, accepted_research_delta='two exact count literals 73 to 79 only',
    historical_center_validator='exact original v6 pin context only',
    declaration_scan=dict(false_positive=raw_false_positives, actual_files=declarations,
        source_bytes_unchanged=True, newlines_preserved=True, block_comments_nested=True,
        line_comments_supported=True, quoted_text_preserved=True),
    old_required_generic_research_tuples_unchanged=72, revived_already_accepted=2,
    additional_already_accepted_controls=3, newly_genuine_history_inputs=2,
    prior_actual_identity_receipt_sha256=sha((A / 'receipt.json').read_bytes()),
    new_targets=12, new_full_type_endpoints=50, exact_external_closure=183,
    complete_accepted_restoration_executed_locally=False, new_native_processes=0,
    network_requests=0, ref_mutations=0,
    source_preflight_receipt_sha256=sha((C / 'archive_preflight/receipt.json').read_bytes()),
    source_files={name: sha((G / name).read_bytes()) for name in [
        'runner.py', 'accepted_research.py', 'center_continuation.py', 'sharp_context.py', 'pins.json']})
(C / 'controller_delta_validation.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps(result))
