"""Check the exact selective controller delta without executing proof objects."""
from pathlib import Path
import ast, copy, hashlib, importlib.util, json, re, sys

W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_sharp_continuation_v2'
G, C = B / 'gate', B / 'ci'
A = W / 'nonfull_b_sharp_controls_run51705308456/evidence'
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
    'prior_compile_replay.py', 'accepted_fourteenth_prefixes.py', 'memory_continuation.py',
    'center_continuation.py']
for name in unchanged_helpers:
    assert (O / name).read_bytes() == (G / name).read_bytes(), name
research = (O / 'accepted_research.py').read_text()
expected = research.replace("== 79, 'exact79 accepted research objects'", "== 80, 'exact80 accepted research objects'")
expected = expected.replace("['prior_compilations_reused'] = 79", "['prior_compilations_reused'] = 80")
assert (G / 'accepted_research.py').read_text() == expected

class OriginalSharpContext(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        node.body = [entry for entry in node.body if not (
            isinstance(entry, ast.Assign) and len(entry.targets) == 1 and
            isinstance(entry.targets[0], ast.Name) and entry.targets[0].id == 'reference')]
        return self.generic_visit(node)

    def visit_Name(self, node):
        if node.id == 'reference':
            return ast.Attribute(value=ast.Name(id='self', ctx=ast.Load()), attr='p', ctx=ast.Load())
        return node

old_context = functions(O / 'sharp_context.py')
for name, node in functions(G / 'sharp_context.py').items():
    assert dump(OriginalSharpContext().visit(copy.deepcopy(node))) == dump(old_context[name]), name
for name in ['sharp_context.py', 'sharp_continuation.py']:
    tree = ast.parse((G / name).read_text())
    assert not any(isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and
        node.func.attr in ['run_native', 'download', 'api', 'artifact_path', 'Popen', 'run']
        for node in ast.walk(tree)), name

p, op = [json.loads(path.read_text()) for path in [G / 'pins.json', A / 'pins.json']]
assert len(p['modules']) == 11 and sum(len(row['audited_endpoints']) for row in p['modules']) == 48
assert p['accepted_research_modules'][:-1] == op['accepted_research_modules']
assert len(p['accepted_research_modules']) == 80
assert p['dependencies'] == op['dependencies'] and len(p['dependencies']) == 93
assert p['runtime'] == op['runtime'] and p['resource_limits'] == op['resource_limits']
sys.path.insert(0, str(G))
spec = importlib.util.spec_from_file_location('sharp_context_checked', G / 'sharp_context.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
declarations = []
repairs = {
    'P196Research13.BOriginalTime113': '[List.mem_cons,List.mem_singleton]',
    'P196Research13.BOriginalTime119': 'simpa only [List.mem_cons,List.mem_singleton] using h\n',
}
for row, oldrow in zip(p['modules'], op['modules'][1:]):
    assert row['module'] == oldrow['module']
    source, oldsource = [(base / row['source_file']).read_bytes() for base in [G, O]]
    audit, oldaudit = [(base / row['audit_file']).read_bytes() for base in [G, O]]
    assert audit == oldaudit and sha(audit) == row['audit_sha256']
    assert sha(source) == row['source_sha256']
    if row['module'] in repairs:
        before = repairs[row['module']]
        after = before.replace('List.mem_singleton]', 'List.mem_singleton,List.not_mem_nil,or_false]')
        assert oldsource.decode().replace(before, after).encode() == source
        assert oldsource.decode().count(before) == (3 if row['module'].endswith('Time113') else 1)
    else:
        assert source == oldsource and row == oldrow
    names = re.findall(r'^theorem\s+([^\s:(]+)', module.declaration_source(source.decode()), re.M)
    assert [row['namespace'] + '.' + name for name in names] == row['audited_endpoints']
    declarations.append(dict(module=row['module'], source_sha256=sha(source), audit_sha256=sha(audit),
        public_declarations=len(names), typed_examples=len(re.findall(r'^\s*example\b', audit.decode(), re.M))))
assert sum(row['public_declarations'] for row in declarations) == 48
receipt = json.loads((C / 'archive_preflight/receipt.json').read_text())
assert receipt['native_processes_started'] == 0 and receipt['modules'] == receipt['steps'] == []
assert receipt['exact_transitive_dependency_count'] == 184
assert receipt['status'] == 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE'
for relative, expected in p['prepared_files'].items():
    assert sha((G / relative).read_bytes()) == expected
result = dict(status='SELECTIVE_ELEVEN_SOURCE_AND_CONTROL_DELTA_VALIDATED_NATIVE_PENDING',
    critical_function_asts_identical=stable, per_target_native_loop_identical=True,
    byte_identical_helpers=unchanged_helpers, accepted_research_delta='two exact count literals 79 to 80 only',
    historical_sharp_validator='exact original v1 pin context only',
    declaration_scanner_ast_unchanged=True, actual_declarations_and_full_audits=declarations,
    old_required_generic_research_tuples_unchanged=79, newly_genuine_from100_inputs=1,
    prior_actual_identity_receipt_sha256=sha((A / 'receipt.json').read_bytes()),
    new_targets=11, new_full_type_endpoints=48, exact_external_closure=184,
    complete_accepted_restoration_executed_locally=False, new_native_processes=0,
    network_requests=0, ref_mutations=0,
    source_preflight_receipt_sha256=sha((C / 'archive_preflight/receipt.json').read_bytes()),
    source_files={name: sha((G / name).read_bytes()) for name in [
        'runner.py', 'accepted_research.py', 'sharp_context.py', 'sharp_continuation.py', 'pins.json']})
(C / 'controller_delta_validation.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
print(json.dumps({key: result[key] for key in ['status', 'new_targets', 'new_full_type_endpoints',
    'exact_external_closure', 'per_target_native_loop_identical', 'new_native_processes']}))
