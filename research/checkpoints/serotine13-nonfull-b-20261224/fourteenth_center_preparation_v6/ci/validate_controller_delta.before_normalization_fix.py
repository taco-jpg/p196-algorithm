"""Check exact source and control deltas; execute no proof, download, or restoration."""
from pathlib import Path
import ast, hashlib, json, re
W = Path('/workspace/scratch/4b38b451f007')
B = W / 'nonfull_b_fourteenth_center_continuation_v6'
G, C = B / 'gate', B / 'ci'
A = W / 'nonfull_b_fourteenth_remaining_run51700223923/evidence'
O = A / 'frozen_packet'
sha = lambda b: hashlib.sha256(b).hexdigest()
dump = lambda n: ast.dump(n, include_attributes=False)
def functions(path):
    return {n.name:n for n in ast.walk(ast.parse(path.read_text())) if isinstance(n, ast.FunctionDef)}
old, new = functions(O/'runner.py'), functions(G/'runner.py')
stable = ['utc_now','imports','parse_axioms','save','source_file','restore_accepted_phase',
    'parse_axioms_text','dedup','artifact_path','run_native','check_prior_restoration_failure']
for name in stable: assert dump(old[name]) == dump(new[name]), name
old_loop = [n for n in old['verify_candidates'].body if isinstance(n,ast.For)]
new_loop = [n for n in new['verify_candidates'].body if isinstance(n,ast.For)]
assert len(old_loop) == len(new_loop) == 1 and dump(old_loop[0]) == dump(new_loop[0])
unchanged_helpers = ['accepted_objects.py','accepted_phase.py','runtime_reuse.py',
    'prior_compile_replay.py','accepted_fourteenth_prefixes.py']
for name in unchanged_helpers: assert (O/name).read_bytes() == (G/name).read_bytes()
old_research = (O/'accepted_research.py').read_text()
expected = old_research.replace("== 75, 'exact75 accepted research objects'", "== 73, 'exact73 accepted research objects'")
expected = expected.replace("['prior_compilations_reused'] = 75", "['prior_compilations_reused'] = 73")
assert (G/'accepted_research.py').read_text() == expected
class HistoricalContext(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        node = self.generic_visit(node)
        node.body = [n for n in node.body if not (isinstance(n,ast.Assign) and
            len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='reference')]
        return node
    def visit_Name(self, node):
        if node.id == 'reference': return ast.Attribute(value=ast.Name(id='self',ctx=ast.Load()),attr='p',ctx=ast.Load())
        return node
    def visit_Call(self, node):
        node = self.generic_visit(node)
        if isinstance(node.func,ast.Attribute) and isinstance(node.func.value,ast.Name) and node.func.value.id=='self' and node.func.attr=='center_reference_source':
            return ast.Call(func=ast.Attribute(value=ast.Call(func=ast.Attribute(value=ast.Name(id='self',ctx=ast.Load()),attr='source_file',ctx=ast.Load()),args=node.args,keywords=[]),attr='read_bytes',ctx=ast.Load()),args=[],keywords=[])
        return node
for name,n in functions(G/'memory_continuation.py').items():
    assert dump(HistoricalContext().visit(n)) == dump(functions(O/'memory_continuation.py')[name]), name
for path in [G/'center_continuation.py',G/'memory_continuation.py']:
    tree = ast.parse(path.read_text())
    assert not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in ['run_native','download','api','artifact_path'] for n in ast.walk(tree))
p, op = json.loads((G/'pins.json').read_text()), json.loads((A/'pins.json').read_text())
r = json.loads((A/'receipt.json').read_text())
assert len(p['modules']) == 7 and sum(len(x['audited_endpoints']) for x in p['modules']) == 13
for row,previous in zip(p['modules'],op['modules'][3:]):
    expected = dict(previous)
    if row['module'] == 'P196Research13.BThirteenthComplementaryCenterSpec':
        expected.update(source_bytes=4122,source_sha256='1568bb328b16f9c2707f59d1cc841cc2af8cef2b2763f35218a233fa4d8c9656')
    assert row == expected
    assert (G/row['audit_file']).read_bytes() == (O/previous['audit_file']).read_bytes()
unused = {'P196Research13.BThirteenthCenterSearchSpec','P196Research13.BThirteenthPrefixDefs'}
assert p['accepted_research_modules'] == [row for row in op['accepted_research_modules'] if row['module'] not in unused]
actual = {row['module']:row for row in r['accepted_research_objects']}
for row in p['accepted_research_modules']:
    verified = actual[row['module']]
    assert verified['current_native_stages'] == 0
    assert verified['source_sha256'] == row['source_sha256'] and verified['object_sha256'] == row['object_sha256']
receipt = json.loads((C/'archive_preflight/receipt.json').read_text())
assert receipt['native_processes_started']==0 and receipt['modules']==receipt['steps']==[]
assert receipt['exact_transitive_dependency_count']==177 and receipt['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE'
result = dict(status='SOURCE_AND_CONTROL_DELTA_VALIDATED_NATIVE_PENDING',critical_function_asts_identical=stable,
    per_target_native_loop_identical=True,byte_identical_helpers=unchanged_helpers,
    accepted_research_delta='two exact count literals 75 to 73 only',historical_memory_validator='exact original v5 context only',
    old_required_research_tuples_unchanged=73,prior_actual_identity_receipt_sha256=sha((A/'receipt.json').read_bytes()),
    new_targets=7,new_full_type_endpoints=13,newly_completed_unused_interfaces=3,
    all_required_sources_restored_locally=False,new_native_processes=0,network_requests=0,ref_mutations=0,
    source_preflight_receipt_sha256=sha((C/'archive_preflight/receipt.json').read_bytes()),
    source_files={n:sha((G/n).read_bytes()) for n in ['runner.py','accepted_research.py','memory_continuation.py','center_continuation.py','pins.json']})
(C/'controller_delta_validation.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result))
