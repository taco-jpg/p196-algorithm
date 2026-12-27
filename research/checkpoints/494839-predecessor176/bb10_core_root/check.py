import ast
import hashlib
import json
from pathlib import Path

BASE = Path('/workspace/scratch/494839441414/runtime_partial_projection_controls_8e72_case34')
OUT = Path('/dev/shm/root_bb10_core_review')
checks = []

def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})
    if not value:
        raise AssertionError(name)

def read(name):
    return (BASE / name).read_text()

def js(name):
    return json.loads(read(name))

def pin(text):
    raw = text.encode()
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def pincheck(name, text, expected):
    ck(name, pin(text) == {k: expected[k] for k in ('git_blob', 'bytes', 'sha256')})

def functions(text, tests=False):
    tree = ast.parse(text)
    lines = text.splitlines(keepends=True)
    nodes = ast.walk(tree) if tests else tree.body
    return {n.name: ''.join(lines[n.lineno-1:n.end_lineno]) for n in nodes
            if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and
            (not tests or n.name.startswith('test_'))}

def main():
    inv = js('author/CONTROLLER_INVERSE.json')
    current, old = read('gate/controller.py'), read('reference/Native65.controller.py')
    pincheck('controller current', current, inv['current'])
    pincheck('controller baseline', old, inv['baseline'])
    ck('literal baseline and current', old == inv['complete_baseline'] and current == inv['complete_current'])
    forward = old
    for op in inv['operations']:
        ck('forward occurrence '+op['id'], forward.count(op['before']) == op['occurrences'])
        for pos in op['before_offsets']:
            ck('forward offset '+op['id']+' '+str(pos), forward[pos:pos+len(op['before'])] == op['before'])
        forward = forward.replace(op['before'], op['after'])
    ck('whole controller forward', forward == current)
    reverse = current
    for op in reversed(inv['operations']):
        for pos in sorted(op['after_offsets'], reverse=True):
            ck('inverse offset '+op['id']+' '+str(pos), reverse[pos:pos+len(op['after'])] == op['after'])
            reverse = reverse[:pos]+op['before']+reverse[pos+len(op['after']):]
    ck('whole controller inverse', reverse == old)
    bf, cf = functions(old), functions(current)
    ck('top-level function names', bf.keys() == cf.keys())
    changed = [k for k in bf if bf[k] != cf[k]]
    ck('only five changed functions', set(changed) == {'validate_scope', 'select_official_originals', 'restore_foundation', 'emit_retained_text', 'main'})
    for k in bf:
        if k not in changed:
            ck('complete unchanged controller '+k, bf[k] == cf[k])
    fix = js('author/FIXTURE_CASE34_CORRECTION.json')
    fc = read('gate/tests.py')
    pincheck('fixture current', fc, fix['current'])
    op = fix['operation']
    ck('fixture correction unique', fc.count(op['after']) == 1)
    initial = fc.replace(op['after'], op['before'])
    pincheck('initial failed fixture retained', initial, fix['baseline'])
    fi = js('author/FIXTURE_BASELINE_INVERSE.json')
    baseline = read('reference/Native65.tests.py')
    pincheck('fixture baseline', baseline, fi['baseline'])
    forward = baseline
    for op in fi['operations']:
        ck('fixture forward '+op['id'], op['before'] in forward)
        forward = forward.replace(op['before'], op['after'])
    ck('whole initial fixture forward', forward == initial)
    reverse = initial
    for op in reversed(fi['operations']):
        ck('fixture inverse '+op['id'], op['after'] in reverse)
        reverse = reverse.replace(op['after'], op['before'])
    ck('whole fixture inverse', reverse == baseline)
    btests, ctests = functions(baseline, True), functions(fc, True)
    unchanged = [k for k in btests if btests[k] == ctests.get(k)]
    ck('all 35 numbered cases', len(ctests) == 35 and sorted(int(k.split('_')[1]) for k in ctests) == list(range(1,36)))
    ck('29 complete unchanged cases', len(unchanged) == 29)
    for k in unchanged:
        ck('whole unchanged case '+k, btests[k] == ctests[k])
    rt, basis, cfg = js('gate/RESTORATION.json'), js('gate/OFFICIAL_AUTHENTICATION_BASIS.json'), js('author/INPUTS.json')
    ck('one subject nine original foundations', len(rt['subjects']) == 1 and len(rt['foundation_bundle']['selected']) == 9 and not rt['original_objects'])
    ck('configuration and manifest scope', cfg['scope'] == rt['scope'])
    for row in rt['foundation_bundle']['selected']:
        prior = next(x for x in basis['foundation_bundle']['selected'] if x['module'] == row['module'])
        ck('whole accepted original '+row['module'], row == prior)
        ck('whole original import header '+row['module'], rt['imports'][row['module']] == basis['imports'][row['module']])
    ck('whole foundation carrier unchanged', {k:v for k,v in rt['foundation_bundle'].items() if k != 'selected'} == {k:v for k,v in basis['foundation_bundle'].items() if k != 'selected'})
    ck('whole prior official history unchanged', rt['prior_official'] == basis['prior_official'])
    ck('empty historical selection', rt['selected_official_modules'] == [])
    reached, active = set(), set()
    def visit(m):
        if m in ('Std', 'Lean', 'Init') or m.startswith(('Std.', 'Lean.', 'Init.')):
            return
        ck('acyclic '+m, m not in active)
        if m in reached:
            return
        ck('known import '+m, m in rt['imports'])
        active.add(m)
        for d in rt['imports'][m]:
            visit(d)
        active.remove(m)
        reached.add(m)
    visit(rt['subjects'][0]['module'])
    ck('exact transitive ten modules', reached == {x['module'] for x in rt['foundation_bundle']['selected']} | {rt['subjects'][0]['module']} and len(reached) == 10)
    ck('three exact public audit commands', rt['subjects'][0]['axiom_commands'] == ['W20ScalarT240.PartialPrefixProjection.'+n for n in ('partialRaw_append_take','partial_edge_append_prefix','partial_edge_one_column')])
    ck('inert configuration', cfg['ready'] is False and cfg['source_stage_commit'] is None and cfg['source_stage_tree'] is None)
    for k in ('restoration_review','restoration_comparison','controller_review','controller_comparison'):
        ck('pending independent slot '+k, cfg[k] is None)
    for name,k in [('controller.py','controller'),('tests.py','tests'),('RESTORATION.json','restoration'),('OFFICIAL_AUTHENTICATION_BASIS.json','official_success_authentication_basis')]:
        pincheck('frozen '+name, read('gate/'+name), cfg[k])
    workflow = read('author/workflow.yml')
    ck('workflow exact INPUTS digest', pin(read('author/INPUTS.json'))['sha256'] in workflow)
    ck('workflow exact isolated branch', 'ci/494839-partial-prefix-projection-source-verification' in workflow)
    ri = js('author/RESTORATION_INVERSE.json')
    pincheck('restoration current', read('gate/RESTORATION.json'), ri['current'])
    back = json.loads(read('gate/RESTORATION.json'))
    for op in reversed(ri['operations']):
        ck('restoration changed field '+op['key'], (op['key'] in back) == op['new_present'] and (not op['new_present'] or back[op['key']] == op['new']))
        if op['old_present']:
            back[op['key']] = op['old']
        else:
            back.pop(op['key'], None)
    back = {k:back[k] for k in ri['baseline_key_order']}
    pincheck('whole restored baseline JSON', json.dumps(back, indent=2)+'\n', ri['baseline'])
    result = {'schema':'p196-bb10-independent-root-control-comparison-v1','checks_passed':len(checks),'checks':checks,
              'unchanged_controller_functions':len(bf)-len(changed),'changed_controller_functions':changed,
              'unchanged_fixture_cases':len(unchanged),'all_fixture_cases':35,'scope':rt['scope'],
              'retained_fixture_result':js('fixture35/RESULT.json'),'retained_fixture_process':js('fixture35/PROCESS.json'),
              'controller_imports':0,'controller_invocations':0,'fixture_invocations':0,'Lean_invocations':0,'original_payload_reads':0}
    (OUT/'COMPARISON.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('checks_passed','unchanged_controller_functions','changed_controller_functions','unchanged_fixture_cases','scope')}))

if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        (OUT/'CHECKER_FAILURE.json').write_text(json.dumps({'error':str(error),'checks':checks},indent=2)+'\n')
        raise
