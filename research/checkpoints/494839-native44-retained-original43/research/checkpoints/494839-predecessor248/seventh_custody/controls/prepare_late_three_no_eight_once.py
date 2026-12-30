from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'frontier_pending/late_join_context_repair/packet'
BASE = ROOT / 'runtime_pending/actual_continuation/late_three_no_eight'
PREV = ROOT / 'runtime_pending/actual_continuation/fifth_three_suppliers'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    with (BASE / name).open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)
def dump(name, x): return write(name, (json.dumps(x, indent=2) + '\n').encode())
assert not BASE.exists(), 'scope exists; reconcile'
expected = {'HANDOFF.json': '417648481babb1d659d6eff1381b6d99f80d7db6',
            'API.json': '86e6d21f759a9401293d1464e3523d369af6000c',
            'SOURCE_INDEX.json': '4444e03cb8156d60ad730ade006e092b5a325dbb',
            'COMPARISON.json': '59a929b9009089d8b1a8910c730a1826f55ed65f',
            'NATIVE_SCOPE.json': 'fae04e2c3c5ac4df5e497852328f8fe6bda2cc86',
            'inverse/SEVENTH.json': '5d577bd4602c7c4a3ec041a6abce7bd02060d620',
            'inverse/NO_EIGHT.json': '721d0754059eef3f128496bf9f967b652f4792f5'}
pins = {}
for name, sha in expected.items():
    pins[name] = pin((AUTHOR / name).read_bytes()); assert pins[name]['git_blob'] == sha, name
api = read(AUTHOR / 'API.json'); declared = read(AUTHOR / 'NATIVE_SCOPE.json'); comparison = read(AUTHOR / 'COMPARISON.json')
assert comparison['passed'] == 1173 and comparison['failed'] == 0
subjects = declared['subjects'][:2]
assert [x['pin']['git_blob'] for x in subjects] == ['ce7d75688a1815cd18bfa5e7e216be92fabf0db1', 'a0086b76a45ce8d815c6d60a0d28b91091ca5934']
whole = {x['module']: x for x in api['whole_sources']}
for row in api['whole_sources']:
    assert pin(row['source_text'].encode()) == row['pin'] and (AUTHOR / row['path']).read_text() == row['source_text']
for row in api['own'] + api['called']:
    assert row['full'] == row['type'] + row['separator'] + row['body']
    assert pin(row['full'].encode()) == row['full_pin'] and row['full'] in whole[row['module']]['source_text']
for i, subject in enumerate(subjects):
    raw = Path(subject['local_path']).read_bytes(); text = raw.decode()
    assert pin(raw) == subject['pin'] and re.findall(r'^import (\S+)', text, re.M) == subject['imports']
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    assert [ns + '.' + name for name in re.findall(r'^#print axioms (\S+)', text, re.M)] == subject['prints'] and len(subject['prints']) == 1
    inv = read(AUTHOR / ['inverse/SEVENTH.json', 'inverse/NO_EIGHT.json'][i])
    assert inv['current'] == subject['pin'] and inv['old'] == subject['predecessor']
    old = inv['old_full_source']; assert pin(old.encode()) == inv['old'] and inv['current_full_source'] == text
    assert len(inv['edits']) == [19, 2][i]
    forward = old
    for edit in inv['edits']:
        assert pin(forward.encode()) == edit['before_source']
        start = edit['start']; before = edit['before']; after = edit['after']
        assert forward[start:start + len(before)] == before
        forward = forward[:start] + after + forward[start + len(before):]
        assert pin(forward.encode()) == edit['after_source']
    assert forward == text
    backward = text
    for edit in reversed(inv['edits']):
        start = edit['start']; before = edit['before']; after = edit['after']
        assert backward[start:start + len(after)] == after
        backward = backward[:start] + before + backward[start + len(after):]
    assert backward == old
    own = [x for x in api['own'] if x['module'] == subject['module']]
    assert len(own) == [6, 3][i]
    for row in own:
        if row['visibility'] != 'private': assert row['type'] in old
    for expression in [r'^import (\S+)', r'^set_option (.+)', r'^#print axioms (\S+)']:
        assert re.findall(expression, old, re.M) == re.findall(expression, text, re.M)
    assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*subject['module'].split('.')).with_suffix('.olean')).exists()

graph = {}; by = {}; histories = []
for name in ['fifth_three_actual', 'late_three_seventh_algebra', 'early_three_join_algebra']:
    directory = ROOT / 'runtime_pending/actual_continuation' / name
    projected = read(directory / 'PROJECTION.json')
    for module, imports in projected['complete_import_map'].items():
        assert module not in graph or graph[module] == imports
        graph[module] = imports
    for row in projected['accepted_rows'] + read(directory / 'ACCEPTED_ORIGINALS.json'):
        if row['module'] in by: assert by[row['module']]['object'] == row['object']
        by[row['module']] = row
    histories.append({'label': name, 'projection': pin((directory / 'PROJECTION.json').read_bytes()),
                      'accepted_rows': pin((directory / 'ACCEPTED_ORIGINALS.json').read_bytes()),
                      'authentication': pin((directory / 'AUTHENTICATION.json').read_bytes())})
root_path = ROOT / 'runtime_pending/checkpoint246/ROOT_THREE_RETURN_HYDRATION.json'; root_hydration = read(root_path)
assert pin(root_path.read_bytes())['git_blob'] == '865730124d0dfb81c8b645e02813471a2f4fe696' and root_hydration['failed'] == 0
for row in root_hydration['installed']:
    if row['module'] in by: assert by[row['module']]['object'] == row['object']
    by[row['module']] = row; graph[row['module']] = row['imports']
    assert whole[row['module']]['pin'] == row['source']
for subject in subjects: graph[subject['module']] = subject['imports']
order = []; seen = set()
def visit(module):
    if module == 'Std' or module in seen: return
    seen.add(module)
    for dep in graph[module]: visit(dep)
    order.append(module)
for subject in subjects: visit(subject['module'])
selected = [x['module'] for x in subjects]; originals = [x for x in order if x not in selected]
order = originals + selected
assert len(originals) == 43 and len(order) == len(set(order)) == 45
assert all(all(dep == 'Std' or dep in order[:i] for dep in graph[name]) for i, name in enumerate(order))
graph = {name: graph[name] for name in order}; installed = []
for name in originals:
    row = by[name]
    if 'path' not in row:
        assert name == 'P196.W20ScalarT240.LatePrefixBoundary'; row = {**row, 'path': row['object_path'], 'read_only': True}
    path = Path(row['path']); assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
    installed.append(row)
scope = {'subjects': 2, 'original_imports': 43, 'total_modules': 45, 'prints': 2, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
limits = declared['limits']; assert limits == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes(); assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root prioritizes the late width7 profile and NoEight after current fad and Root4165 acceptance. Only the two frozen preventive actual variants are invoked. All43 accepted imports remain restore-only; EarlyJoinActual and its pending SixTen source suppliers are excluded.',
                 'source_handoff': pins['HANDOFF.json'], 'source_api': pins['API.json'], 'source_scope': pins['NATIVE_SCOPE.json'],
                 'source_comparison': pins['COMPARISON.json'], 'source_inverses': [pins['inverse/SEVENTH.json'], pins['inverse/NO_EIGHT.json']],
                 'accepted_histories': histories, 'Root_original_hydration': pin(root_path.read_bytes()), 'scope': scope}
config = {'schema': 'p196-local-late-three-no-eight-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': x['module'], 'source_file': x['local_path'], 'pin': x['pin'], 'prints': x['prints'],
                       'prior_status': 'PREVENTIVE_VARIANT_PREDECESSOR_NEVER_INVOKED', 'depends_on_subjects': x['subject_dependencies']} for x in subjects],
          'excluded': ['historical99eeee/cd091', 'EarlyJoinActual c0e629', 'SixTen uninvoked suppliers', 'held manager420 sources', 'all Root-reserved source invocations', 'accepted recompilation']}
hydration = {'schema': 'p196-late-three-no-eight-originals-v1', 'status': 'EXACT_43_ORIGINALS_INSTALLED_READ_ONLY', 'installed': installed,
             'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'accepted_histories': histories, 'Root_original_hydration': pin(root_path.read_bytes()), 'source_scope': pins['NATIVE_SCOPE.json']}}
projection = {'schema': 'p196-late-three-no-eight-current-projection-v1', 'scope': scope, 'dependency_order': order,
              'complete_import_map': graph, 'accepted_rows': installed, 'source_scope': pins['NATIVE_SCOPE.json'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_fifth3_suppliers_once.py'; old_runner = old_path.read_text(); runner = old_runner; ops = []
for before, after in [('actual_continuation/fifth_three_suppliers', 'actual_continuation/late_three_no_eight'),
                      ('local_fifth3_suppliers_attempt01', 'local_late_no_eight_attempt01'),
                      ('EXACT_35_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_43_ORIGINALS_INSTALLED_READ_ONLY'), ('==35', '==43'),
                      ('sum(len(s["prints"]) for s in config["sources"])==6', 'sum(len(s["prints"]) for s in config["sources"])==2'),
                      ('p196-local-fifth-three-suppliers', 'p196-local-late-three-no-eight')]:
    n = runner.count(before); assert n > 0, before
    runner = runner.replace(before, after); ops.append({'before': before, 'after': after, 'occurrences': n})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old_runner
free = shutil.disk_usage(ROOT).free; assert free >= 268435456 + sum(x['object']['bytes'] for x in installed)
BASE.mkdir(); output = {}
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]: output[name] = dump(name, value)
for name, data in [('AGENTS_CURRENT.md', policy), ('ROOT_ORIGINAL_HYDRATION.json', root_path.read_bytes())]: output[name] = write(name, data)
for name in expected:
    output['SOURCE_' + name.replace('/', '_')] = write('SOURCE_' + name.replace('/', '_'), (AUTHOR / name).read_bytes())
output['runner'] = write('run_local_late_no_eight_once.py', runner.encode())
output['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()),
    'current': output['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': output, 'free_bytes': free}))
