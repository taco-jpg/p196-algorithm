from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'frontier_pending/fifth_three_return_three/packet'
BASE = ROOT / 'runtime_pending/actual_continuation/return_three_pair'
DONOR = ROOT / 'runtime_pending/actual_continuation/late_three_early_join'
PREV = ROOT / 'runtime_pending/actual_continuation/six_ten_fifth'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    with (BASE / name).open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)
def dump(name, x): return write(name, (json.dumps(x, indent=2) + '\n').encode())
assert not BASE.exists(), 'scope exists; reconcile'
expected = {'HANDOFF.json': '35cdcd57f56b3aa3ac2baaaee338190889049691',
            'INDEX.json': 'c6c52c3aea8c0fe0664c2398dba6521e8a010062',
            'API.json': '931776fddd3868b02b0e046bb3017bd989ce0a7c',
            'SOURCE_INDEX.json': '2acad8789e3096fa539adf99078d263254094b27',
            'COMPARISON.json': 'c49b1210827cc8ac9bd465b13ff54d98a2b30932',
            'NATIVE_SCOPE.json': 'adb9afe4efbd904376cb4166d5b9f0eb2c0b996c'}
pins = {}
for name, sha in expected.items():
    pins[name] = pin((AUTHOR / name).read_bytes()); assert pins[name]['git_blob'] == sha, name
api = read(AUTHOR / 'API.json'); declared = read(AUTHOR / 'NATIVE_SCOPE.json'); comparison = read(AUTHOR / 'COMPARISON.json')
assert comparison['passed'] == 435 and comparison['failed'] == 0
assert len(api['own']) == 18 and len(api['called']) == 18 and len(api['whole_sources']) == 27 and len(api['prints']) == 15
subjects = declared['subjects']
assert [x['pin']['git_blob'] for x in subjects] == ['cee038898563cac1ca60e01fb5bc9bb96f7e8703', 'd7e1d17205d26599ef1910ce442df69c4b6a070b']
whole = {x['module']: x for x in api['whole_sources']}
for row in api['whole_sources']:
    assert pin(row['source_text'].encode()) == row['pin'] and (AUTHOR / row['path']).read_bytes() == row['source_text'].encode()
for row in api['own'] + api['called']:
    assert row['full'] == row['type'] + row['separator'] + row['body']
    assert pin(row['full'].encode()) == row['full_pin'] and row['full'] in whole[row['module']]['source_text']
    assert pin(row['type'].encode()) == row['type_pin'] and pin(row['body'].encode()) == row['body_pin']
for i, subject in enumerate(subjects):
    raw = Path(subject['local_path']).read_bytes(); text = raw.decode()
    assert pin(raw) == subject['pin'] == whole[subject['module']]['pin']
    assert re.findall(r'^import (\S+)', text, re.M) == subject['imports']
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    assert [ns + '.' + name for name in re.findall(r'^#print axioms (\S+)', text, re.M)] == subject['prints']
    assert len(subject['prints']) == [12, 3][i] and subject['status'] == 'SOURCE_ONLY_NOT_INVOKED'
    assert 'set_option maxHeartbeats 8000000' in text and 'set_option maxRecDepth 10000' in text
    for directory in ['runtime_cache/accepted_imports', 'root_pending/checkpoint235/native/objects']:
        assert not (ROOT / directory / Path(*subject['module'].split('.')).with_suffix('.olean')).exists()

projected = read(DONOR / 'PROJECTION.json'); accepted = read(DONOR / 'ACCEPTED_ORIGINALS.json'); auth = read(DONOR / 'AUTHENTICATION.json')
assert pin((DONOR / 'PROJECTION.json').read_bytes())['git_blob'] == '252c8d637ac9ca750061ac6ff4ac5debf47a1743'
assert pin((DONOR / 'ACCEPTED_ORIGINALS.json').read_bytes())['git_blob'] == 'ec4d82addd50eec45aba81eac895ea787c423051'
assert pin((DONOR / 'AUTHENTICATION.json').read_bytes())['git_blob'] == '23df6410a3ff20b2f730947350654841765fc0f2'
assert auth['fail_checks'] == 0 and auth['accepted_count'] == 1
graph = dict(projected['complete_import_map']); by = {x['module']: x for x in projected['accepted_rows'] + accepted}
assert len(by) == 49
six = ROOT / 'runtime_pending/actual_continuation/six_ten_fifth_cast_repair'
six_api = read(six / 'SOURCE_COMPLETE_API.json'); six_module = 'P196.W20ScalarT240.Terminal0SixTenFifth'
assert by[six_module]['source']['git_blob'] == '775098fb3df0750822482b0a09df0412335ab0e5'
current_six = {x['qualified_name']: x for x in six_api['own']}
for row in api['whole_sources']:
    if row['module'] not in by: continue
    original = by[row['module']]
    if row['module'] == six_module:
        assert row['pin']['git_blob'] == '16dfecbb8c5b97b85dcd7500484cc2608df8c27a'
        continue
    if 'source' in original: assert row['pin'] == original['source'], row['module']
    else: assert row['pin']['sha256'] == original['source_sha256'], row['module']
for row in api['called']:
    if row['module'] == six_module: assert row['type'] == current_six[row['qualified_name']]['type']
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
assert len(originals) == 49 and len(order) == len(set(order)) == 51
assert all(all(dep == 'Std' or dep in order[:i] for dep in graph[name]) for i, name in enumerate(order))
graph = {name: graph[name] for name in order}; installed = []
for name in originals:
    row = by[name]; path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
    installed.append(row)
scope = {'subjects': 2, 'original_imports': 49, 'total_modules': 51, 'prints': 15, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
limits = declared['limits']; assert limits == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes(); assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
history = {'projection': pin((DONOR / 'PROJECTION.json').read_bytes()), 'accepted_rows': pin((DONOR / 'ACCEPTED_ORIGINALS.json').read_bytes()), 'authentication': pin((DONOR / 'AUTHENTICATION.json').read_bytes())}
authorization = {'text': 'Root standing authorization continues the smallest unheld actual cone after c0e629 acceptance. Exact Frontier cee038 and d7e1 sources have complete435 author/interface checks. All49 current accepted originals are restore-only; historical16df source is retained separately from accepted775098 with its exact type-preserving cast inverse. Each new source has one bounded original invocation.',
                 'source_handoff': pins['HANDOFF.json'], 'source_api': pins['API.json'], 'source_scope': pins['NATIVE_SCOPE.json'], 'source_comparison': pins['COMPARISON.json'],
                 'SixTen_current_api': pin((six / 'SOURCE_COMPLETE_API.json').read_bytes()), 'SixTen_cast_inverse': pin((six / 'SOURCE_WHOLE_INVERSE.json').read_bytes()), 'accepted_history': history, 'scope': scope}
config = {'schema': 'p196-local-return-three-pair-v1', 'owner': 'runtime_setup', 'authorization': authorization, 'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': x['module'], 'source_file': x['local_path'], 'pin': x['pin'], 'prints': x['prints'], 'prior_status': 'UNCHANGED_SOURCE_NOT_INVOKED', 'depends_on_subjects': x['subject_dependencies']} for x in subjects],
          'excluded': ['held manager420 sources', 'Root-reserved source invocations', 'paused ed316/f3e2', 'accepted recompilation']}
hydration = {'schema': 'p196-return-three-pair-originals-v1', 'status': 'EXACT_49_ORIGINALS_INSTALLED_READ_ONLY', 'installed': installed,
             'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0, 'history': {'accepted_history': history, 'source_scope': pins['NATIVE_SCOPE.json']}}
projection = {'schema': 'p196-return-three-pair-current-projection-v1', 'scope': scope, 'dependency_order': order, 'complete_import_map': graph, 'accepted_rows': installed, 'source_scope': pins['NATIVE_SCOPE.json'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_six_ten_once.py'; old_runner = old_path.read_text(); runner = old_runner; ops = []
for before, after in [('actual_continuation/six_ten_fifth', 'actual_continuation/return_three_pair'), ('local_six_ten_attempt01', 'local_return_three_attempt01'),
                      ('EXACT_30_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_49_ORIGINALS_INSTALLED_READ_ONLY'), ('==30', '==49'),
                      ('sum(len(s["prints"]) for s in config["sources"])==13', 'sum(len(s["prints"]) for s in config["sources"])==15'),
                      ('p196-local-six-ten-fifth', 'p196-local-return-three-pair')]:
    n = runner.count(before); assert n > 0, before
    runner = runner.replace(before, after); ops.append({'before': before, 'after': after, 'occurrences': n})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old_runner
free = shutil.disk_usage(ROOT).free; assert free >= 268435456 + sum(x['object']['bytes'] for x in installed)
BASE.mkdir(); output = {}
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]: output[name] = dump(name, value)
output['AGENTS_CURRENT.md'] = write('AGENTS_CURRENT.md', policy)
for name in expected: output['SOURCE_' + name] = write('SOURCE_' + name, (AUTHOR / name).read_bytes())
output['SIX_TEN_CURRENT_API.json'] = write('SIX_TEN_CURRENT_API.json', (six / 'SOURCE_COMPLETE_API.json').read_bytes())
output['SIX_TEN_CAST_INVERSE.json'] = write('SIX_TEN_CAST_INVERSE.json', (six / 'SOURCE_WHOLE_INVERSE.json').read_bytes())
output['runner'] = write('run_local_return_three_once.py', runner.encode())
output['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()), 'current': output['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': output, 'free_bytes': free}))
