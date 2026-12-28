from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'semantic_pending/six_ten_fifth/packet'
BASE = ROOT / 'runtime_pending/actual_continuation/six_ten_fifth'
PREV = ROOT / 'runtime_pending/actual_continuation/late_three_no_eight'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    with (BASE / name).open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)
def dump(name, x): return write(name, (json.dumps(x, indent=2) + '\n').encode())
assert not BASE.exists(), 'scope exists; reconcile'
expected = {
    'HANDOFF.json': 'beae1076c08836495bfb281e1f861f9cc923de73',
    'INDEX.json': '096298fa559bec06af916b58f669b436de1c33fc',
    'COMPLETE_API.json': '22c7b935c735cc87ea19f67e15a63cd555c34373',
    'NATIVE_PROJECTION.json': '67addd9d3d96f156b9bafc90b031b3fdb09482cd',
    'SOURCE_INDEX.json': '3ec107aaa030a5b71646e54f7078da1f043c5ab0',
    'STATIC_COMPARISON.json': '4b8bdec15021308bc4c2f6496733ad1157d9f5f5'}
pins = {}
for name, sha in expected.items():
    pins[name] = pin((AUTHOR / name).read_bytes())
    assert pins[name]['git_blob'] == sha, name
declared = read(AUTHOR / 'NATIVE_PROJECTION.json')
api = read(AUTHOR / 'COMPLETE_API.json')
comparison = read(AUTHOR / 'STATIC_COMPARISON.json')
assert comparison['passed'] == 384 and comparison['failed'] == []
assert declared['counts'] == {'new_sources': 2, 'accepted_imports': 30, 'total_modules': 32, 'prints': 13}
assert len(api['own']) == 15 and len(api['called']) == 18 and len(api['whole_sources']) == 11 and len(api['prints']) == 13
whole = {x['module']: x for x in api['whole_sources']}
for row in api['whole_sources']:
    assert pin(row['source_text'].encode()) == row['pin']
    assert (AUTHOR / row['path']).read_bytes() == row['source_text'].encode()
for row in api['own'] + api['called']:
    assert row['full'] == row['type'] + row['separator'] + row['body']
    assert pin(row['full'].encode()) == row['full_pin']
    assert pin(row['type'].encode()) == row['type_pin'] and pin(row['body'].encode()) == row['body_pin']
    assert row['full'] in whole[row['module']]['source_text']
subjects = declared['subjects']
assert [x['source']['git_blob'] for x in subjects] == ['cb14b5dc32549e928a5df2b7acfde70540ac6b82', '16dfecbb8c5b97b85dcd7500484cc2608df8c27a']
selected = [x['module'] for x in subjects]
graph = declared['complete_import_map']
old_order = declared['dependency_order']
assert len(old_order) == len(set(old_order)) == len(graph) == 32
assert all(all(d == 'Std' or d in old_order[:i] for d in graph[m]) for i, m in enumerate(old_order))
for i, subject in enumerate(subjects):
    raw = Path(subject['local_source']).read_bytes(); text = raw.decode()
    assert pin(raw) == subject['source'] == whole[subject['module']]['pin']
    assert re.findall(r'^import (\S+)', text, re.M) == graph[subject['module']]
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    names = [ns + '.' + name for name in re.findall(r'^#print axioms (\S+)', text, re.M)]
    assert names == [p['name'] for p in subject['prints']] and len(names) == [9, 4][i]
    assert subject['native_status'] == 'NOT_INVOKED'
    assert 'set_option maxHeartbeats 8000000' in text and 'set_option maxRecDepth 10000' in text
    assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
    assert not (ROOT / 'root_pending/checkpoint235/native/objects' / Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
originals = [m for m in old_order if m not in selected]
order = originals + selected
assert len(originals) == 30 and all(all(d == 'Std' or d in order[:i] for d in graph[m]) for i, m in enumerate(order))
by = {x['module']: x for x in declared['accepted_rows']}
assert len(by) == len(declared['accepted_rows']) == 30 and set(by) == set(originals)
installed = []
for module in originals:
    row = by[module]
    p = Path(row['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0, module
    installed.append(row)
assert declared['limits'] == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1, 'maxHeartbeats': 8000000, 'maxRecDepth': 10000}
limits = {k: declared['limits'][k] for k in ['wall_seconds_per_source', 'address_space_bytes', 'threads']}
scope = {'subjects': 2, 'original_imports': 30, 'total_modules': 32, 'prints': 13, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {
    'text': 'Root explicitly releases the sole first native invocations of exact SixTen cb14b5/16dfec under the closed384 source/interface packet. Each source runs once; any genuine failure is retained and repaired before consumers. Accepted imports remain restore-only. Current c0e629 joins only after both pass.',
    'source_handoff': pins['HANDOFF.json'], 'source_api': pins['COMPLETE_API.json'],
    'source_scope': pins['NATIVE_PROJECTION.json'], 'source_comparison': pins['STATIC_COMPARISON.json'], 'scope': scope}
config = {'schema': 'p196-local-six-ten-fifth-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': x['module'], 'source_file': x['local_source'], 'pin': x['source'],
                       'prints': [p['name'] for p in x['prints']], 'prior_status': 'UNCHANGED_SOURCE_NOT_INVOKED',
                       'depends_on_subjects': [d for d in graph[x['module']] if d in selected]} for x in subjects],
          'excluded': ['EarlyJoinActual c0e629 until current pair passes', 'paused ed316/f3e2', 'held manager420 sources', 'Root-reserved invocations', 'accepted recompilation']}
hydration = {'schema': 'p196-six-ten-fifth-originals-v1', 'status': 'EXACT_30_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'original_projection': pins['NATIVE_PROJECTION.json'], 'author_snapshot_retained': True}}
projection = {'schema': 'p196-six-ten-fifth-current-projection-v1', 'scope': scope, 'dependency_order': order,
              'complete_import_map': {m: graph[m] for m in order}, 'accepted_rows': installed,
              'source_scope': pins['NATIVE_PROJECTION.json'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_late_no_eight_once.py'
old_runner = old_path.read_text(); runner = old_runner; ops = []
for before, after in [('actual_continuation/late_three_no_eight', 'actual_continuation/six_ten_fifth'),
                      ('local_late_no_eight_attempt01', 'local_six_ten_attempt01'),
                      ('EXACT_43_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_30_ORIGINALS_INSTALLED_READ_ONLY'),
                      ('==43', '==30'),
                      ('sum(len(s["prints"]) for s in config["sources"])==2', 'sum(len(s["prints"]) for s in config["sources"])==13'),
                      ('p196-local-late-three-no-eight', 'p196-local-six-ten-fifth')]:
    n = runner.count(before); assert n > 0, before
    runner = runner.replace(before, after); ops.append({'before': before, 'after': after, 'occurrences': n})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old_runner
free = shutil.disk_usage(ROOT).free
assert free >= 268435456 + sum(x['object']['bytes'] for x in installed)
BASE.mkdir(); output = {}
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]: output[name] = dump(name, value)
output['AGENTS_CURRENT.md'] = write('AGENTS_CURRENT.md', policy)
for name in expected: output['SOURCE_' + name] = write('SOURCE_' + name, (AUTHOR / name).read_bytes())
output['runner'] = write('run_local_six_ten_once.py', runner.encode())
output['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()),
    'current': output['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': output, 'free_bytes': free}))
