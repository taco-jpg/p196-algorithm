from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'semantic_pending/fifth_thirteen_direct/packet'
PREV = ROOT / 'runtime_pending/actual_continuation/early_nine'
BASE = ROOT / 'runtime_pending/actual_continuation/fifth_thirteen_actual'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    with (BASE / name).open('xb') as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)
def dump(name, value): return write(name, (json.dumps(value, indent=2) + '\n').encode())

assert not BASE.exists(), 'scope exists; reconcile instead of recreating'
h = read(AUTHOR / 'HANDOFF.json'); a = read(AUTHOR / 'COMPLETE_API.json')
g = read(AUTHOR / 'NATIVE_PROJECTION.json'); c = read(AUTHOR / 'COMPARISON.json')
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == '993e331ecf2efdb878a296548466ce9e321d6117'
for filename, key in [('COMPLETE_API.json', 'api'), ('NATIVE_PROJECTION.json', 'projection'), ('COMPARISON.json', 'comparison'), ('WHOLE_INVERSE.json', 'inverse')]:
    assert pin((AUTHOR / filename).read_bytes()) == h[key]
assert c['passed'] == 400 and c['failed'] == [] and len(a['own']) == 2
assert len(g['subjects']) == 1
subject = g['subjects'][0]; module = subject['module']; raw = Path(subject['local_source']).read_bytes()
assert pin(raw) == subject['source'] == h['source']
assert h['source']['git_blob'] == '58f600145a230cd5d6dea91ed70c8e759c9745bb'
text = raw.decode(); ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
assert [ns + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)] == subject['prints']
assert len(subject['prints']) == 1
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*module.split('.')).with_suffix('.olean')).exists()
for own in a['own']:
    assert own['module'] == module and own['full'] in text
    assert pin(own['full'].encode()) == own['full_pin']
    assert own['type'] + own['separator'] + own['body'] == own['full']
graph = g['complete_import_map']; order = g['dependency_order']
assert re.findall(r'^import (\S+)', text, re.M) == graph[module]
assert len(order) == len(set(order)) == 40 and order[-1] == module
for i, name in enumerate(order):
    assert all(dep == 'Std' or dep in order[:i] for dep in graph[name])
by = {x['module']: x for x in g['accepted_rows']}
assert len(by) == len(g['accepted_rows']) == 39 and set(by) == set(order[:-1])
direct_raw = (ROOT / 'runtime_pending/checkpoint245/ROOT_DIRECT_EIGHT_HYDRATION.json').read_bytes()
direct = json.loads(direct_raw)
assert pin(direct_raw)['git_blob'] == 'c069f7001d76863dacc3c2ddc92abdeb41e1f5af'
assert direct['status'] == 'TWO_EXACT_ORIGINALS_READ_ONLY' and len(direct['installed']) == 2
for row in direct['installed']:
    assert by[row['module']]['source'] == row['source'] and by[row['module']]['object'] == row['object']
    by[row['module']] = row
installed = []
for name in order[:-1]:
    row = by[name]
    if 'path' not in row:
        assert name == 'P196.W20ScalarT240.LatePrefixBoundary'
        row = {**row, 'path': row['object_path'], 'read_only': True}
    p = Path(row['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0
    installed.append(row)
scope = {'subjects': 1, 'original_imports': 39, 'total_modules': 40, 'prints': 1,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
limits = {'wall_seconds_per_source': g['limits']['wall_seconds'],
          'address_space_bytes': g['limits']['address_space_bytes'], 'threads': g['limits']['threads']}
assert limits == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root assigned exact58f600 after the fifth4/3 providers. All39 accepted suppliers are restored only. Runtime retains subsequent ed316/f3e2, while new Root D13 cover/zero/complete originals remain excluded.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': h['api'],
                 'source_scope': h['projection'], 'source_comparison': h['comparison'],
                 'direct_raw_hydration': pin(direct_raw), 'scope': scope}
config = {'schema': 'p196-local-fifth-thirteen-actual-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': module, 'source_file': subject['local_source'], 'pin': subject['source'],
                       'prints': subject['prints'], 'prior_status': 'CHANGED_IMPORT_SUPPLIER_SOURCE_NOT_PREVIOUSLY_INVOKED',
                       'depends_on_subjects': []}],
          'excluded': ['historical held95d supplier', 'manager420 cf44/1265/792bd', 'all Root-reserved subjects', 'all accepted recompilation']}
hydration = {'schema': 'p196-fifth-thirteen-actual-originals-v1', 'status': 'EXACT_39_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'complete_author_graph': h['projection'], 'qualifications': g['qualifications'],
                         'prior_history': g['history'], 'Root_direct_raw_hydration': pin(direct_raw)}}
projection = {'schema': 'p196-fifth-thirteen-actual-current-projection-v1', 'scope': scope,
              'dependency_order': order, 'complete_import_map': graph, 'accepted_rows': installed,
              'source_scope': h['projection'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_31e461_once.py'; old_runner = old_path.read_text(); runner = old_runner
edits = [('runtime_pending/actual_continuation/early_nine', 'runtime_pending/actual_continuation/fifth_thirteen_actual'),
         ('local_31e461_attempt01', 'local_58f600_attempt01'),
         ('EXACT_34_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_39_ORIGINALS_INSTALLED_READ_ONLY'),
         ('==34', '==39'),
         ('sum(len(s["prints"]) for s in config["sources"])==2', 'sum(len(s["prints"]) for s in config["sources"])==1'),
         ('p196-local-early-nine', 'p196-local-fifth-thirteen-actual')]
ops = []
for before, after in edits:
    n = runner.count(before); assert n > 0, before
    runner = runner.replace(before, after); ops.append({'before': before, 'after': after, 'occurrences': n})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old_runner
free = shutil.disk_usage(ROOT).free
assert free >= 268435456 + sum(x['object']['bytes'] for x in installed)
BASE.mkdir(); pins = {}
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]: pins[name] = dump(name, value)
for name, data in [('AGENTS_CURRENT.md', policy), ('SOURCE_HANDOFF.json', (AUTHOR / 'HANDOFF.json').read_bytes()),
                   ('SOURCE_API.json', (AUTHOR / 'COMPLETE_API.json').read_bytes()),
                   ('SOURCE_PROJECTION.json', (AUTHOR / 'NATIVE_PROJECTION.json').read_bytes()),
                   ('SOURCE_COMPARISON.json', (AUTHOR / 'COMPARISON.json').read_bytes()),
                   ('SOURCE_INVERSE.json', (AUTHOR / 'WHOLE_INVERSE.json').read_bytes()), ('DIRECT_RAW_HYDRATION.json', direct_raw)]:
    pins[name] = write(name, data)
pins['runner'] = write('run_local_58f600_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()),
    'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED_AFTER_FIFTH3', 'scope': scope, 'pins': pins, 'free_bytes': free}))
