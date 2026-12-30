from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'frontier_pending/fifth_four_direct/packet'
GRAPH_SOURCE = ROOT / 'semantic_pending/fifth_thirteen_direct/packet/NATIVE_PROJECTION.json'
PREV = ROOT / 'runtime_pending/actual_continuation/early_nine'
BASE = ROOT / 'runtime_pending/actual_continuation/fifth_four_direct'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    p = BASE / name
    with p.open('xb') as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
    return pin(b)
def dump(name, value): return write(name, (json.dumps(value, indent=2) + '\n').encode())
assert not BASE.exists(), 'scope exists; reconcile instead of recreating'
h = read(AUTHOR / 'HANDOFF.json'); a = read(AUTHOR / 'COMPLETE_API.json')
s = read(AUTHOR / 'NATIVE_SCOPE.json'); c = read(AUTHOR / 'COMPARISON.json')
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == 'd13627639a2fa6cabd2312a76f666cc2ffb789d1'
for filename, key in [('COMPLETE_API.json', 'complete_api'), ('NATIVE_SCOPE.json', 'native_scope'), ('COMPARISON.json', 'comparison')]:
    assert pin((AUTHOR / filename).read_bytes()) == h[key]
assert c['pass'] == 570 and c['fail'] == 0 and len(a['own']) == 8
subjects = s['subjects']; modules = [x['module'] for x in subjects]
assert len(subjects) == len(set(modules)) == 3
assert [x['source']['git_blob'] for x in subjects] == ['2276000004d5a15c3f20ff546db39741a6568a5a', '4872e37e9b39ff776232e1e840fdff81a73bc185', '9f79923017f96ed97efa4fbaa3874d7f624e14ae']
source_texts = {}
for subject in subjects:
    raw = Path(subject['local_path']).read_bytes(); assert pin(raw) == subject['source']
    text = raw.decode(); source_texts[subject['module']] = text
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    prints = [ns + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)]
    assert prints == subject['prints']
    assert re.findall(r'^import (\S+)', text, re.M) == subject['imports']
    assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*subject['module'].split('.')).with_suffix('.olean')).exists()
for own in a['own']:
    assert own['module'] in source_texts and own['full'] in source_texts[own['module']]
    assert pin(own['full'].encode()) == own['full_pin'] and own['type'] + own['separator'] + own['body'] == own['full']
assert [len(x['prints']) for x in subjects] == [1, 3, 2]
g = read(GRAPH_SOURCE)
assert pin(GRAPH_SOURCE.read_bytes())['git_blob'] == 'a3eacd4719da38255c4cb9e5bea30f54b063a68f'
graph = dict(g['complete_import_map'])
for x in subjects: graph[x['module']] = x['imports']
seen, all_order = set(), []
def visit(module):
    if module == 'Std' or module in seen: return
    for dep in graph[module]: visit(dep)
    seen.add(module); all_order.append(module)
for module in modules: visit(module)
original_order = [m for m in all_order if m not in modules]
assert len(original_order) == 37 and len(all_order) == 40
order = original_order + modules
for i, module in enumerate(order):
    assert all(dep == 'Std' or dep in order[:i] for dep in graph[module])
by = {x['module']: x for x in g['accepted_rows']}
direct_raw = (ROOT / 'runtime_pending/checkpoint245/ROOT_DIRECT_EIGHT_HYDRATION.json').read_bytes()
direct = json.loads(direct_raw)
assert direct['status'] == 'TWO_EXACT_ORIGINALS_READ_ONLY' and len(direct['installed']) == 2
for row in direct['installed']:
    assert by[row['module']]['source'] == row['source'] and by[row['module']]['object'] == row['object']
    by[row['module']] = row
installed = []
for module in original_order:
    row = by[module]
    if 'path' not in row:
        assert module == 'P196.W20ScalarT240.LatePrefixBoundary'
        row = {**row, 'path': row['object_path'], 'read_only': True}
    path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
    installed.append(row)
for frontier in s['direct_accepted_import_frontier']:
    row = by[frontier['module']]
    assert row['source'] == frontier['source']
    assert all(row['object'][key] == value for key, value in frontier['object'].items())
scope = {'subjects': 3, 'original_imports': 37, 'total_modules': 40, 'prints': 6,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root assigned the three exact fifth4 providers after early-nine. All37 accepted suppliers remain restore-only; historical Core6a65 and held actual wrappers are excluded.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': h['complete_api'],
                 'source_scope': h['native_scope'], 'source_comparison': h['comparison'],
                 'accepted_graph': pin(GRAPH_SOURCE.read_bytes()), 'direct_raw_hydration': pin(direct_raw), 'scope': scope}
config = {'schema': 'p196-local-fifth-four-direct-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': s['limits'],
          'sources': [{'module': x['module'], 'source_file': x['local_path'], 'pin': x['source'], 'prints': x['prints'],
                       'prior_status': 'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED',
                       'depends_on_subjects': [m for m in x['imports'] if m in modules]} for x in subjects],
          'excluded': ['historical Core6a65', 'held phase73 and95d suppliers', 'manager420 cf44/1265/792bd', 'all Root-reserved subjects', 'all accepted recompilation']}
hydration = {'schema': 'p196-fifth-four-direct-originals-v1', 'status': 'EXACT_37_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'complete_author_graph': pin(GRAPH_SOURCE.read_bytes()), 'qualifications': g['qualifications'],
                         'prior_history': g['history'], 'Root_direct_raw_hydration': pin(direct_raw)}}
projection = {'schema': 'p196-fifth-four-direct-current-projection-v1', 'scope': scope, 'dependency_order': order,
              'complete_import_map': {m: graph[m] for m in order}, 'accepted_rows': installed,
              'source_scope': h['native_scope'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_31e461_once.py'; old_runner = old_path.read_text(); runner = old_runner
edits = [('runtime_pending/actual_continuation/early_nine', 'runtime_pending/actual_continuation/fifth_four_direct'),
         ('local_31e461_attempt01', 'local_fifth4_attempt01'),
         ('EXACT_34_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_37_ORIGINALS_INSTALLED_READ_ONLY'),
         ('==34', '==37'), ('["dependency_order"][:-1]', '["dependency_order"][:-3]'),
         ('len(config["sources"])==1', 'len(config["sources"])==3'),
         ('sum(len(s["prints"]) for s in config["sources"])==2', 'sum(len(s["prints"]) for s in config["sources"])==6'),
         ('len(passed)==1', 'len(passed)==3'), ('p196-local-early-nine', 'p196-local-fifth-four-direct')]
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
for name, raw in [('AGENTS_CURRENT.md', policy), ('SOURCE_HANDOFF.json', (AUTHOR / 'HANDOFF.json').read_bytes()),
                  ('SOURCE_API.json', (AUTHOR / 'COMPLETE_API.json').read_bytes()), ('SOURCE_SCOPE.json', (AUTHOR / 'NATIVE_SCOPE.json').read_bytes()),
                  ('SOURCE_COMPARISON.json', (AUTHOR / 'COMPARISON.json').read_bytes()),
                  ('ACCEPTED_GRAPH.json', GRAPH_SOURCE.read_bytes()), ('DIRECT_RAW_HYDRATION.json', direct_raw)]: pins[name] = write(name, raw)
pins['runner'] = write('run_local_fifth4_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()),
    'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
