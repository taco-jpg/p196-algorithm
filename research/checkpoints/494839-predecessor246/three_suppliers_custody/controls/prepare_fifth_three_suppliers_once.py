from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'frontier_pending/fifth_three_direct/packet'
GRAPH_SOURCE = ROOT / 'semantic_pending/fifth_thirteen_direct/packet/NATIVE_PROJECTION.json'
PREV = ROOT / 'runtime_pending/actual_continuation/fifth_four_direct'
BASE = ROOT / 'runtime_pending/actual_continuation/fifth_three_suppliers'
SHARED = 'P196.W20ScalarT240.Terminal76ThreeFourSixthTransport'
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
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == 'b2a78a442386cfccbbd196bcae04df8f2a3c6e56'
for filename, key in [('COMPLETE_API.json', 'complete_api'), ('NATIVE_SCOPE.json', 'native_scope'), ('COMPARISON.json', 'comparison')]:
    assert pin((AUTHOR / filename).read_bytes()) == h[key]
assert c['pass'] == 588 and c['fail'] == 0 and len(a['own']) == 11
subjects = s['subjects']; modules = [x['module'] for x in subjects]
assert len(subjects) == len(set(modules)) == 3
assert [x['source']['git_blob'] for x in subjects] == ['6d13d6f6800bc00518cf6fcda02c9d6e57eeeda6', '49f336f8d36d5dddecbcf4be89930f6e44cf178f', '629178b831ef1cca402b5c6654159265b6595f6c']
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
assert [len(x['prints']) for x in subjects] == [1, 5, 3]
subjects = subjects[:2]; modules = [x['module'] for x in subjects]
assert len(subjects) == 2 and sum(len(x['prints']) for x in subjects) == 6
g = read(GRAPH_SOURCE)
assert pin(GRAPH_SOURCE.read_bytes())['git_blob'] == 'a3eacd4719da38255c4cb9e5bea30f54b063a68f'
prior_scope = read(PREV / 'SOURCE_SCOPE.json')
assert pin((PREV / 'SOURCE_SCOPE.json').read_bytes())['git_blob'] == 'c092844e018be19ae999b1a08baa18ae33160379'
prior_shared = next(x for x in prior_scope['subjects'] if x['module'] == SHARED)
assert prior_shared['source'] == s['shared_pending_dependency']['source']
graph = dict(g['complete_import_map']); graph[SHARED] = prior_shared['imports']
for x in subjects: graph[x['module']] = x['imports']
seen, all_order = set(), []
def visit(module):
    if module == 'Std' or module in seen: return
    for dep in graph[module]: visit(dep)
    seen.add(module); all_order.append(module)
for module in modules: visit(module)
original_order = [m for m in all_order if m not in modules]
assert len(original_order) == 35 and len(all_order) == 37
order = original_order + modules
for i, module in enumerate(order):
    assert all(dep == 'Std' or dep in order[:i] for dep in graph[module])
by = {x['module']: x for x in g['accepted_rows']}
prior_auth_raw = (PREV / 'AUTHENTICATION.json').read_bytes()
prior_auth = json.loads(prior_auth_raw)
assert prior_auth['status'] == 'ORIGINAL_OUTCOMES_AUTHENTICATED' and prior_auth['fail_checks'] == 0
shared_rows_raw = (PREV / 'ACCEPTED_ORIGINALS.json').read_bytes()
shared_row = next(x for x in json.loads(shared_rows_raw) if x['module'] == SHARED)
assert shared_row['source'] == prior_shared['source'] and shared_row['authentication'] == pin(prior_auth_raw)
shared_observation = next(x for x in prior_auth['source_outcomes'] if x['module'] == SHARED)
assert shared_observation['status'] == 'PASS' and shared_observation['object'] == shared_row['object']
assert shared_observation['result'] == shared_row['process']
by[SHARED] = shared_row
installed = []
for module in original_order:
    row = by[module]
    if 'path' not in row:
        assert module == 'P196.W20ScalarT240.LatePrefixBoundary'
        row = {**row, 'path': row['object_path'], 'read_only': True}
    path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
    installed.append(row)
frontier_modules = ['P196.W20ScalarT240.' + name for name in ['Terminal76BoundaryAlgebra', 'Terminal0SixFourthReturn', 'LatePrefixTransport', 'LatePrefixBoundary', 'ColumnNormalization']]
assert set(frontier_modules) <= set(original_order)
assert set(s['accepted_frontier_sources']) == {by[name]['source']['git_blob'] for name in frontier_modules}
assert by['P196.W20ScalarT240.Terminal0SixFourthReturn']['object'] == s['early_original']['object']
scope = {'subjects': 2, 'original_imports': 35, 'total_modules': 37, 'prints': 6,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root assigned the fifth3 providers. This exact first-two subset invokes only the unchanged arithmetic and direct-return suppliers while the failed fifth4 proof is repaired. All35 imports remain restore-only;629178 is unentered and excluded from this batch. Shared4872 metadata is historical here and is not an installed import.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': h['complete_api'],
                 'source_scope': h['native_scope'], 'source_comparison': h['comparison'],
                 'accepted_graph': pin(GRAPH_SOURCE.read_bytes()), 'shared_original_authentication': pin(prior_auth_raw), 'shared_accepted_rows': pin(shared_rows_raw), 'scope': scope}
config = {'schema': 'p196-local-fifth-three-suppliers-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': s['limits'],
          'sources': [{'module': x['module'], 'source_file': x['local_path'], 'pin': x['source'], 'prints': x['prints'],
                       'prior_status': 'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED',
                       'depends_on_subjects': [m for m in x['imports'] if m in modules]} for x in subjects],
          'excluded': ['historical Core6a65', 'held phase73 and95d suppliers', 'manager420 cf44/1265/792bd', 'all Root-reserved subjects', 'all accepted recompilation']}
hydration = {'schema': 'p196-fifth-three-suppliers-originals-v1', 'status': 'EXACT_35_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'complete_author_graph': pin(GRAPH_SOURCE.read_bytes()), 'qualifications': g['qualifications'],
                         'prior_history': g['history'], 'preserved_shared_authentication': pin(prior_auth_raw), 'preserved_shared_accepted_rows': pin(shared_rows_raw)}}
projection = {'schema': 'p196-fifth-three-suppliers-current-projection-v1', 'scope': scope, 'dependency_order': order,
              'complete_import_map': {m: graph[m] for m in order}, 'accepted_rows': installed,
              'source_scope': h['native_scope'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_fifth4_once.py'; old_runner = old_path.read_text(); runner = old_runner
edits = [('runtime_pending/actual_continuation/fifth_four_direct', 'runtime_pending/actual_continuation/fifth_three_suppliers'),
         ('local_fifth4_attempt01', 'local_fifth3_suppliers_attempt01'),
         ('EXACT_37_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_35_ORIGINALS_INSTALLED_READ_ONLY'),
         ('==37', '==35'), ('["dependency_order"][:-3]', '["dependency_order"][:-2]'),
         ('len(config["sources"])==3', 'len(config["sources"])==2'),
         ('len(passed)==3', 'len(passed)==2'),
         ('p196-local-fifth-four-direct', 'p196-local-fifth-three-suppliers')]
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
                  ('ACCEPTED_GRAPH.json', GRAPH_SOURCE.read_bytes()), ('SHARED_AUTHENTICATION.json', prior_auth_raw),
                  ('SHARED_ACCEPTED_ROWS.json', shared_rows_raw)]: pins[name] = write(name, raw)
pins['runner'] = write('run_local_fifth3_suppliers_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()),
    'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
