from pathlib import Path
import copy, hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
PREV = ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_actual_source03'
ALG = ROOT / 'runtime_pending/actual_continuation/six_eleven_fourteen_algebra'
AUTHOR = ROOT / 'semantic_pending/six_eleven_fourteen/packet'
BASE = ROOT / 'runtime_pending/actual_continuation/six_eleven_fourteen_actual'
MODULE = 'P196.W20ScalarT240.Terminal0SixElevenFourteen'

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def read(p):
    return json.loads(p.read_bytes())

def write(name, b):
    p = BASE / name
    with p.open('xb') as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    assert p.read_bytes() == b
    return pin(b)

def dump(name, value):
    return write(name, (json.dumps(value, indent=2) + '\n').encode())

assert not BASE.exists(), 'scope exists; reconcile instead of recreating'
h = read(AUTHOR / 'HANDOFF.json')
p = read(AUTHOR / 'NATIVE_PROJECTION.json')
a = read(AUTHOR / 'COMPLETE_API.json')
c = read(AUTHOR / 'COMPARISON.json')
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == 'ac502e720a1e39b78b10889a1929299834c44a32'
for filename, key in [('NATIVE_PROJECTION.json', 'projection'), ('COMPLETE_API.json', 'api'), ('COMPARISON.json', 'comparison')]:
    assert pin((AUTHOR / filename).read_bytes()) == h[key]
assert c['count'] == c['passed'] == 382 and c['failed'] == []
subject = next(x for x in p['subjects'] if x['module'] == MODULE)
source = Path(subject['local_source']).read_bytes()
assert pin(source) == subject['source']
assert subject['source']['git_blob'] == '2320faf96e0da3b7914cbf6ead820a7b02231b71'
text = source.decode()
namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
prints = [namespace + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)]
assert prints == [x['name'] for x in subject['prints']] and len(prints) == 6
own = [x for x in a['own'] if x['module'] == MODULE]
assert len(own) == 8
for row in own:
    assert pin(row['full'].encode()) == row['full_pin'] and row['full'] in text
    assert row['type'] + row['separator'] + row['body'] == row['full']
current_api = read(PREV / 'SOURCE_API.json')
current_interfaces = {x['qualified_name']: x for x in current_api['own']}
interface_bindings = []
for called in a['called']:
    if called['module'] == 'P196.W20ScalarT240.Terminal0SixElevenFifth':
        current = current_interfaces[called['qualified_name']]
        assert current['type'] == called['type'] and current['type_pin'] == called['type_pin']
        interface_bindings.append({'declaration': called['qualified_name'], 'type': called['type_pin'],
                                   'historical_source': called['source'], 'current_source': current['source']})
assert len(interface_bindings) == 2
graph = p['complete_import_map']
assert re.findall(r'^import (\S+)', text, re.M) == graph[MODULE]
old_projection = read(PREV / 'PROJECTION.json')
for module, imports in old_projection['complete_import_map'].items():
    assert graph[module] == imports
seen, order = set(), []
def visit(module):
    if module == 'Std' or module in seen:
        return
    for dependency in graph[module]:
        visit(dependency)
    seen.add(module)
    order.append(module)
visit(MODULE)
assert len(order) == 34 and order[-1] == MODULE
old = read(PREV / 'IMPORTS.json')
assert old['status'] == 'EXACT_31_ORIGINALS_INSTALLED_READ_ONLY' and len(old['installed']) == 31
extra_rows = []
for location, source_sha, expected_checks in [(PREV, '299f4920008275a86fc2cca40c171445394cfb8c', 52),
                                             (ALG, 'c9ddd6f93d0a56a604e917b8bea104fc6357a5f5', 28)]:
    auth_raw = (location / 'AUTHENTICATION.json').read_bytes()
    auth = json.loads(auth_raw)
    row = read(location / 'ACCEPTED_ORIGINAL.json')
    assert auth['pass_checks'] == expected_checks and auth['fail_checks'] == 0
    assert row['source']['git_blob'] == source_sha and row['authentication'] == pin(auth_raw)
    assert row['qualification'] == 'LOCAL_OFFICIAL_SOURCE_PROCESS_AXIOMS_PASS_RAW_VERIFIED_RESTORE_ONLY'
    extra_rows.append(row)
by = {x['module']: x for x in old['installed'] + extra_rows}
assert len(by) == 33 and set(by) == set(order[:-1])
installed = [by[module] for module in order[:-1]]
for row in installed:
    path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*MODULE.split('.')).with_suffix('.olean')).exists()
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
scope = {'subjects': 1, 'original_imports': 33, 'total_modules': 34, 'prints': 6,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
authorization = {'text': 'Root assigned the unchanged early sixth refinement after its exact prerequisites pass. Invoke only Actual2320; current Actual299f, Algebra59bf, Algebra c9 and all other accepted imports are restore-only.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()),
                 'source_api': h['api'], 'source_projection': h['projection'], 'source_comparison': h['comparison'],
                 'current_actual_authentication': extra_rows[0]['authentication'],
                 'current_algebra_authentication': extra_rows[1]['authentication'],
                 'current_actual_interfaces': interface_bindings, 'scope': scope}
config = {'schema': 'p196-local-six-eleven-fourteen-actual-v1', 'owner': 'runtime_setup',
          'authorization': authorization, 'policy': pin(policy), 'scope': scope,
          'limits': {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1},
          'sources': [{'module': MODULE, 'source_file': subject['local_source'], 'pin': subject['source'],
                       'prints': prints, 'prior_status': 'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED', 'depends_on_subjects': []}],
          'excluded': ['all accepted source compilation including 59bf, 299f and c9ddd6',
                       'all Root-reserved sources', 'manager420 cf44/1265/792bd']}
hydration = {'schema': 'p196-six-eleven-fourteen-actual-originals-v1',
             'status': 'EXACT_33_ORIGINALS_INSTALLED_READ_ONLY', 'installed': installed,
             'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'preceding_original_import_history': old['history'],
                         'current_actual_original': extra_rows[0], 'current_algebra_original': extra_rows[1],
                         'author_projection': h['projection']}}
projection = {'schema': 'p196-six-eleven-fourteen-actual-projection-v1', 'scope': scope,
              'dependency_order': order, 'complete_import_map': {m: graph[m] for m in order},
              'accepted_rows': installed, 'author_projection': h['projection'],
              'author_subject_bytes_unchanged': True, 'historical_pending_statuses_preserved_in_source_projection': True,
              'current_actual_interfaces': interface_bindings}
old_path = PREV / 'run_local_299f49_once.py'
old_runner = old_path.read_text()
runner = old_runner
edits = [('runtime_pending/actual_continuation/six_eleven_fifth_actual_source03', 'runtime_pending/actual_continuation/six_eleven_fourteen_actual'),
         ('local_299f49_attempt01', 'local_2320fa_attempt01'),
         ('EXACT_31_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_33_ORIGINALS_INSTALLED_READ_ONLY'),
         ('==31', '==33'),
         ('p196-local-six-eleven-fifth-actual-source03', 'p196-local-six-eleven-fourteen-actual')]
ops = []
for before, after in edits:
    count = runner.count(before)
    assert count > 0, before
    runner = runner.replace(before, after)
    ops.append({'before': before, 'after': after, 'occurrences': count})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']
    back = back.replace(op['after'], op['before'])
assert back == old_runner
free = shutil.disk_usage(ROOT).free
assert free >= 268435456 + sum(x['object']['bytes'] for x in installed)
BASE.mkdir()
pins = {}
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]:
    pins[name] = dump(name, value)
for name, raw in [('AGENTS_CURRENT.md', policy), ('SOURCE_HANDOFF.json', (AUTHOR / 'HANDOFF.json').read_bytes()),
                  ('SOURCE_API.json', (AUTHOR / 'COMPLETE_API.json').read_bytes()),
                  ('SOURCE_PROJECTION.json', (AUTHOR / 'NATIVE_PROJECTION.json').read_bytes()),
                  ('SOURCE_COMPARISON.json', (AUTHOR / 'COMPARISON.json').read_bytes()),
                  ('CURRENT_ACTUAL_AUTHENTICATION.json', (PREV / 'AUTHENTICATION.json').read_bytes()),
                  ('CURRENT_ALGEBRA_AUTHENTICATION.json', (ALG / 'AUTHENTICATION.json').read_bytes())]:
    pins[name] = write(name, raw)
pins['runner'] = write('run_local_2320fa_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline': pin(old_runner.encode()),
    'baseline_path': str(old_path), 'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
