from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
PREV = ROOT / 'runtime_pending/actual_continuation/six_eleven_fourteen_actual'
AUTHOR = ROOT / 'frontier_pending/early_nine/packet'
BASE = ROOT / 'runtime_pending/actual_continuation/early_nine'
MODULE = 'P196.W20ScalarT240.Terminal0SixElevenNine'

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def read(p):
    return json.loads(p.read_bytes())

def write(name, b):
    p = BASE / name
    with p.open('xb') as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
    return pin(b)

def dump(name, value):
    return write(name, (json.dumps(value, indent=2) + '\n').encode())

assert not BASE.exists(), 'scope exists; reconcile instead of recreating'
h = read(AUTHOR / 'HANDOFF.json')
p = read(AUTHOR / 'NATIVE_PROJECTION.json')
a = read(AUTHOR / 'COMPLETE_API.json')
c = read(AUTHOR / 'COMPARISON.json')
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == '6ca6148dd59cf3821227271598e337a834a07359'
for filename, key in [('NATIVE_PROJECTION.json', 'native_projection'), ('COMPLETE_API.json', 'complete_api'), ('COMPARISON.json', 'comparison')]:
    assert pin((AUTHOR / filename).read_bytes()) == h[key]
assert c['summary'] == {'total': 430, 'passed': 430, 'failed': 0}
subject = p['subject']; assert subject['module'] == MODULE
source = Path(subject['local_path']).read_bytes()
assert pin(source) == subject['source'] == h['source']
assert subject['source']['git_blob'] == '31e461bb16d18d62b22c9bdef4b15b819329068f'
text = source.decode()
namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
prints = [namespace + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)]
assert prints == subject['prints'] == h['public_theorems'] and len(prints) == 2
assert len(a['own']) == 7
for row in a['own']:
    assert row['module'] == MODULE and pin(row['full'].encode()) == row['full_pin'] and row['full'] in text
    assert row['type'] + row['separator'] + row['body'] == row['full']
current_apis = [read(PREV / 'SOURCE_API.json'), read(ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_actual_source03/SOURCE_API.json')]
interfaces = {x['qualified_name']: x for api in current_apis for x in api['own']}
bindings = []
for row in a['called']:
    if row['qualified_name'] in interfaces:
        cur = interfaces[row['qualified_name']]
        assert pin(row['type'].encode()) == row['type_pin'] and pin(cur['type'].encode()) == cur['type_pin']
        trailing_space = row['type'] == cur['type'] + ' '
        assert row['type'] == cur['type'] or (trailing_space and row['source'] == cur['source'])
        bindings.append({'declaration': row['qualified_name'], 'type': cur['type_pin'],
                         'author_type': row['type_pin'], 'same_source_trailing_space_boundary': trailing_space,
                         'current_source': cur['source']})
assert len(bindings) >= 2
prior_projection = read(PREV / 'PROJECTION.json')
graph = dict(prior_projection['complete_import_map'])
graph[MODULE] = re.findall(r'^import (\S+)', text, re.M)
assert graph[MODULE] == [p['direct_import']['module']]
seen, order = set(), []
def visit(module):
    if module == 'Std' or module in seen: return
    for dep in graph[module]: visit(dep)
    seen.add(module); order.append(module)
visit(MODULE)
assert len(order) == 35 and order[-1] == MODULE
old = read(PREV / 'IMPORTS.json')
auth_raw = (PREV / 'AUTHENTICATION.json').read_bytes(); auth = json.loads(auth_raw)
accepted = read(PREV / 'ACCEPTED_ORIGINAL.json')
assert auth['pass_checks'] == 54 and auth['fail_checks'] == 0
assert accepted['authentication'] == pin(auth_raw)
assert accepted['source']['git_blob'] == p['direct_import']['source']
rows = old['installed'] + [accepted]
by = {x['module']: x for x in rows}
assert len(rows) == len(by) == 34 and set(by) == set(order[:-1])
installed = [by[m] for m in order[:-1]]
for row in installed:
    path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*MODULE.split('.')).with_suffix('.olean')).exists()
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
scope = {'subjects': 1, 'original_imports': 34, 'total_modules': 35, 'prints': 2,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
authorization = {'text': 'Root assigned the first native invocation of exact early-nine31e461 after accepted2320. All34 accepted imports are restore-only.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': h['complete_api'],
                 'source_projection': h['native_projection'], 'source_comparison': h['comparison'],
                 'current_actual_interfaces': bindings, 'preceding_authentication': pin(auth_raw), 'scope': scope}
config = {'schema': 'p196-local-early-nine-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope,
          'limits': {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1},
          'sources': [{'module': MODULE, 'source_file': subject['local_path'], 'pin': subject['source'],
                       'prints': prints, 'prior_status': 'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED', 'depends_on_subjects': []}],
          'excluded': ['all accepted source compilation', 'all Root-reserved sources', 'manager420 cf44/1265/792bd']}
hydration = {'schema': 'p196-early-nine-originals-v1', 'status': 'EXACT_34_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0,
             'accepted_source_compiles': 0, 'history': {'preceding_history': old['history'],
             'accepted2320': accepted, 'author_projection': h['native_projection']}}
projection = {'schema': 'p196-early-nine-current-projection-v1', 'scope': scope, 'dependency_order': order,
              'complete_import_map': graph, 'accepted_rows': installed, 'author_projection': h['native_projection'],
              'author_subject_bytes_unchanged': True, 'current_actual_interfaces': bindings}
old_path = PREV / 'run_local_2320fa_once.py'; old_runner = old_path.read_text(); runner = old_runner
edits = [('runtime_pending/actual_continuation/six_eleven_fourteen_actual', 'runtime_pending/actual_continuation/early_nine'),
         ('local_2320fa_attempt01', 'local_31e461_attempt01'),
         ('EXACT_33_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_34_ORIGINALS_INSTALLED_READ_ONLY'),
         ('==33', '==34'),
         ('sum(len(s["prints"]) for s in config["sources"])==6', 'sum(len(s["prints"]) for s in config["sources"])==2'),
         ('p196-local-six-eleven-fourteen-actual', 'p196-local-early-nine')]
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
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]:
    pins[name] = dump(name, value)
for name, raw in [('AGENTS_CURRENT.md', policy), ('SOURCE_HANDOFF.json', (AUTHOR / 'HANDOFF.json').read_bytes()),
                  ('SOURCE_API.json', (AUTHOR / 'COMPLETE_API.json').read_bytes()),
                  ('SOURCE_PROJECTION.json', (AUTHOR / 'NATIVE_PROJECTION.json').read_bytes()),
                  ('SOURCE_COMPARISON.json', (AUTHOR / 'COMPARISON.json').read_bytes()),
                  ('PRECEDING_AUTHENTICATION.json', auth_raw)]:
    pins[name] = write(name, raw)
pins['runner'] = write('run_local_31e461_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline': pin(old_runner.encode()),
    'baseline_path': str(old_path), 'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
