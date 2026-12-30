from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
PREV = ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_pair_repair'
BASE = ROOT / 'runtime_pending/actual_continuation/six_eleven_fourteen_algebra'
AUTHOR = ROOT / 'semantic_pending/six_eleven_fourteen/packet'
MODULE = 'P196.W20ScalarT240.Terminal0SixElevenFourteenAlgebra'

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def read(p):
    return json.loads(p.read_bytes())

def write(name, b):
    path = BASE / name
    with path.open('xb') as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    assert path.read_bytes() == b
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
assert pin(source) == subject['source'] and subject['source']['git_blob'] == 'c9ddd6f93d0a56a604e917b8bea104fc6357a5f5'
text = source.decode()
namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
prints = [namespace + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)]
assert prints == [x['name'] for x in subject['prints']] and len(prints) == 12
own = [x for x in a['own'] if x['module'] == MODULE]
assert len(own) == 12
for row in own:
    assert pin(row['full'].encode()) == row['full_pin'] and row['full'] in text
    assert row['type'] + row['separator'] + row['body'] == row['full']
graph = p['complete_import_map']
assert re.findall(r'^import (\S+)', text, re.M) == graph[MODULE]
seen = set()
order = []
def visit(module):
    if module == 'Std' or module in seen:
        return
    for dependency in graph[module]:
        visit(dependency)
    seen.add(module)
    order.append(module)
visit(MODULE)
assert len(order) == 8 and order[-1] == MODULE
auth_raw = (PREV / 'AUTHENTICATION.json').read_bytes()
auth = json.loads(auth_raw)
assert auth['accepted_count'] == 1 and auth['fail_checks'] == 0
new_rows = read(PREV / 'ACCEPTED_ORIGINALS.json')
assert len(new_rows) == 1 and new_rows[0]['authentication'] == pin(auth_raw)
assert new_rows[0]['source']['git_blob'] == '59bf5f2e007ea3785021365aca98f9ef288e16c7'
old = read(PREV / 'IMPORTS.json')
all_rows = old['installed'] + new_rows
by = {x['module']: x for x in all_rows}
assert len(by) == 31
installed = [by[m] for m in order[:-1]]
assert len(installed) == len({x['module'] for x in installed}) == 7
assert not any('Terminal0SixElevenFifth' == x['module'].split('.')[-1] for x in installed)
for row in installed:
    path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*MODULE.split('.')).with_suffix('.olean')).exists()
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
scope = {'subjects': 1, 'original_imports': 7, 'total_modules': 8, 'prints': 12,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
authorization = {'text': 'Root assigned this exact next refinement. Its Algebra has only the accepted 59bf chain; the failed Actual and pending companion are outside this first invocation.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': h['api'],
                 'source_projection': h['projection'], 'source_comparison': h['comparison'],
                 'preceding_authentication': pin(auth_raw), 'scope': scope}
config = {'schema': 'p196-local-six-eleven-fourteen-algebra-v1', 'owner': 'runtime_setup',
          'authorization': authorization, 'policy': pin(policy), 'scope': scope,
          'limits': {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1},
          'sources': [{'module': MODULE, 'source_file': subject['local_source'], 'pin': subject['source'],
                       'prints': prints, 'prior_status': 'UNCHANGED_SOURCE_NOT_PREVIOUSLY_INVOKED', 'depends_on_subjects': []}],
          'excluded': ['failed Actual af503', 'pending Actual 2320', 'all Root-reserved invocations',
                       'manager420 cf44/1265/792bd', 'all accepted source compilation']}
hydration = {'schema': 'p196-six-eleven-fourteen-algebra-originals-v1',
             'status': 'EXACT_7_ORIGINALS_INSTALLED_READ_ONLY', 'installed': installed,
             'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'preceding_original_import_history': old['history'],
                         'preceding_authentication': pin(auth_raw), 'author_projection': h['projection']}}
projection = {'schema': 'p196-six-eleven-fourteen-algebra-projection-v1', 'scope': scope,
              'dependency_order': order, 'complete_import_map': {m: graph[m] for m in order},
              'accepted_rows': installed, 'author_projection': h['projection'],
              'author_subject_bytes_unchanged': True, 'failed_actual_not_required': True}
old_path = ROOT / 'runtime_pending/actual_continuation/zero_eighth/run_local_20efe5_once.py'
old_runner = old_path.read_text()
runner = old_runner
edits = [('runtime_pending/actual_continuation/zero_eighth', 'runtime_pending/actual_continuation/six_eleven_fourteen_algebra'),
         ('local_20efe5_attempt01', 'local_c9ddd6_attempt01'),
         ('sum(len(s["prints"]) for s in config["sources"])==3', 'sum(len(s["prints"]) for s in config["sources"])==12'),
         ('p196-local-zero-eighth', 'p196-local-six-eleven-fourteen-algebra')]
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
                  ('PRECEDING_AUTHENTICATION.json', auth_raw)]:
    pins[name] = write(name, raw)
pins['runner'] = write('run_local_c9ddd6_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline': pin(old_runner.encode()),
    'baseline_path': str(old_path), 'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
