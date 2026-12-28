from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'frontier_pending/fifth_direct_context_repair/packet'
PREV = ROOT / 'runtime_pending/actual_continuation/fifth_thirteen_actual'
BASE = ROOT / 'runtime_pending/actual_continuation/fifth_three_actual'

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def read(p): return json.loads(p.read_bytes())

def write(name, b):
    with (BASE / name).open('xb') as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)

def dump(name, x): return write(name, (json.dumps(x, indent=2) + '\n').encode())

assert not BASE.exists(), 'existing scope must be reconciled'
required = {
    'COMPLETE_API.json': '2ef26c4556d1e3a3ad9c5cc3a6a5bc3a747b6bb2',
    'SOURCE_INDEX.json': 'e849819bf9c4c83d1aee27e666f94a82045c0c6d',
    'COMPARISON.json': '8f9990b69df6b1bfcf8a25bb26e083e18ff4ed60',
    'NATIVE_SCOPE.json': '7332d1705cd26a85679d51bfb3d907f62cd406d4',
    'inverse/THREE_WHOLE_INVERSE.json': '3176c45673d4e7563b672f68178f16ea6f4fab48'}
author_pins = {}
for name, blob in required.items():
    author_pins[name] = pin((AUTHOR / name).read_bytes())
    assert author_pins[name]['git_blob'] == blob, name
api = read(AUTHOR / 'COMPLETE_API.json')
scope_author = read(AUTHOR / 'NATIVE_SCOPE.json')
comparison = read(AUTHOR / 'COMPARISON.json')
inverse = read(AUTHOR / 'inverse/THREE_WHOLE_INVERSE.json')
assert comparison['status'] == 'PASS' and comparison['passed'] == 723 and comparison['failed'] == 0
subject = next(x for x in scope_author['subjects'] if x['key'] == 'THREE')
module = subject['module']; raw = Path(subject['local_path']).read_bytes(); text = raw.decode()
assert pin(raw) == subject['source'] == inverse['current']
assert subject['source']['git_blob'] == 'fad483a3a9c63702398cfe1e619769cd24eba54a'
assert inverse['old']['git_blob'] == subject['predecessor']['git_blob'] == '629178b831ef1cca402b5c6654159265b6595f6c'
assert inverse['current_full_source'] == text and len(inverse['edits']) == 14
old = inverse['old_full_source']; assert pin(old.encode()) == inverse['old']
forward = old
for edit in inverse['edits']:
    assert pin(forward.encode()) == edit['before_source']
    start = edit['start']; before = edit['before']; after = edit['after']
    assert forward[start:start + len(before)] == before
    forward = forward[:start] + after + forward[start + len(before):]
    assert pin(forward.encode()) == edit['after_source']
assert forward == text
reverse = text
for edit in reversed(inverse['edits']):
    start = edit['start']; before = edit['before']; after = edit['after']
    assert reverse[start:start + len(after)] == after
    reverse = reverse[:start] + before + reverse[start + len(after):]
assert reverse == old
whole = {x['module']: x for x in api['whole_sources']}
for row in api['whole_sources']:
    assert pin(row['source_text'].encode()) == row['pin']
    assert (AUTHOR / row['path']).read_text() == row['source_text']
for decl in api['own'] + api['called']:
    assert decl['full'] == decl['type'] + decl['separator'] + decl['body']
    assert pin(decl['full'].encode()) == decl['full_pin']
    assert decl['full'] in whole[decl['module']]['source_text']
own = [x for x in api['own'] if x['module'] == module]
assert len(own) == 9 and sum(x['visibility'] != 'private' for x in own) == 3
for decl in own:
    assert decl['full'] in text
    if decl['visibility'] != 'private': assert decl['type'] in old
for expression in [r'^import (\S+)', r'^set_option (.+)', r'^#print axioms (\S+)']:
    assert re.findall(expression, old, re.M) == re.findall(expression, text, re.M)
namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
assert [namespace + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)] == subject['prints']
assert len(subject['prints']) == 3 and re.findall(r'^import (\S+)', text, re.M) == subject['imports']
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*module.split('.')).with_suffix('.olean')).exists()
assert not (ROOT / 'runtime_pending/actual_continuation/fifth_three_direct/local_fifth3_attempt01').exists()

graph = {}; rows = {}; histories = []
for label in ['fifth_three_suppliers', 'fifth_four_direct']:
    base = ROOT / 'runtime_pending/actual_continuation' / label
    p = read(base / 'PROJECTION.json')
    for name, imports in p['complete_import_map'].items():
        assert name not in graph or graph[name] == imports
        graph[name] = imports
    for row in p['accepted_rows'] + read(base / 'ACCEPTED_ORIGINALS.json'):
        if row['module'] in rows: assert rows[row['module']]['object'] == row['object']
        rows[row['module']] = row
    histories.append({'label': label, 'projection': pin((base / 'PROJECTION.json').read_bytes()),
                      'accepted_rows': pin((base / 'ACCEPTED_ORIGINALS.json').read_bytes()),
                      'authentication': pin((base / 'AUTHENTICATION.json').read_bytes())})
for entry in scope_author['accepted_metadata']:
    assert pin((ROOT / entry['path']).read_bytes()) == entry['pin']
for row in scope_author['accepted_original_rows']:
    assert rows[row['module']] == row
graph[module] = subject['imports']
order = []; seen = set()
def visit(name):
    if name == 'Std' or name in seen: return
    seen.add(name)
    for dep in graph[name]: visit(dep)
    order.append(name)
visit(module)
assert len(order) == 39 and order[-1] == module and len(set(order)) == 39
graph = {name: graph[name] for name in order}
installed = []
for i, name in enumerate(order[:-1]):
    assert all(dep == 'Std' or dep in order[:i] for dep in graph[name])
    row = rows[name]
    if 'path' not in row:
        assert name == 'P196.W20ScalarT240.LatePrefixBoundary'
        row = {**row, 'path': row['object_path'], 'read_only': True}
    p = Path(row['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0
    installed.append(row)
assert len(installed) == 38
assert not any(x.endswith(('Terminal73TwoCell', 'Terminal73MinimalFifteenFinite', 'Terminal73MinimalFifteenActual')) for x in order)
scope = {'subjects': 1, 'original_imports': 38, 'total_modules': 39, 'prints': 3,
         'old_source_compiles': 0, 'original_endpoint_requests': 0}
limits = scope_author['limits']
assert limits == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root prioritizes the first current fifth3 actual invocation under the existing complete author-interface gate. All38 accepted imports are restore-only. Historical629 was never invoked; failed9f and its separate repair remain excluded.',
                 'source_index': author_pins['SOURCE_INDEX.json'], 'source_api': author_pins['COMPLETE_API.json'],
                 'source_scope': author_pins['NATIVE_SCOPE.json'], 'source_comparison': author_pins['COMPARISON.json'],
                 'source_inverse': author_pins['inverse/THREE_WHOLE_INVERSE.json'], 'accepted_histories': histories, 'scope': scope}
config = {'schema': 'p196-local-fifth-three-actual-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': module, 'source_file': subject['local_path'], 'pin': subject['source'],
                       'prints': subject['prints'], 'prior_status': 'PREVENTIVE_SOURCE_VARIANT_PREDECESSOR_NEVER_INVOKED',
                       'depends_on_subjects': []}],
          'excluded': ['old629 uninvoked predecessor', 'failed9f and its current repair', 'held manager420 sources', 'all Root-reserved subjects', 'all accepted recompilation']}
hydration = {'schema': 'p196-fifth-three-actual-originals-v1', 'status': 'EXACT_38_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'complete_author_scope': author_pins['NATIVE_SCOPE.json'], 'prior_accepted_histories': histories}}
projection = {'schema': 'p196-fifth-three-actual-current-projection-v1', 'scope': scope,
              'dependency_order': order, 'complete_import_map': graph, 'accepted_rows': installed,
              'source_scope': author_pins['NATIVE_SCOPE.json'], 'subject_bytes_unchanged': True}
old_runner_path = PREV / 'run_local_58f600_once.py'; old_runner = old_runner_path.read_text(); runner = old_runner
edits = [('runtime_pending/actual_continuation/fifth_thirteen_actual', 'runtime_pending/actual_continuation/fifth_three_actual'),
         ('local_58f600_attempt01', 'local_fad483_attempt01'),
         ('EXACT_39_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_38_ORIGINALS_INSTALLED_READ_ONLY'),
         ('==39', '==38'),
         ('sum(len(s["prints"]) for s in config["sources"])==1', 'sum(len(s["prints"]) for s in config["sources"])==3'),
         ('p196-local-fifth-thirteen-actual', 'p196-local-fifth-three-actual')]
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
for name, data in [('AGENTS_CURRENT.md', policy), ('SOURCE_INDEX.json', (AUTHOR / 'SOURCE_INDEX.json').read_bytes()),
                   ('SOURCE_API.json', (AUTHOR / 'COMPLETE_API.json').read_bytes()),
                   ('SOURCE_SCOPE.json', (AUTHOR / 'NATIVE_SCOPE.json').read_bytes()),
                   ('SOURCE_COMPARISON.json', (AUTHOR / 'COMPARISON.json').read_bytes()),
                   ('SOURCE_INVERSE.json', (AUTHOR / 'inverse/THREE_WHOLE_INVERSE.json').read_bytes())]:
    pins[name] = write(name, data)
pins['runner'] = write('run_local_fad483_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_runner_path), 'baseline': pin(old_runner.encode()),
    'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
