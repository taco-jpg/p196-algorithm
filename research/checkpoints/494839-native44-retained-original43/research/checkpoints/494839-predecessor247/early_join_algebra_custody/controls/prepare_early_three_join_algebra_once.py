from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'frontier_pending/fifth_three_early_join/packet'
PREV = ROOT / 'runtime_pending/actual_continuation/fifth_three_actual'
BASE = ROOT / 'runtime_pending/actual_continuation/early_three_join_algebra'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    with (BASE / name).open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)
def dump(name, x): return write(name, (json.dumps(x, indent=2) + '\n').encode())

assert not BASE.exists(), 'existing scope requires reconciliation'
handoff = read(AUTHOR / 'HANDOFF.json')
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == '05a37165eb3c80285ebd4c39d366ceb50bf64bef'
for filename, key in [('COMPLETE_API.json', 'complete_api'), ('NATIVE_SCOPE.json', 'native_scope'), ('COMPARISON.json', 'comparison'), ('SOURCE_INDEX.json', 'source_index')]:
    assert pin((AUTHOR / filename).read_bytes()) == handoff[key]
assert handoff['checks']['static_pass'] == 891 and handoff['checks']['static_fail'] == 0
api = read(AUTHOR / 'COMPLETE_API.json'); declared = read(AUTHOR / 'NATIVE_SCOPE.json')
subject = declared['subjects'][0]; module = subject['module']; raw = Path(subject['local_path']).read_bytes(); text = raw.decode()
assert pin(raw) == subject['source'] and subject['source']['git_blob'] == '7bdbd032dd1108190f2c1f4f074e0f41cb4cfb4f'
assert len(subject['prints']) == 10 and re.findall(r'^import (\S+)', text, re.M) == subject['imports']
namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
assert [namespace + '.' + s for s in re.findall(r'^#print axioms (\S+)', text, re.M)] == subject['prints']
own = [x for x in api['own'] if x['module'] == module]
assert len(own) == 10
for row in own:
    assert row['full'] in text and row['full'] == row['type'] + row['separator'] + row['body']
    assert pin(row['full'].encode()) == row['full_pin']
prior = read(PREV / 'PROJECTION.json'); graph = dict(prior['complete_import_map']); graph[module] = subject['imports']
by = {x['module']: x for x in prior['accepted_rows']}
root_hydration_path = ROOT / 'runtime_pending/checkpoint246/ROOT_THREE_RETURN_HYDRATION.json'
root_hydration = read(root_hydration_path)
assert pin(root_hydration_path.read_bytes())['git_blob'] == '865730124d0dfb81c8b645e02813471a2f4fe696'
assert root_hydration['status'] == 'TWO_EXACT_ORIGINALS_READ_ONLY' and root_hydration['failed'] == 0
root55 = next(x for x in root_hydration['installed'] if x['source']['git_blob'] == '55a613cab7fe1db7c5e342ca2c07f23bd7a89db3')
by[root55['module']] = root55; graph[root55['module']] = root55['imports']
assert next(x for x in api['whole_sources'] if x['module'] == root55['module'])['pin'] == root55['source']
order = []; seen = set()
def visit(name):
    if name == 'Std' or name in seen: return
    seen.add(name)
    for dep in graph[name]: visit(dep)
    order.append(name)
visit(module)
assert len(order) == 8 and order[-1] == module
graph = {name: graph[name] for name in order}; installed = []
for i, name in enumerate(order[:-1]):
    assert all(d == 'Std' or d in order[:i] for d in graph[name])
    row = by[name]; path = Path(row['path'])
    assert pin(path.read_bytes()) == row['object'] and path.stat().st_mode & 0o222 == 0
    installed.append(row)
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*module.split('.')).with_suffix('.olean')).exists()
scope = {'subjects': 1, 'original_imports': 7, 'total_modules': 8, 'prints': 10, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
limits = declared['limits']; assert limits == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
policy = (PREV / 'AGENTS_CURRENT.md').read_bytes(); assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root assigned the late width7 and early-join chain. This scalar algebra invokes only7bdb, with seven accepted Boundary/Root55 originals restored only. Pending actual source variants remain excluded.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': handoff['complete_api'],
                 'source_scope': handoff['native_scope'], 'source_comparison': handoff['comparison'], 'scope': scope}
config = {'schema': 'p196-local-early-three-join-algebra-v1', 'owner': 'runtime_setup', 'authorization': authorization,
          'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': module, 'source_file': subject['local_path'], 'pin': subject['source'],
                       'prints': subject['prints'], 'prior_status': 'FIRST_UNINVOKED_SOURCE', 'depends_on_subjects': []}],
          'excluded': ['Root4165', 'later actual99eeee', 'held manager420 sources', 'all accepted recompilation']}
hydration = {'schema': 'p196-early-three-join-algebra-originals-v1', 'status': 'EXACT_7_ORIGINALS_INSTALLED_READ_ONLY',
             'installed': installed, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'prior_graph': pin((PREV / 'PROJECTION.json').read_bytes()), 'source_scope': handoff['native_scope']}}
projection = {'schema': 'p196-early-three-join-algebra-current-projection-v1', 'scope': scope,
              'dependency_order': order, 'complete_import_map': graph, 'accepted_rows': installed,
              'source_scope': handoff['native_scope'], 'subject_bytes_unchanged': True}
old_path = PREV / 'run_local_fad483_once.py'; old = old_path.read_text(); runner = old; ops = []
for before, after in [
    ('actual_continuation/fifth_three_actual', 'actual_continuation/early_three_join_algebra'),
    ('local_fad483_attempt01', 'local_7bdbd0_attempt01'),
    ('EXACT_38_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_7_ORIGINALS_INSTALLED_READ_ONLY'), ('==38', '==7'),
    ('sum(len(s["prints"]) for s in config["sources"])==3', 'sum(len(s["prints"]) for s in config["sources"])==10'),
    ('p196-local-fifth-three-actual', 'p196-local-early-three-join-algebra')]:
    count = runner.count(before); assert count > 0, before
    runner = runner.replace(before, after); ops.append({'before': before, 'after': after, 'occurrences': count})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old
free = shutil.disk_usage(ROOT).free; assert free >= 268435456 + sum(x['object']['bytes'] for x in installed)
BASE.mkdir(); pins = {}
for name, x in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]: pins[name] = dump(name, x)
for name, data in [('AGENTS_CURRENT.md', policy), ('SOURCE_HANDOFF.json', (AUTHOR / 'HANDOFF.json').read_bytes()),
                   ('SOURCE_API.json', (AUTHOR / 'COMPLETE_API.json').read_bytes()), ('SOURCE_SCOPE.json', (AUTHOR / 'NATIVE_SCOPE.json').read_bytes()),
                   ('SOURCE_COMPARISON.json', (AUTHOR / 'COMPARISON.json').read_bytes()), ('ROOT_ORIGINAL_HYDRATION.json', root_hydration_path.read_bytes())]: pins[name] = write(name, data)
pins['runner'] = write('run_local_7bdbd0_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old.encode()),
    'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
