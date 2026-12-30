from pathlib import Path
import hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'semantic_pending/six_ten_cast_repair'
OLD = ROOT / 'runtime_pending/actual_continuation/six_ten_fifth'
BASE = ROOT / 'runtime_pending/actual_continuation/six_ten_fifth_cast_repair'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(name, b):
    with (BASE / name).open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert (BASE / name).read_bytes() == b
    return pin(b)
def dump(name, x): return write(name, (json.dumps(x, indent=2) + '\n').encode())
assert not BASE.exists(), 'scope exists; reconcile'
h = read(AUTHOR / 'HANDOFF.json'); g = read(AUTHOR / 'NATIVE_PROJECTION.json')
a = read(AUTHOR / 'COMPLETE_API.json'); inv = read(AUTHOR / 'WHOLE_INVERSE.json')
c = read(AUTHOR / 'STATIC_COMPARISON.json')
assert pin((AUTHOR / 'HANDOFF.json').read_bytes())['git_blob'] == '759213beaa863c92f3794c15ffedc3cd3295dc05'
for name, key in [('INDEX.json', 'index'), ('COMPLETE_API.json', 'api'), ('WHOLE_INVERSE.json', 'inverse'), ('NATIVE_PROJECTION.json', 'projection')]:
    assert pin((AUTHOR / name).read_bytes()) == h[key]
assert c['counts']['checks'] == 251 and c['counts']['failed'] == 0
assert h['source']['git_blob'] == '775098fb3df0750822482b0a09df0412335ab0e5'
assert len(g['subjects']) == 1
s = g['subjects'][0]; module = s['module']; source = Path(s['local_source']).read_bytes(); text = source.decode()
assert pin(source) == s['source'] == h['source'] == inv['after']
original = (OLD / 'local_six_ten_attempt01/source_1/SOURCE.lean.txt').read_text()
assert inv['original_source'] == original and pin(original.encode()) == inv['before']
assert inv['before']['git_blob'] == '16dfecbb8c5b97b85dcd7500484cc2608df8c27a'
assert inv['current_source'] == text and len(inv['regions']) == 1
edit = inv['regions'][0]; start = edit['char_offset']
assert original[start:start + len(edit['before'])] == edit['before']
assert original[:start] + edit['after'] + original[start + len(edit['before']):] == text
assert text[:start] + edit['before'] + text[start + len(edit['after']):] == original
assert edit['before'] == '    exact hz.1.symm ▸ hz.2' and edit['after'] == '    exact Nat.le_trans (Nat.le_of_eq hz.1) hz.2'
old_api = read(OLD / 'SOURCE_COMPLETE_API.json')
whole = {r['module']: r for r in a['whole_sources']}
for row in a['whole_sources']: assert pin(row['source_text'].encode()) == row['pin']
for row in a['own'] + a['called']:
    assert row['full'] == row['type'] + row['separator'] + row['body']
    assert pin(row['full'].encode()) == row['full_pin'] and row['full'] in whole[row['module']]['source_text']
old_own = {r['qualified_name']: r for r in old_api['own']}
for row in a['own']:
    old = old_own[row['qualified_name']]
    assert row['type'] == old['type']
    if row['name'] != 'caps_base_173610_low_fifth_profile': assert row['full'] == old['full']
assert a['called'] == old_api['called'] and a['prints'] == old_api['prints']
for pattern in [r'^import (\S+)', r'^set_option (.+)', r'^#print axioms (\S+)']:
    assert re.findall(pattern, text, re.M) == re.findall(pattern, original, re.M)
ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
prints = [ns + '.' + x for x in re.findall(r'^#print axioms (\S+)', text, re.M)]
assert prints == [x['name'] for x in g['prints']] and len(prints) == 4
graph, order = g['complete_import_map'], g['dependency_order']
assert len(order) == len(set(order)) == 32 and order[-1] == module
assert re.findall(r'^import (\S+)', text, re.M) == graph[module]
assert all(all(dep == 'Std' or dep in order[:i] for dep in graph[name]) for i, name in enumerate(order))
imports = read(OLD / 'IMPORTS.json')['installed']; accepted = read(OLD / 'ACCEPTED_ORIGINALS.json')
assert g['accepted_originals'] == imports + accepted and len(imports) == 30 and len(accepted) == 1
auth_raw = (OLD / 'AUTHENTICATION.json').read_bytes(); auth = json.loads(auth_raw)
assert pin(auth_raw)['git_blob'] == 'f1283c619f81820aa06b63b1b4129740403fbada' and auth['fail_checks'] == 0
assert accepted[0]['authentication'] == pin(auth_raw) and accepted[0]['source']['git_blob'] == 'cb14b5dc32549e928a5df2b7acfde70540ac6b82'
by = {r['module']: r for r in g['accepted_originals']}
assert len(by) == 31 and set(by) == set(order[:-1])
installed = [by[m] for m in order[:-1]]
for row in installed:
    p = Path(row['path']); assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*module.split('.')).with_suffix('.olean')).exists()
assert not (ROOT / 'root_pending/checkpoint235/native/objects' / Path(*module.split('.')).with_suffix('.olean')).exists()
scope = {'subjects': 1, 'original_imports': 31, 'total_modules': 32, 'prints': 4, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
limits = {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
assert g['limits'] == {'wall_seconds': 1200, 'address_space_bytes': 6442450944, 'heartbeats': 8000000}
policy = (OLD / 'AGENTS_CURRENT.md').read_bytes()
assert pin(policy)['git_blob'] == 'bd0ce474163f7af4d4e9cbe860df49f4405a1616'
authorization = {'text': 'Root standing authorization covers statement-preserving proof repairs after complete author/interface intake. This is the sole changed-source invocation of775098 after the measured16df cast failure; accepted cb14 Algebra is restored, not recompiled.',
                 'source_handoff': pin((AUTHOR / 'HANDOFF.json').read_bytes()), 'source_api': h['api'], 'source_scope': h['projection'],
                 'source_inverse': h['inverse'], 'source_comparison': pin((AUTHOR / 'STATIC_COMPARISON.json').read_bytes()),
                 'original_authentication': pin(auth_raw), 'original_failure': pin((OLD / 'local_six_ten_attempt01/source_1/RESULT.json').read_bytes()), 'scope': scope}
config = {'schema': 'p196-local-six-ten-cast-v1', 'owner': 'runtime_setup', 'authorization': authorization, 'policy': pin(policy), 'scope': scope, 'limits': limits,
          'sources': [{'module': module, 'source_file': s['local_source'], 'pin': s['source'], 'prints': prints,
                       'prior_status': 'ONE_CAST_REPAIR_AFTER_RETAINED16DF_FAILURE', 'depends_on_subjects': []}],
          'excluded': ['accepted Algebra recompilation', 'c0e join until current original passes', 'held manager420 sources', 'Root-reserved invocations', 'paused ed316/f3e2']}
hydration = {'schema': 'p196-six-ten-cast-originals-v1', 'status': 'EXACT_31_ORIGINALS_INSTALLED_READ_ONLY', 'installed': installed,
             'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0,
             'history': {'original_projection': h['projection'], 'accepted_algebra_authentication': pin(auth_raw)}}
projection = {'schema': 'p196-six-ten-cast-current-projection-v1', 'scope': scope, 'dependency_order': order,
              'complete_import_map': graph, 'accepted_rows': installed, 'source_scope': h['projection'], 'subject_bytes_unchanged': True}
old_path = ROOT / 'runtime_pending/actual_continuation/fifth_thirteen_actual/run_local_58f600_once.py'
old_runner = old_path.read_text(); runner = old_runner; ops = []
for before, after in [('actual_continuation/fifth_thirteen_actual', 'actual_continuation/six_ten_fifth_cast_repair'), ('local_58f600_attempt01', 'local_775098_attempt01'),
                      ('EXACT_39_ORIGINALS_INSTALLED_READ_ONLY', 'EXACT_31_ORIGINALS_INSTALLED_READ_ONLY'), ('==39', '==31'),
                      ('sum(len(s["prints"]) for s in config["sources"])==1', 'sum(len(s["prints"]) for s in config["sources"])==4'),
                      ('p196-local-fifth-thirteen-actual', 'p196-local-six-ten-cast')]:
    n = runner.count(before); assert n > 0, before
    runner = runner.replace(before, after); ops.append({'before': before, 'after': after, 'occurrences': n})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old_runner
free = shutil.disk_usage(ROOT).free; assert free >= 268435456 + sum(r['object']['bytes'] for r in installed)
BASE.mkdir(); pins = {}
for name, value in [('CONFIG.json', config), ('IMPORTS.json', hydration), ('PROJECTION.json', projection)]: pins[name] = dump(name, value)
pins['AGENTS_CURRENT.md'] = write('AGENTS_CURRENT.md', policy)
for name in ['HANDOFF.json', 'COMPLETE_API.json', 'NATIVE_PROJECTION.json', 'STATIC_COMPARISON.json', 'WHOLE_INVERSE.json']:
    pins['SOURCE_' + name] = write('SOURCE_' + name, (AUTHOR / name).read_bytes())
for name in ['AUTHENTICATION.json', 'ACCEPTED_ORIGINALS.json']:
    pins['PRIOR_' + name] = write('PRIOR_' + name, (OLD / name).read_bytes())
pins['runner'] = write('run_local_775098_once.py', runner.encode())
pins['RUNNER_INVERSE.json'] = dump('RUNNER_INVERSE.json', {'baseline_path': str(old_path), 'baseline': pin(old_runner.encode()), 'current': pins['runner'], 'operations': ops, 'whole_reverse_exact': True})
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'scope': scope, 'pins': pins, 'free_bytes': free}))
