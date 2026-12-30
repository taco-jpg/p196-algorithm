from pathlib import Path
import copy, hashlib, json, os, re, shutil

R = Path('/workspace/scratch/494839441414')
P = R / 'runtime_pending/actual_continuation/phase11_one_second'
B = R / 'runtime_pending/actual_continuation/return_seven_actuals'
A = R / 'semantic_pending/return_seven/current03_packet'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
def dump(p, x): write(p, (json.dumps(x, indent=2) + '\n').encode())

assert not B.exists(), 'preparation already exists; reconcile'
h = read(A / 'HANDOFF.json')
assert pin((A / 'HANDOFF.json').read_bytes())['git_blob'] == 'd1b55ac9bebcf995e3b80995942d9cfe588a0937'
for f, k in [('INDEX.json', 'index'), ('SOURCE_INDEX.json', 'source_index'), ('COMPLETE_API.json', 'api'), ('LOCAL_COMPARISON.json', 'comparison'), ('NATIVE_PROJECTION.json', 'projection')]:
    assert pin((A / f).read_bytes()) == h[k]
for path, expected in read(A / 'INDEX.json')['files'].items():
    assert pin((A / path).read_bytes()) == expected, path
cmp = read(A / 'LOCAL_COMPARISON.json')
assert cmp['passed'] == 430 and cmp['failed'] == 0
api = read(A / 'COMPLETE_API.json')
assert api['counts'] == {'own': 31, 'called': 24, 'whole_sources': 21, 'prints': 18}
texts = {x['module']: x for x in api['whole_sources']}
for x in texts.values():
    assert pin(x['source_text'].encode()) == x['pin'] == pin((A / x['path']).read_bytes())
for x in api['own'] + api['called']:
    s = x['span']
    assert texts[x['module']]['source_text'][s['char_start']:s['char_end']] == x['full'] == x['type'] + x['separator'] + x['body']
    assert pin(x['full'].encode()) == x['full_pin']
subject_pins = ['5a57ca9c7bff995744745df8686b678501167251', 'e38a4e8eef48dcde64558444614061eb09823272', '8fc7d75a287aa7d6712a04d00a6226e7e8727b08']
subjects = [x for x in h['own_sources'] if x['pin']['git_blob'] in subject_pins]
assert [x['pin']['git_blob'] for x in subjects] == subject_pins
mods = [x['module'] for x in subjects]
pr0 = read(A / 'NATIVE_PROJECTION.json')
g = copy.deepcopy(pr0['complete_import_map'])
pool = {x['module']: x for x in pr0['accepted_rows']}
assert len(pool) == len(pr0['accepted_rows']) == 46
history = []
for name, auth_pin in [('return_seven_repair2', 'dd1111a01327357fe1818e6db8443f22b32e8b72'), ('phase5_ten_port_repair', 'd141fc6435303ea0ab32de72724bb704253b9793')]:
    q = R / 'runtime_pending/actual_continuation' / name
    auth = read(q / 'AUTHENTICATION.json')
    assert pin((q / 'AUTHENTICATION.json').read_bytes())['git_blob'] == auth_pin and auth['fail_checks'] == 0
    accepted = read(q / 'ACCEPTED_ORIGINALS.json')
    assert auth['accepted_count'] == len(accepted)
    for row in accepted:
        assert row['module'] not in pool
        pool[row['module']] = row
        assert g[row['module']] == read(q / 'PROJECTION.json')['complete_import_map'][row['module']]
    history.append({'base': str(q), 'authentication': pin((q / 'AUTHENTICATION.json').read_bytes()), 'accepted_rows': pin((q / 'ACCEPTED_ORIGINALS.json').read_bytes()), 'projection': pin((q / 'PROJECTION.json').read_bytes())})
assert len(pool) == 49
low = 'P196.W20ScalarT240.Terminal5LowThirdObstructionAlgebra'
old_low = pool[low]
assert old_low['read_only'] is False
current_low = next(x for x in read(R / 'runtime_pending/actual_continuation/phase5_ten_port_repair/IMPORTS.json')['installed'] if x['module'] == low)
assert current_low['object'] == old_low['object'] and current_low['source'] == old_low['source']
pool[low] = {**current_low, 'author_retained_row': old_low}
history.append({'existing_original_hydration': pin((R / 'runtime_pending/checkpoint248/ROOT_LOW_THIRD_HYDRATION.json').read_bytes()), 'module': low, 'before': old_low, 'after': pool[low], 'reason': 'Select the already authenticated read-only canonical copy; Root original mode and bytes remain unchanged.'})
for x in subjects:
    source = Path(x['local_source']).read_text()
    assert pin(source.encode()) == x['pin'] == texts[x['module']]['pin']
    assert re.findall(r'^import (\S+)', source, re.M) == g[x['module']]
    for parent in ['runtime_cache/accepted_imports', 'root_pending/checkpoint235/native/objects']:
        assert not (R / parent / Path(*x['module'].split('.')).with_suffix('.olean')).exists()
seen, order = set(), []
def visit(m):
    if m == 'Std' or m in seen: return
    assert m in g, m
    seen.add(m)
    for d in g[m]: visit(d)
    order.append(m)
for m in mods: visit(m)
selected = [m for m in order if m not in mods]
order = selected + mods
assert len(selected) == 49 and len(order) == 52 and set(selected) == set(pool)
rows = [pool[m] for m in selected]
for i, m in enumerate(order):
    assert all(d == 'Std' or d in order[:i] for d in g[m])
for x in rows:
    p = Path(x['path'])
    assert pin(p.read_bytes()) == x['object'] and p.stat().st_mode & 0o222 == 0
    if x['module'] in texts:
        expected = x.get('source')
        assert texts[x['module']]['pin'] == expected if expected else texts[x['module']]['pin']['sha256'] == x['source_sha256']
assert shutil.disk_usage(R).free >= 256 * 1024 * 1024 + sum(x['object']['bytes'] for x in rows)
cfg0 = read(P / 'CONFIG.json')
cfg = copy.deepcopy(cfg0)
scope = {'subjects': 3, 'original_imports': 49, 'total_modules': 52, 'prints': 4, 'old_source_compiles': 0, 'original_endpoint_requests': 0}
cfg['schema'] = 'p196-local-return-seven-actuals-v1'
cfg['scope'] = scope
cfg['authorization'] = {'text': 'The three source/interface-closed x7 actual leaves are selected under Root standing authorization. Accepted c4e0 and 0cc829/e9b originals supersede the author pending snapshot. All 49 originals are reused without recompilation; held and Root-reserved subjects are excluded.', 'source_handoff': pin((A / 'HANDOFF.json').read_bytes()), 'source_api': h['api'], 'source_projection': h['projection'], 'source_comparison': h['comparison'], 'current_original_histories': history, 'scope': scope}
cfg['sources'] = [{'module': x['module'], 'source_file': x['local_source'], 'pin': x['pin'], 'prints': [p['name'] for p in api['prints'] if p['module'] == x['module']], 'prior_status': 'UNCHANGED_SOURCE_NOT_INVOKED', 'depends_on_subjects': [d for d in g[x['module']] if d in mods]} for x in subjects]
assert [len(x['prints']) for x in cfg['sources']] == [2, 1, 1]
assert cfg['limits'] == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1}
pr = {'schema': 'p196-return-seven-actuals-current-projection-v1', 'scope': scope, 'dependency_order': order, 'complete_import_map': {m: g[m] for m in order}, 'accepted_rows': rows, 'author_snapshot': h['projection'], 'accepted_original_delta': history}
imp = {'schema': 'p196-return-seven-actuals-originals-v1', 'status': 'EXACT_49_ORIGINALS_INSTALLED_READ_ONLY', 'installed': rows, 'source_invocations': 0, 'original_endpoint_requests': 0, 'accepted_source_compiles': 0, 'history': {'author_snapshot': h['projection'], 'current_originals': history}}
old = (P / 'run_local_phase11_one_second_once.py').read_text()
new = old
ed = [('actual_continuation/phase11_one_second"', 'actual_continuation/return_seven_actuals"'), ('local_phase11_one_second_attempt01', 'local_return_seven_actuals_attempt01'), ('p196-local-phase11-one-second-', 'p196-local-return-seven-actuals-'), ('EXACT_26_ORIGINALS', 'EXACT_49_ORIGINALS'), ('==26', '==49'), ('dependency_order"][:-2]', 'dependency_order"][:-3]'), ('len(config["sources"])==2', 'len(config["sources"])==3'), ('==7\nfor source', '==4\nfor source'), ('len(passed)==2', 'len(passed)==3')]
for a, b in ed:
    assert a in new, a
    new = new.replace(a, b)
back = new
for a, b in reversed(ed): back = back.replace(b, a)
assert back == old
B.mkdir()
dump(B / 'CONFIG.json', cfg); dump(B / 'PROJECTION.json', pr); dump(B / 'IMPORTS.json', imp)
write(B / 'AGENTS_CURRENT.md', (P / 'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json', 'INDEX.json', 'SOURCE_INDEX.json', 'COMPLETE_API.json', 'LOCAL_COMPARISON.json', 'NATIVE_PROJECTION.json']:
    write(B / ('AUTHOR_' + f), (A / f).read_bytes())
dump(B / 'CONFIG_INVERSE.json', {'before': pin((P / 'CONFIG.json').read_bytes()), 'after': pin((B / 'CONFIG.json').read_bytes()), 'fields': [{'field': k, 'before': cfg0[k], 'after': cfg[k]} for k in cfg0 if cfg0[k] != cfg[k]]})
dump(B / 'RUNNER_INVERSE.json', {'before': pin(old.encode()), 'after': pin(new.encode()), 'edits': [{'before': a, 'after': b} for a, b in ed]})
write(B / 'run_local_return_seven_actuals_once.py', new.encode())
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'config': pin((B / 'CONFIG.json').read_bytes()), 'runner': pin(new.encode()), 'scope': scope}))
