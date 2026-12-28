from pathlib import Path
import copy, hashlib, json, os, re, shutil

R = Path('/workspace/scratch/494839441414')
P = R / 'runtime_pending/actual_continuation/phase11_one_second'
B = R / 'runtime_pending/actual_continuation/return_seven_tail_trap'
A = R / 'semantic_pending/return_seven_tail_trap/packet'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
def dump(p, x): write(p, (json.dumps(x, indent=2) + '\n').encode())

assert not B.exists(), 'preparation already exists; reconcile'
h = read(A / 'HANDOFF.json')
assert pin((A / 'HANDOFF.json').read_bytes())['git_blob'] == 'd64156c36d443db7a660ec21ea6adbcfa3a66fe2'
for f, k in [('INDEX.json', 'index'), ('COMPLETE_API.json', 'api'), ('COMPARISON.json', 'comparison'), ('NATIVE_PROJECTION.json', 'native_projection')]:
    assert pin((A / f).read_bytes()) == h[k]
for path, expected in read(A / 'INDEX.json')['files'].items():
    assert pin((A / path).read_bytes()) == expected, path
cmp = read(A / 'COMPARISON.json')
assert cmp['passed'] == 573 and cmp['failed'] == 0
api = read(A / 'COMPLETE_API.json')
assert api['counts'] == {'own': 14, 'called': 77, 'whole_sources': 8, 'prints': 4}
texts = {x['module']: x for x in api['whole_sources']}
for x in texts.values():
    assert pin(x['source_text'].encode()) == x['pin'] == pin((A / x['path']).read_bytes())
for x in api['own'] + api['called']:
    s = x['span']
    assert texts[x['module']]['source_text'][s['char_start']:s['char_end']] == x['full'] == x['type'] + x['separator'] + x['body']
    assert pin(x['full'].encode()) == x['full_pin']
subject_pins = ['082efd58680a06e5cf43e670dde75d8b01879c20', '459febbbd6920a4e6377defc17e617edced7def4']
subjects = []
for subject_pin in subject_pins:
    x = next(x for x in h['sources'] if x['source']['git_blob'] == subject_pin)
    subjects.append({'module': x['module'], 'pin': x['source'], 'local_source': x['path']})
mods = [x['module'] for x in subjects]
pr0 = read(A / 'NATIVE_PROJECTION.json')
assert pr0['scope'] == {'subjects': 2, 'accepted_originals': 47, 'modules': 49, 'audits': 4}
g = copy.deepcopy(pr0['complete_import_map'])
pool = {x['module']: x for x in pr0['accepted_rows']}
assert len(pool) == len(pr0['accepted_rows']) == 47
history = [{'author_projection': h['native_projection'], 'qualification': 'Complete selected accepted original rows are retained byte-for-byte. Existing raw object bytes and read-only modes are checked before installation.'}]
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
selected = [('actual_continuation/phase11_one_second"', 'actual_continuation/return_seven_tail_trap"'), ('local_phase11_one_second_attempt01', 'local_return_seven_tail_trap_attempt01'), ('p196-local-phase11-one-second-', 'p196-local-return-seven-tail-trap-'), ('EXACT_26_ORIGINALS', 'EXACT_47_ORIGINALS'), ('==26', '==47'), ('==7\nfor source', '==4\nfor source')]
for a, b in ed:
    assert a in new, a
    new = new.replace(a, b)
back = new
for a, b in reversed(ed): back = back.replace(b, a)
assert back == old
B.mkdir()
dump(B / 'CONFIG.json', cfg); dump(B / 'PROJECTION.json', pr); dump(B / 'IMPORTS.json', imp)
write(B / 'AGENTS_CURRENT.md', (P / 'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json', 'INDEX.json', 'SOURCE_INDEX.json', 'COMPLETE_API.json', 'COMPARISON.json', 'NATIVE_PROJECTION.json']:
    write(B / ('AUTHOR_' + f), (A / f).read_bytes())
dump(B / 'CONFIG_INVERSE.json', {'before': pin((P / 'CONFIG.json').read_bytes()), 'after': pin((B / 'CONFIG.json').read_bytes()), 'fields': [{'field': k, 'before': cfg0[k], 'after': cfg[k]} for k in cfg0 if cfg0[k] != cfg[k]]})
dump(B / 'RUNNER_INVERSE.json', {'before': pin(old.encode()), 'after': pin(new.encode()), 'edits': [{'before': a, 'after': b} for a, b in ed]})
write(B / 'run_local_return_seven_tail_trap_once.py', new.encode())
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'config': pin((B / 'CONFIG.json').read_bytes()), 'runner': pin(new.encode()), 'scope': scope}))
