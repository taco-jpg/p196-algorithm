from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R = Path('/workspace/scratch/494839441414')
P = R / 'runtime_pending/actual_continuation/phase5_three_one'
B = R / 'runtime_pending/actual_continuation/low_nine_trap'
A = R / 'semantic_pending/return_five_six_trap/low_nine_packet'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
def dump(p, v): write(p, (json.dumps(v, indent=2)+'\n').encode())

assert not B.exists(), 'preparation already exists; reconcile'
h = read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob'] == '2b8e1e0e01dd98236956c535006791f6bd17fa9e'
for f, k in [('INDEX.json','index'), ('COMPLETE_API.json','api'), ('COMPARISON.json','comparison'), ('NATIVE_PROJECTION.json','native_projection')]:
    assert pin((A/f).read_bytes()) == h[k]
for path, expected in read(A/'INDEX.json')['files'].items():
    assert pin((A/path).read_bytes()) == expected
comparison = read(A/'COMPARISON.json')
assert comparison['passed'] == 555 and comparison['failed'] == 0
api = read(A/'COMPLETE_API.json')
assert api['counts'] == {'own':5, 'called':83, 'whole_sources':7, 'prints':1}
texts = {x['module']:x for x in api['whole_sources']}
for x in texts.values(): assert pin(x['source_text'].encode()) == x['pin'] == pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s = x['span']
    assert texts[x['module']]['source_text'][s['char_start']:s['char_end']] == x['full'] == x['type']+x['separator']+x['body']
    for k in ['full','type','body']: assert pin(x[k].encode()) == x[k+'_pin']
projection = read(A/'NATIVE_PROJECTION.json')
assert projection['scope'] == {'subjects':1,'accepted_originals':6,'modules':7,'audits':1}
subject = projection['subject']; module = subject['module']
assert subject == h['source']
assert subject['source']['git_blob'] == '9b84b7c4ab6e644c3b12c6cfc73cb5562b6a43d5'
source = Path(subject['path']).read_bytes()
assert pin(source) == subject['source'] == texts[module]['pin']
g = projection['complete_import_map']; order = projection['dependency_order']; rows = projection['accepted_rows']
assert len(order) == len(set(order)) == 7 and order[-1] == module
assert [x['module'] for x in rows] == order[:-1] and len(rows) == 6
assert re.findall(r'^import (\S+)', source.decode(), re.M) == g[module]
for i,m in enumerate(order): assert all(d == 'Std' or d in order[:i] for d in g[m])
for row in rows:
    p = Path(row['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0
    expected = row.get('source')
    assert texts[row['module']]['pin'] == expected if expected else texts[row['module']]['pin']['sha256'] == row['source_sha256']
prints = [x['name'] for x in api['prints'] if x['module'] == module]
assert prints == [x['name'] for x in projection['prints']] and len(prints) == 1
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
    assert not (R/parent/Path(*module.split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free >= 128*1024*1024 + sum(x['object']['bytes'] for x in rows)

scope = {'subjects':1,'original_imports':6,'total_modules':7,'prints':1,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0 = read(P/'CONFIG.json'); cfg = copy.deepcopy(cfg0)
cfg['schema'] = 'p196-local-low-nine-trap-v1'; cfg['scope'] = scope
cfg['authorization'] = {'text':'Root assigned the unheld actual continuation and prioritized the sealed Semantic LowNineTrap supplier after the completed x3 chain. This is one first native invocation with six accepted imports reused only; no held or Root-reserved source is compiled.', 'source_handoff':pin((A/'HANDOFF.json').read_bytes()), 'source_api':h['api'], 'source_scope':h['native_projection'], 'source_comparison':h['comparison'], 'scope':scope}
cfg['sources'] = [{'module':module,'source_file':subject['path'],'pin':subject['source'],'prints':prints,'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[]}]
assert cfg['limits'] == {'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr = {'schema':'p196-low-nine-trap-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':g,'accepted_rows':rows,'source_scope':h['native_projection']}
imp = {'schema':'p196-low-nine-trap-originals-v1','status':'EXACT_6_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'accepted_rows_preserved_whole':True}}
old = (P/'run_local_phase5_three_one_once.py').read_text(); new = old
ed = [('actual_continuation/phase5_three_one"','actual_continuation/low_nine_trap"'), ('local_phase5_three_one_attempt01','local_low_nine_trap_attempt01'), ('p196-local-phase5-three-one-','p196-local-low-nine-trap-'), ('EXACT_28_ORIGINALS','EXACT_6_ORIGINALS'), ('==28','==6'), ('sum(len(s["prints"]) for s in config["sources"])==13','sum(len(s["prints"]) for s in config["sources"])==1'), ('len(config["sources"])==2','len(config["sources"])==1'), ('len(passed)==2','len(passed)==1'), ('dependency_order"][:-2]','dependency_order"][:-1]')]
for a,b in ed: assert a in new; new = new.replace(a,b)
back = new
for a,b in reversed(ed): back = back.replace(b,a)
assert back == old; ast.parse(new)
B.mkdir(); dump(B/'CONFIG.json',cfg); dump(B/'PROJECTION.json',pr); dump(B/'IMPORTS.json',imp)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:
    write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_low_nine_trap_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
