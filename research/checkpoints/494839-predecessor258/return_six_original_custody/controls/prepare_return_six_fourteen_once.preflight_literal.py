from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R = Path('/workspace/scratch/494839441414')
P = R / 'runtime_pending/actual_continuation/phase5_three_one'
B = R / 'runtime_pending/actual_continuation/return_six_fourteen'
A = R / 'semantic_pending/return_five_six_trap/return_six_fourteen_packet'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f: f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
def dump(p, v): write(p, (json.dumps(v, indent=2)+'\n').encode())

assert not B.exists(), 'preparation already exists; reconcile'
h = read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob'] == '6b9f4a6c9f1a37693957d5d7a50072103c4ac7e0'
for f, k in [('INDEX.json','index'), ('COMPLETE_API.json','api'), ('COMPARISON.json','comparison'), ('NATIVE_PROJECTION.json','native_projection')]:
    assert pin((A/f).read_bytes()) == h[k]
for path, expected in read(A/'INDEX.json')['files'].items():
    assert pin((A/path).read_bytes()) == expected
comparison = read(A/'COMPARISON.json')
assert comparison['passed'] == 832 and comparison['failed'] == 0
api = read(A/'COMPLETE_API.json')
assert api['counts'] == {'own':8, 'called':123, 'whole_sources':14, 'prints':4}
texts = {x['module']:x for x in api['whole_sources']}
for x in texts.values(): assert pin(x['source_text'].encode()) == x['pin'] == pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s = x['span']
    assert texts[x['module']]['source_text'][s['char_start']:s['char_end']] == x['full'] == x['type']+x['separator']+x['body']
    for k in ['full','type','body']: assert pin(x[k].encode()) == x[k+'_pin']
projection = read(A/'NATIVE_PROJECTION.json')
assert projection['scope'] == {'subjects':2,'accepted_originals':50,'modules':52,'audits':4}
subjects = projection['subjects']; mods = [x['module'] for x in subjects]
assert subjects == h['sources']
assert [x['source']['git_blob'] for x in subjects] == ['1a4accb7cae4554bebf338487b021b6533755094','ff46de9b72c9cbd3945005c7619873089ec6734a']
g = projection['complete_import_map']; author_order = projection['dependency_order']; rows = copy.deepcopy(projection['accepted_rows'])
hp=R/'runtime_pending/checkpoint253/RETURN_SIX_FOURTEEN_ROOT_ORIGINAL_HYDRATION.json';hj=read(hp)
assert pin(hp.read_bytes())['git_blob']=='8310989aba03a341d995b3e80105b97950c47357' and hj['compiler_invocations']==hj['accepted_replays']==0
root_rows={x['module']:x for x in hj['installed']};path_bindings=[]
for i,row in enumerate(rows):
    if row['module'] in root_rows:
        current=root_rows[row['module']];original=Path(row['path'])
        assert current['source']==row['source'] and current['object']==row['object']==pin(original.read_bytes())
        path_bindings.append({'author_original_row':copy.deepcopy(row),'current_accepted_row':current,'hydration':pin(hp.read_bytes()),'original_mode_preserved':original.stat().st_mode&0o777})
        rows[i]['path']=current['path'];rows[i]['runtime_path_binding']=path_bindings[-1]
assert len(path_bindings)==3

assert len(author_order) == len(set(author_order)) == 52
selected = [m for m in author_order if m not in mods]; order = selected + mods
assert [x['module'] for x in rows] == selected and len(rows) == 50
for i,m in enumerate(order): assert all(d == 'Std' or d in order[:i] for d in g[m])
for subject in subjects:
    module = subject['module']; source = Path(subject['path']).read_bytes()
    assert pin(source) == subject['source'] == texts[module]['pin']
    assert re.findall(r'^import (\S+)', source.decode(), re.M) == g[module]
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
        assert not (R/parent/Path(*module.split('.')).with_suffix('.olean')).exists()
for row in rows:
    p = Path(row['path'])
    assert pin(p.read_bytes()) == row['object'] and p.stat().st_mode & 0o222 == 0
    if row['module'] in texts:
        expected = row.get('source')
        assert texts[row['module']]['pin'] == expected if expected else texts[row['module']]['pin']['sha256'] == row['source_sha256']
assert api['prints'] == projection['prints']
assert [len([p for p in api['prints'] if p['module'] == m]) for m in mods] == [1,3]
assert shutil.disk_usage(R).free >= 120*1024*1024 + sum(x['object']['bytes'] for x in rows)

scope = {'subjects':2,'original_imports':50,'total_modules':52,'prints':4,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0 = read(P/'CONFIG.json'); cfg = copy.deepcopy(cfg0)
cfg['schema'] = 'p196-local-return-six-fourteen-v1'; cfg['scope'] = scope
cfg['authorization'] = {'text':'Root assigned the unheld actual continuation and prioritized the sealed Semantic x6/y14 trap pair after the completed x3 chain. Two first native subject invocations reuse fifty accepted imports only; no held or Root-reserved source is compiled. Scratch reserve120MiB after copies; wall1200s/address-space6GiB/one thread unchanged.', 'source_handoff':pin((A/'HANDOFF.json').read_bytes()), 'source_api':h['api'], 'source_scope':h['native_projection'], 'source_comparison':h['comparison'], 'scope':scope}
cfg['sources'] = [{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':[p['name'] for p in api['prints'] if p['module']==x['module']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits'] == {'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr = {'schema':'p196-return-six-fourteen-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':g,'accepted_rows':rows,'source_scope':h['native_projection']}
imp = {'schema':'p196-return-six-fourteen-originals-v1','status':'EXACT_50_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'accepted_rows_preserved_whole':True}}
old = (P/'run_local_phase5_three_one_once.py').read_text(); new = old
ed = [('actual_continuation/phase5_three_one"','actual_continuation/return_six_fourteen"'), ('local_phase5_three_one_attempt01','local_return_six_fourteen_attempt01'), ('p196-local-phase5-three-one-','p196-local-return-six-fourteen-'), ('EXACT_28_ORIGINALS','EXACT_50_ORIGINALS'), ('==28','==50'), ('sum(len(s["prints"]) for s in config["sources"])==43','sum(len(s["prints"]) for s in config["sources"])==4')]
for a,b in ed: assert a in new; new = new.replace(a,b)
back = new
for a,b in reversed(ed): back = back.replace(b,a)
assert back == old; ast.parse(new)
B.mkdir(); dump(B/'CURRENT_PATH_BINDINGS.json',path_bindings); dump(B/'CONFIG.json',cfg); dump(B/'PROJECTION.json',pr); dump(B/'IMPORTS.json',imp)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:
    write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_return_six_fourteen_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
