from pathlib import Path
import ast, hashlib, json, os, re, shutil
R=Path('/workspace/scratch/494839441414')
B=R/'runtime_pending/actual_continuation/phase11_six_four_future'
P=R/'runtime_pending/actual_continuation/phase11_six_four_carry'
A=R/'frontier_pending/phase11_six_four_future/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'prepared state exists; reconcile before mutation'
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='1ddadeff57c0019b5396f45e3e7e32155fb6be10'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('NATIVE_REQUEST.json','native_request'),('STATIC_COMPARISON.json','static_comparison')]:assert pin((A/f).read_bytes())==h[k],f
cmp=read(A/'STATIC_COMPARISON.json');assert cmp['pass']==312 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':13,'called':20,'whole_sources':20,'prints':7}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_REQUEST.json');assert ns['owner']=='/root/runtime_setup'
subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert [x['source']['git_blob'] for x in subjects]==['22da7b9163fb9cec859cd16c0285e98452ea3412','dd02b66c8b8674c57cd7a78fccb1424c0a503d8b']
pr0=read(P/'PROJECTION.json');imp0=read(P/'IMPORTS.json');accepted=read(P/'ACCEPTED_ORIGINALS.json');auth=read(P/'AUTHENTICATION.json')
assert auth['fail_checks']==0 and auth['accepted_count']==len(accepted)==2
assert pin((P/'IMPORTS.json').read_bytes())==ns['prior_inventory']['pin']
assert pr0['accepted_rows']==imp0['installed'] and len(imp0['installed'])==83
assert [x['source']['git_blob'] for x in accepted]==['732f10e3d87784b379b31ff2643b9fa78558467f','7f7e20b5e4eec11271f81231ebe805abc154b2df']
for row in accepted:
    o=next(x for x in auth['source_outcomes'] if x['module']==row['module'])
    assert o['status']=='PASS' and o['result']==row['process'] and row['object']==o['object']
    assert row['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
pool={x['module']:x for x in imp0['installed']+accepted};assert len(pool)==85
g=dict(pr0['complete_import_map'])
for x in subjects:
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['source']==texts[x['module']]['pin']
    g[x['module']]=re.findall(r'^import (\S+)',source.decode(),re.M)
    assert [p['selector'] for p in api['prints'] if p['module']==x['module']]==[p['selector'] for p in x['prints']]
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
order=[];active=set()
def visit(m):
    if m=='Std' or m in order:return
    assert m not in active and m in g,m
    active.add(m)
    for d in g[m]:visit(d)
    active.remove(m);order.append(m)
for m in mods:visit(m)
oldorder=[m for m in order if m not in mods];order=oldorder+mods
assert len(oldorder)==85 and len(order)==87 and set(oldorder)==set(pool)
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m]),m
rows=[pool[m] for m in oldorder]
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o222==0
for row in ns['algebra_projection']['accepted_rows']:assert row['object']==pool[row['module']]['object']
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':2,'original_imports':85,'total_modules':87,'prints':7,'old_source_compiles':0,'original_endpoint_requests':0}
provenance=[{'path':str(P/f),'pin':pin((P/f).read_bytes())} for f in ['PROJECTION.json','IMPORTS.json','AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']]
cfg={'schema':'p196-local-phase11-six-four-future-v1','owner':'runtime_setup','authorization':{'text':'Standing first-native authorization for exact22da/dd02 after complete author source/interface closure312. Prior Carry732f/7f7e now have authenticated sole originals. All85 accepted objects are restore-only. No independent current peer is inferred from historical source-only metadata.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_request'],'source_comparison':h['static_comparison'],'selected_original_histories':provenance,'scope':scope},'policy':pin((P/'AGENTS_CURRENT.md').read_bytes()),'scope':scope,'limits':ns['limits'],'sources':[{'module':x['module'],'source_file':x['source_path'],'pin':x['source'],'prints':[p['selector'] for p in x['prints']],'prior_status':'NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects],'excluded':['manager420-held sources','Root-reserved uninvoked subjects','interrupted1f12 and blocked761c','superseded9c19','failed629ae and blocked e8f']}
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase11-six-four-future-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['native_request'],'inventory_provenance':provenance}
imports={'schema':'p196-exact-accepted-original-imports-v1','status':'EXACT_85_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'provenance':provenance}
old=(P/'run_local_phase11_six_four_carry_once.py').read_text();new=old
ed=[('phase11_six_four_carry','phase11_six_four_future'),('p196-local-phase11-six-four-carry-','p196-local-phase11-six-four-future-'),('EXACT_83_ORIGINALS_INSTALLED_READ_ONLY','EXACT_85_ORIGINALS_INSTALLED_READ_ONLY'),('==83','==85'),('sum(len(s["prints"]) for s in config["sources"])==13','sum(len(s["prints"]) for s in config["sources"])==7')]
for a,b in ed:assert a in new,a;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imports)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','STATIC_COMPARISON.json','NATIVE_REQUEST.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase11_six_four_future_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','scope':scope,'config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'imports':pin((B/'IMPORTS.json').read_bytes()),'source_checks':312}))
