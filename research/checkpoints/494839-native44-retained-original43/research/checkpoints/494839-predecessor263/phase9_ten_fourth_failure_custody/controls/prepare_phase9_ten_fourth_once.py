from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair3'
PREV=R/'runtime_pending/actual_continuation/phase9_twelve_third_repair'
B=R/'runtime_pending/actual_continuation/phase9_ten_fourth'
A=R/'frontier_pending/phase9_ten_fourth/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='157957e7fb54bbc222b5fa1ae4d10e3ba926cdba'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('COMPARISON.json','static_comparison')]:assert pin((A/f).read_bytes())==h[k]
assert pin((A/'PHASE9_NATIVE_SCOPE.json').read_bytes())==h['phase9_pair']['boundary'] and pin((A/'PHASE9_IMPORTS.json').read_bytes())==h['phase9_pair']['imports']
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['pass']==790 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':50,'called':29,'whole_sources':17,'prints':12}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'PHASE9_NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert ns['scope']=={'subjects':2,'retained_originals':80,'total_modules':82,'prints':9,'old_source_compiles':0,'original_endpoint_requests':0}
assert [x['pin']['git_blob'] for x in subjects]==['af94cc885b963d7f65b1d84bb9a144087ae626e2','bea720216fc119a44fc2f6f8da9a9aced587910e']
assert subjects==h['subjects'] and ns['order']==mods and ns['api']==h['api'] and ns['source_index']==h['source_index']
assert 'P196.W20ScalarT240.Terminal5EightSixFifthRefinedActual' not in mods
old_imports=read(PREV/'IMPORTS.json')['installed'];accepted=read(PREV/'ACCEPTED_ORIGINALS.json');auth=read(PREV/'AUTHENTICATION.json')
assert auth['fail_checks']==0 and auth['accepted_count']==1 and len(old_imports)==79
pool={x['module']:x for x in old_imports+accepted};assert len(pool)==80
author_rows=read(A/'PHASE9_IMPORTS.json')['installed'];assert len(author_rows)==80 and len({x['module'] for x in author_rows})==80
for row in author_rows:assert row==pool[row['module']]
g=read(PREV/'PROJECTION.json')['complete_import_map']
for x in subjects:
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['pin']==texts[x['module']]['pin'] and source==(A/texts[x['module']]['path']).read_bytes()
    imports=re.findall(r'^import (\S+)',source.decode(),re.M);assert imports==[d['module'] for d in x['imports']];g[x['module']]=imports
    assert [p['selector'] for p in api['prints'] if p['module']==x['module']]==[p['selector'] for p in x['prints']]
    assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
seen=set();order=[]
def visit(m):
    if m=='Std' or m in seen:return
    assert m in g,m
    seen.add(m)
    for d in g[m]:visit(d)
    order.append(m)
for m in mods:visit(m)
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==80 and len(order)==82 and set(selected)==set(pool)
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts:
        expected=row.get('source');assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert shutil.disk_usage(R).free>=120*1024*1024
history={'prior_projection':pin((PREV/'PROJECTION.json').read_bytes()),'prior_imports':pin((PREV/'IMPORTS.json').read_bytes()),'accepted_rows':pin((PREV/'ACCEPTED_ORIGINALS.json').read_bytes()),'authentication':pin((PREV/'AUTHENTICATION.json').read_bytes()),'author_complete_inventory':pin((A/'PHASE9_IMPORTS.json').read_bytes()),'whole_80_rows_identical':True}
scope={'subjects':2,'original_imports':80,'total_modules':82,'prints':9,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase9-ten-fourth-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root standing authorization selects the exact independent phase9 TenFourth Algebra and Actual originals after790 complete source/interface checks. The80 accepted originals and current8e27 provider are restore-only. The dependent phase5 refinement and all Root-reserved modules are outside this two-source scope. Unchanged1200s/6GiB/one-thread limits.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['phase9_pair']['boundary'],'source_comparison':h['static_comparison'],'selected_original_history':history,'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':x['status'],'depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase9-ten-fourth-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['phase9_pair']['boundary']}
imp={'schema':'p196-phase9-ten-fourth-originals-v1','status':'EXACT_80_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':history}
old=(P/'run_local_phase5_six_eight_fourth_repair3_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth_repair3"','actual_continuation/phase9_ten_fourth"'),('local_phase5_six_eight_fourth_repair3_attempt01','local_phase9_ten_fourth_attempt01'),('p196-local-phase5-six-eight-fourth-repair3-','p196-local-phase9-ten-fourth-'),('sum(len(s["prints"]) for s in config["sources"])==12','sum(len(s["prints"]) for s in config["sources"])==9'),('CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING','TWO_NEW_SUBJECTS_ACCEPTED_PREDECESSORS_RESTORE_ONLY')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','PHASE9_NATIVE_SCOPE.json','PHASE9_IMPORTS.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_phase9_ten_fourth_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
