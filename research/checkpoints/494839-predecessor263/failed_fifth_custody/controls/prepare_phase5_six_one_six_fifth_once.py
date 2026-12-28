from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair3';B=R/'runtime_pending/actual_continuation/phase5_six_one_six_fifth';A=R/'frontier_pending/phase5_six_one_six_fifth_projection/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='cefe952838c9ec21a8336aeca770f5f3798dcef4'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse')]:assert pin((A/f).read_bytes())==h[k]
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['pass']==427 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':31,'called':21,'whole_sources':12,'prints':9}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['b58b15bcd4f4b466cd57415590afce1be98b4d38','e8f458176192b4fbb0de80141509a9277bbecd77']
assert ns['subject_count']==2 and ns['print_count']==9

inv=read(A/'INVERSE.json');before=inv['whole_before_text'];after=inv['whole_after_text']
assert pin(before.encode())==inv['before'] and pin(after.encode())==inv['after']==subjects[0]['pin']
assert inv['before']['git_blob']=='dde43031f986afe2d566daed109a85988677e016' and len(inv['regions'])==3
fwd=before
for e in inv['regions']:
    assert fwd.count(e['before_full'])==1;fwd=fwd.replace(e['before_full'],e['after_full'])
back=after
for e in reversed(inv['regions']):
    assert back.count(e['after_full'])==1;back=back.replace(e['after_full'],e['before_full'])
assert fwd==after and back==before

g={};pool={};histories=[]
for name in ['phase5_six_eight_fourth_actual_repair']:
    q=R/'runtime_pending/actual_continuation'/name;g.update(read(q/'PROJECTION.json')['complete_import_map'])
    assert read(q/'AUTHENTICATION.json')['fail_checks']==0
    for row in read(q/'IMPORTS.json')['installed']+read(q/'ACCEPTED_ORIGINALS.json'):
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row
    histories.append({'base':str(q),'projection':pin((q/'PROJECTION.json').read_bytes()),'imports':pin((q/'IMPORTS.json').read_bytes()),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'authentication':pin((q/'AUTHENTICATION.json').read_bytes())})
for f in []:
    p=R/f;j=read(p);assert j['compiler_invocations']==j['accepted_replays']==0
    for row in j['installed']:
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row;g[row['module']]=row['imports']
    histories.append({'root_hydration':pin(p.read_bytes()),'path':str(p)})
for x in subjects:
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['pin']==next(z['pin'] for z in h['subjects'] if z['module']==x['module'])==texts[x['module']]['pin']
    assert source==(A/texts[x['module']]['path']).read_bytes()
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
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==82 and len(order)==84
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts:
        expected=row.get('source');assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':2,'original_imports':82,'total_modules':84,'prints':9,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-six-one-six-fifth-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root standing authorization selects the exact preventive b58b Algebra and unchanged e8f Actual after427 source/interface checks. Original dde was never invoked. Current c976/8eec plus80 earlier accepted originals are restore-only, with unchanged1200s/6GiB/one-thread limits. No held or Root-reserved subject enters the closure.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'selected_original_histories':histories,'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':x['status'],'depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase5-six-one-six-fifth-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['native_scope']}
imp={'schema':'p196-phase5-six-one-six-fifth-originals-v1','status':'EXACT_82_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'selected_histories':histories}}
old=(P/'run_local_phase5_six_eight_fourth_repair3_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth_repair3"','actual_continuation/phase5_six_one_six_fifth"'),('local_phase5_six_eight_fourth_repair3_attempt01','local_phase5_six_one_six_fifth_attempt01'),('p196-local-phase5-six-eight-fourth-repair3-','p196-local-phase5-six-one-six-fifth-'),('EXACT_80_ORIGINALS','EXACT_82_ORIGINALS'),('==80','==82'),('sum(len(s["prints"]) for s in config["sources"])==12','sum(len(s["prints"]) for s in config["sources"])==9'),('CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING','TWO_NEW_SUBJECTS_ACCEPTED_PREDECESSORS_RESTORE_ONLY')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_phase5_six_one_six_fifth_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
