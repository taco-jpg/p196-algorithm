from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');P=R/'runtime_pending/actual_continuation/phase5_three_one';B=R/'runtime_pending/actual_continuation/phase11_seven_future';A=R/'frontier_pending/phase11_seven_future/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='870a43fb06ea559737405e1c0be7013f1d339136'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope')]:assert pin((A/f).read_bytes())==h[k]
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==260 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':20,'called':11,'whole_sources':9,'prints':10}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');subjects=ns['subjects'];mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['eae329ef5ec9aee67c1d1fe831002048e6e2e3f0','5d4ef69349529405023d82ed20c59d2e91516d1e']
assert ns['order']==mods and ns['subject_count']==2 and ns['print_count']==10
g={};pool={};histories=[]
for name in ['six_ten_small','phase10_zero_nine_trap','phase11_one_second']:
    q=R/'runtime_pending/actual_continuation'/name;g.update(read(q/'PROJECTION.json')['complete_import_map'])
    assert read(q/'AUTHENTICATION.json')['fail_checks']==0
    for row in read(q/'IMPORTS.json')['installed']+read(q/'ACCEPTED_ORIGINALS.json'):
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row
    histories.append({'base':str(q),'projection':pin((q/'PROJECTION.json').read_bytes()),'imports':pin((q/'IMPORTS.json').read_bytes()),'accepted_rows':pin((q/'ACCEPTED_ORIGINALS.json').read_bytes()),'authentication':pin((q/'AUTHENTICATION.json').read_bytes())})
for f in ['runtime_pending/checkpoint254/ROOT_CP254_ORIGINAL_HYDRATION.json']:
    p=R/f;j=read(p);assert j['compiler_invocations']==j['accepted_replays']==0
    for row in j['installed']:
        if row['module'] in pool:assert pool[row['module']]['object']==row['object']
        pool[row['module']]=row;g[row['module']]=row['imports']
    histories.append({'root_hydration':pin(p.read_bytes()),'path':str(p)})
for x,advertised in zip(subjects,h['sources']):
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['pin']==advertised['pin']==texts[x['module']]['pin']
    assert source==(A/x['path']).read_bytes()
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
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==75 and len(order)==77
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts:
        expected=row.get('source');assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':2,'original_imports':75,'total_modules':77,'prints':10,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase11-seven-future-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root standing authorization selects the prioritized exact uninvoked phase11 future pair after the full260 author source/interface checks. Current RootCP254 suppliers are independently authenticated from their existing original processes. Only these two subjects are compiled; all75 accepted originals are restored through exact read-only links with unchanged1200s/6GiB/one-thread limits. No held or Root-reserved subject enters the closure.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'selected_original_histories':histories,'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-phase11-seven-future-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['native_scope']}
imp={'schema':'p196-phase11-seven-future-originals-v1','status':'EXACT_75_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'selected_histories':histories}}
old=(P/'run_local_phase5_three_one_once.py').read_text();new=old
ed=[('actual_continuation/phase5_three_one"','actual_continuation/phase11_seven_future"'),('local_phase5_three_one_attempt01','local_phase11_seven_future_attempt01'),('p196-local-phase5-three-one-','p196-local-phase11-seven-future-'),('EXACT_28_ORIGINALS','EXACT_75_ORIGINALS'),('==28','==75'),('sum(len(s["prints"]) for s in config["sources"])==13','sum(len(s["prints"]) for s in config["sources"])==10'),('    with copied.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())\n    os.chmod(copied,0o444)','    assert pin(data)==original["object"] and Path(original["path"]).stat().st_mode&0o777==0o444\n    os.link(original["path"],copied)\n    assert os.path.samefile(original["path"],copied)'),('SINGLE_OBJECT_ROOT_EXACT_ORIGINAL_COPY','SINGLE_OBJECT_ROOT_EXACT_READ_ONLY_ORIGINAL_LINKS')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_phase11_seven_future_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
