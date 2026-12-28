from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');P=R/'runtime_pending/actual_continuation/phase5_three_one';B=R/'runtime_pending/actual_continuation/six_ten_small_reduced';A=R/'frontier_pending/six_ten_small_reduced/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    if p.exists():
        assert p.read_bytes()==b, ('partial immutable mismatch',str(p))
        return
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not (B/'local_six_ten_small_reduced_attempt01').exists()
assert not B.exists() or {x.name for x in B.iterdir()}=={'CONFIG.json','PROJECTION.json','IMPORTS.json','AGENTS_CURRENT.md','AUTHOR_HANDOFF.json','AUTHOR_INDEX.json'}
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='a751085cfd43e346fe9620ecc881c16b4b15a270'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope')]:assert pin((A/f).read_bytes())==h[k]
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==108 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':4,'called':10,'whole_sources':7,'prints':2}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');v=ns['subject'];subjects=[{'module':v['module'],'pin':v['source'],'path':v['source_path'],'source_path':v['source_path'],'prints':v['prints'],'imports':[{'module':m} for m in re.findall(r'^import (\S+)',Path(v['source_path']).read_text(),re.M)],'process_limits':ns['process_limits']}];mods=[v['module']]
assert [x['pin']['git_blob'] for x in subjects]==['a8e3730b19aeebe3100618e70182a9b686b8fb96']
assert subjects[0]['pin']==h['source'] and len(subjects[0]['prints'])==2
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
for x in subjects:
    source=Path(x['source_path']).read_bytes();assert pin(source)==x['pin']==texts[x['module']]['pin']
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
selected=[m for m in order if m not in mods];order=selected+mods;assert len(selected)==83 and len(order)==84
rows=[pool[m] for m in selected]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    if row['module'] in texts:
        expected=row.get('source');assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':1,'original_imports':83,'total_modules':84,'prints':2,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-six-ten-small-reduced-v1';cfg['scope']=scope
cfg['authorization']={'text':'Root standing authorization selects the exact uninvoked thin SmallReduced composition after108 author source/interface checks. Current Small pair and RootMiddle are accepted and independently raw-authenticated. Only this one new subject is compiled; all83 accepted originals are restored through exact read-only links with unchanged1200s/6GiB/one-thread limits. No held or Root-reserved subject enters the closure.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'selected_original_histories':histories,'scope':scope}
cfg['sources']=[{'module':x['module'],'source_file':x['source_path'],'pin':x['pin'],'prints':[p['selector'] for p in x['prints']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for x in subjects]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-six-ten-small-reduced-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':{m:g[m] for m in order},'accepted_rows':rows,'source_scope':h['native_scope']}
imp={'schema':'p196-six-ten-small-reduced-originals-v1','status':'EXACT_83_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'selected_histories':histories}}
old=(P/'run_local_phase5_three_one_once.py').read_text();new=old
ed=[('actual_continuation/phase5_three_one"','actual_continuation/six_ten_small_reduced"'),('local_phase5_three_one_attempt01','local_six_ten_small_reduced_attempt01'),('p196-local-phase5-three-one-','p196-local-six-ten-small-reduced-'),('EXACT_28_ORIGINALS','EXACT_83_ORIGINALS'),('==28','==83'),('sum(len(s["prints"]) for s in config["sources"])==13','sum(len(s["prints"]) for s in config["sources"])==2'),('    with copied.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())\n    os.chmod(copied,0o444)','    assert pin(data)==original["object"] and Path(original["path"]).stat().st_mode&0o777==0o444\n    os.link(original["path"],copied)\n    assert os.path.samefile(original["path"],copied)'),('SINGLE_OBJECT_ROOT_EXACT_ORIGINAL_COPY','SINGLE_OBJECT_ROOT_EXACT_READ_ONLY_ORIGINAL_LINKS')]
ed.extend([('len(config[\"sources\"])==2','len(config[\"sources\"])==1'),('len(passed)==2','len(passed)==1'),('dependency_order\"][:-2]','dependency_order\"][:-1]')])
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir(exist_ok=True);dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]});write(B/'run_local_six_ten_small_reduced_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
