from pathlib import Path
import ast, copy, hashlib, json, os, re, shutil

R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_three_one'
B=R/'runtime_pending/actual_continuation/seven_row_projection'
A=R/'semantic_pending/seven_row_projection/packet'
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())

assert not B.exists(),'preparation exists; reconcile'
h=read(A/'HANDOFF.json')
assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='665781342969b38dd1a96e61ae19cd60f34f6c01'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection')]:
    assert pin((A/f).read_bytes())==h[k]
for f,expected in read(A/'INDEX.json')['files'].items():assert pin((A/f).read_bytes())==expected
comparison=read(A/'COMPARISON.json');assert comparison['passed']==1175 and comparison['failed']==0
api=read(A/'COMPLETE_API.json');assert api['counts']=={'own':143,'called':27,'whole_sources':3,'prints':11}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
    s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
    for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
projection=read(A/'NATIVE_PROJECTION.json')
assert projection['scope']=={'subjects':1,'accepted_originals':2,'modules':3,'audits':11}
assert projection['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
subjects=projection['subjects'];assert len(subjects)==1 and subjects[0]['source']==h['source'] and subjects[0]['path']==h['path']
assert [x['source']['git_blob'] for x in subjects]==['aa81c29f91c19b8d4814f669299a4637e8a40f4b']
mods=[x['module'] for x in subjects];g=projection['complete_import_map']
for x in subjects:
    source=Path(x['path']).read_bytes();assert pin(source)==x['source']==texts[x['module']]['pin']
    assert re.findall(r'^import (\S+)',source.decode(),re.M)==g[x['module']]
    for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:
        assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
order=[m for m in projection['dependency_order'] if m not in mods]+mods
assert len(order)==len(set(order))==3 and set(order)==set(g)
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
originals={x['module']:copy.deepcopy(x) for x in projection['accepted_rows']};assert len(originals)==2
rows=[originals[m] for m in order[:-1]]
histories=[];bindings=[]
for row in rows:
    p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
    expected=row.get('source')
    assert texts[row['module']]['pin']==expected if expected else texts[row['module']]['pin']['sha256']==row['source_sha256']
assert api['prints']==projection['prints']
assert [len([p for p in api['prints'] if p['module']==x['module']]) for x in subjects]==[11]
assert shutil.disk_usage(R).free>=120*1024*1024
scope={'subjects':1,'original_imports':2,'total_modules':3,'prints':11,'old_source_compiles':0,'original_endpoint_requests':0}
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-seven-row-projection-v1';cfg['scope']=scope
cfg['authorization']={'text':'Standing Root authorization selects the unchanged saved seven-row projection certificate. Both accepted suppliers retain their original source/process/object qualifications and are restored through exact read-only links. Only this one new subject compiles under unchanged1200s/6GiB/one-thread limits; no query or actual caps claim is introduced.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'scope':scope,'selected_original_histories':histories}
cfg['sources']=[{'module':x['module'],'source_file':x['path'],'pin':x['source'],'prints':[p['name'] for p in api['prints'] if p['module']==x['module']],'prior_status':'UNCHANGED_SOURCE_NOT_INVOKED','depends_on_subjects':[d for d in g[x['module']] if d in mods]} for i,x in enumerate(subjects)]
assert cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr={'schema':'p196-seven-row-projection-current-projection-v1','scope':scope,'dependency_order':order,'complete_import_map':g,'accepted_rows':rows,'source_scope':h['native_projection']}
imp={'schema':'p196-seven-row-projection-originals-v1','status':'EXACT_2_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_projection':h['native_projection'],'accepted_rows_preserved_whole':True,'selected_histories':histories}}
old=(P/'run_local_phase5_three_one_once.py').read_text();new=old
ed=[('actual_continuation/phase5_three_one"','actual_continuation/seven_row_projection"'),('local_phase5_three_one_attempt01','local_seven_row_projection_attempt01'),('p196-local-phase5-three-one-','p196-local-seven-row-projection-'),('EXACT_28_ORIGINALS','EXACT_2_ORIGINALS'),('len(hydration["installed"])==28','len(hydration["installed"])==2'),('len({r["module"] for r in hydration["installed"]})==28','len({r["module"] for r in hydration["installed"]})==2'),('len(list(objects.rglob("*.olean")))==28','len(list(objects.rglob("*.olean")))==2'),('[:-2]','[:-1]'),('len(config["sources"])==2','len(config["sources"])==1'),('sum(len(s["prints"]) for s in config["sources"])==13','sum(len(s["prints"]) for s in config["sources"])==11'),('    with copied.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())\n    os.chmod(copied,0o444)','    assert pin(data)==original["object"] and Path(original["path"]).stat().st_mode&0o777==0o444\n    os.link(original["path"],copied)\n    assert os.path.samefile(original["path"],copied)'),('SINGLE_OBJECT_ROOT_EXACT_ORIGINAL_COPY','SINGLE_OBJECT_ROOT_EXACT_READ_ONLY_ORIGINAL_LINKS')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);dump(B/'CURRENT_PATH_BINDINGS.json',bindings)
write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_seven_row_projection_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
