from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair3'
B=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_actual_repair'
A=R/'frontier_pending/phase5_six_eight_fourth_actual_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'preparation exists; reconcile without replay'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='bdc4e0a535bb18d2bf0127e09457ded789583a5a'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse'),('SOURCE_INDEX.json','source_index')]:assert pin((A/f).read_bytes())==h[k]
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['pass']==276 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':5,'called':26,'whole_sources':10,'prints':3}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp0=read(P/'IMPORTS.json')
auth=read(P/'AUTHENTICATION.json');accepted=read(P/'ACCEPTED_ORIGINALS.json');prior=read(P/'local_phase5_six_eight_fourth_repair3_attempt01/RESULT.json')
assert [ns[k] for k in ['subject_count','retained_original_count','module_count','print_count']]==[1,81,82,3]
assert auth['fail_checks']==0 and auth['accepted_count']==1 and [x['status'] for x in prior['results']]==['PASS','FAILURE']
assert prior['results'][1]['object'] is None and prior['results'][1]['result_pin']==ns['failed_result']==h['prior_outcome']['result']
assert prior['results'][1]['stdout']==h['prior_outcome']['stdout']
assert len(accepted)==1 and accepted[0]['source']==cfg0['sources'][0]['pin']==h['accepted_dependency']['source']
assert accepted[0]['source']['git_blob']=='c9769818816a129f3a4735bcb6a32296b822686d'
assert accepted[0]['process']==prior['results'][0]['result_pin'] and accepted[0]['object']==prior['results'][0]['object']
assert accepted[0]['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
assert pin((P/'ACCEPTED_ORIGINALS.json').read_bytes())==h['accepted_dependency']['originals']
rows=copy.deepcopy(imp0['installed'])+copy.deepcopy(accepted)
assert len(rows)==len({x['module'] for x in rows})==81
for row in rows:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
assert len(ns['subjects'])==1
x=ns['subjects'][0];assert x['pin']['git_blob']=='8eec0fa71c5fd6459853279b8ba18e9cd68490bb'
order=pr0['dependency_order'];g=pr0['complete_import_map']
assert len(order)==len(set(order))==82 and order[-1]==x['module'] and ns['order']==[x['module']]
assert set(order[:-1])=={r['module'] for r in rows}
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
raw=Path(x['source_path']).read_bytes();assert pin(raw)==x['pin']==texts[x['module']]['pin']
assert re.findall(r'^import (\S+)',raw.decode(),re.M)==g[x['module']]==[z['module'] for z in x['imports']]
for z in x['imports']:assert {r['module']:r for r in rows}[z['module']]['source']==z['pin']
assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
assert [p['selector'] for p in x['prints']]==cfg0['sources'][1]['prints']
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
inv=read(A/'INVERSE.json');before=inv['whole_before_text'];after=inv['whole_after_text']
assert pin(before.encode())==inv['before']==cfg0['sources'][1]['pin'] and pin(after.encode())==inv['after']==x['pin']
assert before.encode()==(P/'local_phase5_six_eight_fourth_repair3_attempt01/source_1/SOURCE.lean.txt').read_bytes()
assert len(inv['regions'])==1
fwd=before
for e in inv['regions']:
 assert pin(e['before_full'].encode())==e['before_full_pin'] and pin(e['after_full'].encode())==e['after_full_pin']
 assert fwd.count(e['before_full'])==1;fwd=fwd.replace(e['before_full'],e['after_full'])
back=after
for e in reversed(inv['regions']):
 assert back.count(e['after_full'])==1;back=back.replace(e['after_full'],e['before_full'])
assert fwd==after and back==before
delta=inv['exact_small_delta'];assert before.count(delta['before'])==1 and before.replace(delta['before'],delta['after'])==after
changed=inv['regions'][0]['name']
for decl in api['own']:
 if decl['qualified_name']==changed:assert inv['regions'][0]['before_full'].startswith(decl['type']+decl['separator'])
 else:assert before.count(decl['full'])==1
assert shutil.disk_usage(R).free>=120*1024*1024
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-six-eight-fourth-actual-repair-v1'
cfg['scope']={'subjects':1,'original_imports':81,'total_modules':82,'prints':3,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['authorization']={'text':'Standing Root authorization permits this statement-preserving Actual repair after complete author source/interface closure. Only two branch-normalizing change steps are added. Accepted c976 Algebra and all80 earlier originals are restore-only; failed9d2 remains retained.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'source_inverse':h['whole_inverse'],'scope':cfg['scope'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_original_global_result':pin((P/'local_phase5_six_eight_fourth_repair3_attempt01/RESULT.json').read_bytes())}
cfg['sources']=[copy.deepcopy(cfg0['sources'][1])]
cfg['sources'][0].update(source_file=x['source_path'],pin=x['pin'],prior_status=x['status'],depends_on_subjects=[])
assert cfg['limits']==cfg0['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr=copy.deepcopy(pr0);pr.update(schema='p196-phase5-six-eight-fourth-actual-repair-current-projection-v1',scope=cfg['scope'],accepted_rows=rows,source_scope=h['native_scope'],prior_original_source=cfg['authorization']['prior_original_global_result'])
imp=copy.deepcopy(imp0);imp.update(schema='p196-phase5-six-eight-fourth-actual-repair-originals-v1',status='EXACT_81_ORIGINALS_INSTALLED_READ_ONLY',installed=rows)
imp['history']={'prior_history':imp0['history'],'prior_imports':pin((P/'IMPORTS.json').read_bytes()),'new_accepted_algebra':pin((P/'ACCEPTED_ORIGINALS.json').read_bytes()),'new_accepted_algebra_authentication':pin((P/'AUTHENTICATION.json').read_bytes())}
old=(P/'run_local_phase5_six_eight_fourth_repair3_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth_repair3"','actual_continuation/phase5_six_eight_fourth_actual_repair"'),('local_phase5_six_eight_fourth_repair3_attempt01','local_phase5_six_eight_fourth_actual_repair_attempt01'),('p196-local-phase5-six-eight-fourth-repair3-','p196-local-phase5-six-eight-fourth-actual-repair-'),('EXACT_80_ORIGINALS_INSTALLED_READ_ONLY','EXACT_81_ORIGINALS_INSTALLED_READ_ONLY'),('len(hydration["installed"])==80','len(hydration["installed"])==81'),('["dependency_order"][:-2]','["dependency_order"][:-1]'),('len({r["module"] for r in hydration["installed"]})==80','len({r["module"] for r in hydration["installed"]})==81'),('len(config["sources"])==2 and sum(len(s["prints"]) for s in config["sources"])==12','len(config["sources"])==1 and sum(len(s["prints"]) for s in config["sources"])==3'),('len(list(objects.rglob("*.olean")))==80','len(list(objects.rglob("*.olean")))==81'),('CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING','CHANGED_ACTUAL_ONLY_ACCEPTED_ALGEBRA_RESTORE_ONLY'),('"PASS" if len(passed)==2 else "MIXED_OR_FAILURE"','"PASS" if len(passed)==1 else "MIXED_OR_FAILURE"')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'IMPORTS_INVERSE.json',{'before':pin((P/'IMPORTS.json').read_bytes()),'after':pin((B/'IMPORTS.json').read_bytes()),'whole_before':imp0,'whole_after':imp})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase5_six_eight_fourth_actual_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
