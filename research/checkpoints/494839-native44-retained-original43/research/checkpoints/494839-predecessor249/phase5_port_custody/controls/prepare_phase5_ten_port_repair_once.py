from pathlib import Path
import copy, hashlib, json, os, re, shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_ten_port'
B=R/'runtime_pending/actual_continuation/phase5_ten_port_repair'
A=R/'frontier_pending/phase5_ten_port_repair/packet'
O=R/'frontier_pending/phase5_ten_port/packet'
T=P/'local_phase5_ten_port_attempt01'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'existing successor must be reconciled'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='9bc1d952608a9d09d51aabfae7d116b2b3694794'
for name,key in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','inverse'),('COMPARISON.json','comparison')]:assert pin((A/name).read_bytes())==h[key]
for row in read(A/'INDEX.json')['files']:assert pin((A/row['path']).read_bytes())==row['pin']
comparison=read(A/'COMPARISON.json');assert comparison['passed']==339 and comparison['failed']==0
api=read(A/'API.json');oldapi=read(O/'API.json');assert api['counts']=={'own':14,'called':17,'whole_sources':11,'prints':10}
texts={x['module']:x for x in api['whole_sources']}
for row in texts.values():assert pin(row['source_text'].encode())==row['pin']==pin((A/row['path']).read_bytes())
for row in api['own']+api['called']:
 t=texts[row['module']]['source_text'];s=row['span'];assert t[s['char_start']:s['char_end']]==row['full']==row['type']+row['separator']+row['body']
 assert pin(row['full'].encode())==row['full_pin'] and pin(row['type'].encode())==row['type_pin']
oldown={(x['module'],x['name']):x for x in oldapi['own']}
for row in api['own']:
 old=oldown[(row['module'],row['name'])];assert row['type']==old['type']
 if row['name']!='step5_710':assert row['full']==old['full']
inv=read(A/'INVERSE.json');assert len(inv['edits'])==1
old=inv['old_full_source'];new=inv['current_full_source'];e=inv['edits'][0];i=e['start']
assert pin(old.encode())==inv['old_source'] and pin(new.encode())==inv['current_source']
assert old[i:i+len(e['before'])]==e['before'] and old[:i]+e['after']+old[i+len(e['before']):]==new
assert new[:i]+e['before']+new[i+len(e['after']):]==old
scope=read(A/'NATIVE_SCOPE.json');subjects=scope['subjects'];cfg0=read(P/'CONFIG.json');pr=read(P/'PROJECTION.json');imp=read(P/'IMPORTS.json')
assert [x['pin']['git_blob'] for x in subjects]==['0cc829429a291dbb4aea4ec0792f3f23a6044d20','e9b1433f648be5baa36563c060c72ee84f269dff']
prior=read(T/'RESULT.json');auth=read(P/'AUTHENTICATION.json')
assert prior['compiler_invocations']==1 and [x['status'] for x in prior['results']]==['FAILURE','BLOCKED_NOT_INVOKED']
assert auth['accepted_count']==auth['fail_checks']==0 and auth['pass_checks']==57 and not (T/'source_1').exists()
assert cfg0['scope']=={'subjects':2,'original_imports':31,'total_modules':33,'prints':10,'old_source_compiles':0,'original_endpoint_requests':0}
assert cfg0['limits']==scope['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
assert len(imp['installed'])==31 and len(pr['dependency_order'])==33
for row in imp['installed']:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o222==0
for i,s in enumerate(subjects):
 assert pin(Path(s['local_path']).read_bytes())==s['pin']==texts[s['module']]['pin']
 assert s['prints']==cfg0['sources'][i]['prints'] and s['subject_dependencies']==cfg0['sources'][i]['depends_on_subjects']
 for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*s['module'].split('.')).with_suffix('.olean')).exists()
 a=Path(s['local_path']).read_text();b=Path(cfg0['sources'][i]['source_file']).read_text()
 for pattern in [r'^import .*$',r'^set_option .*$',r'^#print axioms .*$']:assert re.findall(pattern,a,re.M)==re.findall(pattern,b,re.M)
 if i==1:assert a==b
assert shutil.disk_usage(R).free>=256*1024*1024+sum(x['object']['bytes'] for x in imp['installed'])
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-ten-port-repair-v1'
cfg['authorization']={**cfg0['authorization'],'text':'Root standing authorization permits the exact one-proof normalization repair and previously blocked Actual first invocation. All31 accepted imports are restore-only; original c411 failure and e9 blocked history remain retained.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'source_inverse':h['inverse'],'prior_failed_result':pin((T/'RESULT.json').read_bytes()),'prior_authentication':pin((P/'AUTHENTICATION.json').read_bytes())}
for i,s in enumerate(subjects):cfg['sources'][i].update(source_file=s['local_path'],pin=s['pin'],prior_status=s['status'])
fields=[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]];back=copy.deepcopy(cfg)
for x in fields:back[x['field']]=x['before']
assert back==cfg0
pr['schema']='p196-phase5-ten-port-repair-current-projection-v1';pr['source_scope']=h['native_scope'];pr['subject_bytes_unchanged']=False
pr['predecessor_projection']=pin((P/'PROJECTION.json').read_bytes());pr['repair_qualification']='One Algebra proof normalization changes; exact31 original rows/order/map retained; Actual unchanged first invocation.'
oldrunner=(P/'run_local_phase5_ten_port_once.py').read_text();runner=oldrunner
edits=[{'before':'actual_continuation/phase5_ten_port"','after':'actual_continuation/phase5_ten_port_repair"','count':1},{'before':'local_phase5_ten_port_attempt01','after':'local_phase5_ten_port_repair_attempt01','count':1},{'before':'p196-local-phase5-ten-port-','after':'p196-local-phase5-ten-port-repair-','count':2},{'before':'UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING','after':'CHANGED_SOURCE_REPAIR_AND_PREVIOUSLY_BLOCKED_FIRST_INVOCATION_PENDING','count':1}]
for e in edits:assert runner.count(e['before'])==e['count'];runner=runner.replace(e['before'],e['after'])
back=runner
for e in reversed(edits):back=back.replace(e['after'],e['before'])
assert back==oldrunner and 'dependency_order"][:-2]' in runner and 'len(config["sources"])==2' in runner
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr)
for name in ['IMPORTS.json','AGENTS_CURRENT.md']:write(B/name,(P/name).read_bytes())
for name in ['HANDOFF.json','INDEX.json','API.json','INVERSE.json','NATIVE_SCOPE.json','COMPARISON.json','SOURCE_INDEX.json']:write(B/('AUTHOR_'+name),(A/name).read_bytes())
for name,p in [('PRIOR_RESULT.json',T/'RESULT.json'),('PRIOR_BATCH_CONSUMED.json',T/'BATCH_CONSUMED.json'),('PRIOR_AUTHENTICATION.json',P/'AUTHENTICATION.json')]:write(B/name,p.read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':fields})
dump(B/'RUNNER_INVERSE.json',{'before':pin(oldrunner.encode()),'after':pin(runner.encode()),'edits':edits})
rp=write(B/'run_local_phase5_ten_port_repair_once.py',runner.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'projection':pin((B/'PROJECTION.json').read_bytes()),'runner':rp,'scope':cfg['scope']}))
