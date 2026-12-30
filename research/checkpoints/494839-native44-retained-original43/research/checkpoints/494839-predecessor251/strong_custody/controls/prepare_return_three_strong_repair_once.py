from pathlib import Path
import copy, hashlib, json, os, re, shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/return_three_strong'
B=R/'runtime_pending/actual_continuation/return_three_strong_repair'
A=R/'frontier_pending/return_three_strong_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,x):write(p,(json.dumps(x,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='e1b15a9c0e44e66099ef0612cf5c42b5882d027d'
for f,k in [('INDEX.json','index'),('SOURCE_INDEX.json','source_index'),('API.json','api'),('INVERSE.json','inverse'),('COMPARISON.json','comparison')]:assert pin((A/f).read_bytes())==h[k]
for row in read(A/'INDEX.json')['files']:assert pin((A/row['path']).read_bytes())==row['pin']
cmp=read(A/'COMPARISON.json');assert cmp['passed']==314 and cmp['failed']==0
api=read(A/'API.json');assert api['counts']=={'own':17,'called':19,'whole_sources':14,'prints':16}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body'];assert pin(x['full'].encode())==x['full_pin']
prior=read(P/'local_return_three_strong_attempt01/RESULT.json');auth=read(P/'AUTHENTICATION.json');cfg0=read(P/'CONFIG.json')
assert pin((P/'AUTHENTICATION.json').read_bytes())['git_blob']=='6058bc8139f90fcf26ac906d79d3a55640e67129' and auth['fail_checks']==0 and auth['accepted_count']==0
assert auth['global_result']==pin((P/'local_return_three_strong_attempt01/RESULT.json').read_bytes())
assert [x['status'] for x in prior['results']]==['FAILURE','BLOCKED_NOT_INVOKED'] and prior['compiler_invocations']==1
assert prior['results'][0]['result_pin']['git_blob']=='5c98992b6f25ea1807b7ccc2a72658afc130f4a9' and prior['results'][0]['object'] is None
iv=read(A/'INVERSE.json');old=(P/'local_return_three_strong_attempt01/source_0/SOURCE.lean.txt').read_text()
assert old==iv['old_text'] and pin(old.encode())==iv['old_source']==cfg0['sources'][0]['pin']
current=old
for op in iv['operations']:
 assert current.count(op['old'])==1 and pin(op['old'].encode())==op['old_pin'] and pin(op['new'].encode())==op['new_pin'];current=current.replace(op['old'],op['new'])
assert current==iv['current_text'] and pin(current.encode())==iv['current_source']
back=current
for op in reversed(iv['operations']):assert back.count(op['new'])==1;back=back.replace(op['new'],op['old'])
assert back==old and len(iv['operations'])==5
oldapi=read(P/'AUTHOR_API.json');old_own={(x['module'],x['qualified_name']):x for x in oldapi['own']}
for x in api['own']:assert x['type']==old_own[(x['module'],x['qualified_name'])]['type']
subjects=h['sources'];mods=[x['module'] for x in subjects]
assert [x['pin']['git_blob'] for x in subjects]==['76aa0933e96d32dfc685237e9c9f66f1d7134c4b','e6f114a7aa7538ff487ebdf252d93256ad3216ef']
pr0=read(P/'PROJECTION.json');g=pr0['complete_import_map'];imp=read(P/'IMPORTS.json');rows=imp['installed']
assert len(rows)==54 and len(pr0['dependency_order'])==56 and cfg0['scope']=={'subjects':2,'original_imports':54,'total_modules':56,'prints':16,'old_source_compiles':0,'original_endpoint_requests':0}
for i,x in enumerate(subjects):
 source=(A/x['path']).read_bytes();assert pin(source)==x['pin']==texts[x['module']]['pin']
 assert re.findall(r'^import (\S+)',source.decode(),re.M)==x['imports']==g[x['module']]
 assert x['prints']==cfg0['sources'][i]['prints']==[r['selector'] for r in api['prints'] if r['module']==x['module']]
 if i==1:assert source==Path(cfg0['sources'][i]['source_file']).read_bytes()
 for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
for row in rows:assert pin(Path(row['path']).read_bytes())==row['object'] and Path(row['path']).stat().st_mode&0o222==0
assert shutil.disk_usage(R).free>=256*1024*1024+sum(x['object']['bytes'] for x in rows)
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-return-three-strong-repair-v1'
cfg['authorization']={'text':'Root standing authorization permits the exact five-declaration repair after complete314 source/interface checks. Only the failed Algebra source changes; the blocked Actual receives its sole first invocation. All54 accepted imports and original failure remain exact.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_inverse':h['inverse'],'source_scope':pin((A/'NATIVE_SCOPE.json').read_bytes()),'source_comparison':h['comparison'],'prior_original':pin((P/'local_return_three_strong_attempt01/RESULT.json').read_bytes()),'prior_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'scope':cfg['scope']}
cfg['sources']=[{'module':x['module'],'source_file':str(A/x['path']),'pin':x['pin'],'prints':x['prints'],'prior_status':['OBSERVED_FAILURE_SOURCE_REPAIRED_FIRST_CHANGED_INVOCATION','BLOCKED_NOT_PREVIOUSLY_INVOKED'][i],'depends_on_subjects':[d for d in x['imports'] if d in mods]} for i,x in enumerate(subjects)]
assert cfg['limits']==cfg0['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
oldrunner=(P/'run_local_return_three_strong_once.py').read_text();new=oldrunner
ed=[('actual_continuation/return_three_strong"','actual_continuation/return_three_strong_repair"'),('local_return_three_strong_attempt01','local_return_three_strong_repair_attempt01'),('p196-local-return-three-strong-','p196-local-return-three-strong-repair-'),('UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING','OBSERVED_FAILURE_SOURCE_REPAIR_AND_BLOCKED_FIRST_ACTUAL')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==oldrunner
B.mkdir();dump(B/'CONFIG.json',cfg)
for f in ['PROJECTION.json','IMPORTS.json','AGENTS_CURRENT.md']:write(B/f,(P/f).read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','INVERSE.json','COMPARISON.json','NATIVE_SCOPE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(oldrunner.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_return_three_strong_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
