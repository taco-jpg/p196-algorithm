import argparse,hashlib,importlib.util,json,os,pathlib,sys
def digest(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def bound(d):
 p=pathlib.Path(d['local_path']);b=p.read_bytes();assert len(b)==d['bytes'] and digest(p)==d['sha256'] and blob(b)==d['git_blob'];return p
p=argparse.ArgumentParser();p.add_argument('--activation',required=True);p.add_argument('--activation-sha256',required=True);p.add_argument('--execute-local',action='store_true',required=True);v=p.parse_args()
activation=pathlib.Path(v.activation);ab=activation.read_bytes();assert hashlib.sha256(ab).hexdigest()==v.activation_sha256;a=json.loads(ab)
assert a['schema']=='p196-same-object-audit-proof-repair-activation-v1' and digest(__file__)==a['driver_sha256']
assert a['scope']==dict(new_native=1,new_compilations=0,new_replays=0,old_native=0,unchanged_complete_statement=True,audit_proof_only_repair=True)
old_result_path=bound(a['original_result']);old_result=json.loads(old_result_path.read_bytes());old_activation=bound(a['original_activation']);old=json.loads(old_activation.read_bytes())
assert old_result['status']=='FAILED' and old_result['module']==old['module']==a['module'] and old_result['activation_blob']==blob(old_activation.read_bytes())
ss=old_result['stages'];assert len(ss)==3 and [x['stage'] for x in ss]==['compile','replay','audit']
assert all(x['status']=='PASS' and x['exit_code']==0 for x in ss[:2]) and ss[2]['status']=='TIMEOUT' and ss[2]['exit_code']==124
source=bound(a['source']);obj=bound(a['object']);original_audit=bound(a['original_audit']);repaired_audit=bound(a['audit']);repair_path=bound(a['repair']);prior_continuation_path=bound(a['prior_failed_continuation']);metadata=bound(a['endpoints']);reuse_path=bound(a['original_dependency_reuse']);work=pathlib.Path(old['output'])/'work'
assert source==work/(a['module'].replace('.','/')+'.lean') and obj==source.with_suffix('.olean')
assert digest(source)==old_result['source_sha256']==old['source']['sha256'] and digest(original_audit)==old_result['audit_sha256']==old['audit']['sha256'] and digest(metadata)==old['endpoints']['sha256']
assert all(x['object_sha256']==digest(obj) and x['object_bytes']==obj.stat().st_size and x['source_sha256']==digest(source) and x['audit_source_sha256']==digest(original_audit) for x in ss) and ss[1]['input_object_sha256']==digest(obj)
repair=json.loads(repair_path.read_bytes());prior_continuation=json.loads(prior_continuation_path.read_bytes())
assert repair['schema']=='p196-full32-audit-proof-only-normalization-v1' and repair['module']==a['module'] and repair['statement_changes']==repair['source_changes']==repair['object_changes']==0
assert repair['full_endpoint_count']==old['scope']['full_endpoints']==1 and repair['argument_count']==32 and repair['whole_inverse_exact'] is True
old_text=original_audit.read_text();new_text=repaired_audit.read_text();old_head,old_tail=old_text.rsplit(' := by\n',1);new_head,new_tail=new_text.rsplit(' := by\n',1)
old_proof,old_suffix=old_tail.split('\n#print axioms ',1);new_proof,new_suffix=new_tail.split('\n#print axioms ',1)
assert old_head==new_head and old_suffix==new_suffix and old_proof==repair['original_proof'] and new_proof==repair['repaired_proof']
assert new_text.replace(new_proof,old_proof,1)==old_text
assert hashlib.sha256(old_text.encode()).hexdigest()==repair['original_audit']['sha256'] and hashlib.sha256(new_text.encode()).hexdigest()==repair['repaired_audit']['sha256']
assert hashlib.sha256(old_head.encode()).hexdigest()==repair['unchanged_complete_statement']['sha256'] and hashlib.sha256(old_suffix.encode()).hexdigest()==repair['unchanged_axioms_suffix']['sha256']
assert old_proof.startswith('  exact ') and new_proof=='  simpa only [\n    '+',\n    '.join(repair['definition_names'])+'] using\n    ('+old_proof.removeprefix('  exact ').strip()+')\n'
assert len(repair['definition_names'])==60 and [x['qualified'] for x in repair['definition_sources']]==repair['definition_names']
for d in repair['definition_sources']:
 q=pathlib.Path(d['source_local_path']);b=q.read_bytes();assert digest(q)==d['source']['sha256'] and len(b)==d['source']['bytes'] and blob(b)==d['source']['git_blob']
assert prior_continuation['status']=='FAILED' and prior_continuation['module']==a['module'] and prior_continuation['source_sha256']==digest(source) and prior_continuation['object_sha256']==digest(obj) and prior_continuation['audit_sha256']==digest(original_audit)
assert prior_continuation['stages'][:2]==ss[:2] and prior_continuation['prior_failed_audit']==ss[2] and prior_continuation['new_native_processes']==1 and prior_continuation['new_compilations']==prior_continuation['new_replays']==prior_continuation['old_native']==0
assert prior_continuation['stages'][-1]['stage']=='audit' and prior_continuation['stages'][-1]['status']=='FAIL' and prior_continuation['stages'][-1]['exit_code']==-9
prior_audit_json=prior_continuation_path.parent/'evidence/audit.json';prior_audit_log=prior_continuation_path.parent/'evidence/audit.log'
assert json.loads(prior_audit_json.read_bytes())==prior_continuation['stages'][-1] and digest(prior_audit_log)==prior_continuation['stages'][-1]['log_sha256']
helper=pathlib.Path(old['stage_helper']);assert digest(helper)==old['stage_helper_sha256'];spec=importlib.util.spec_from_file_location('unchanged_audit_stage_helper',helper);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
assert h.NATIVE_PROCESSES==0 and h.LIMITS==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)
out=pathlib.Path(a['output']);assert not out.exists();(out/'evidence').mkdir(parents=True);audit=out/'ImportedAudit.lean'
for target,src in [(audit,repaired_audit),(out/'ENDPOINTS.json',metadata),(out/'ACTIVATION.json',activation),(out/'ORIGINAL_RESULT.json',old_result_path),(out/'evidence/dependency-reuse.json',reuse_path)]:h.install(target,src.read_bytes())
reuse=json.loads(reuse_path.read_bytes());assert reuse['old_native']==0
args=argparse.Namespace(output=out,compiler=pathlib.Path(old['compiler']),checker=pathlib.Path(old['checker']),runtime_receipt=pathlib.Path(old['runtime_receipt']));control_path=bound(a['runtime_control']);assert control_path==pathlib.Path(old['runtime_control']);control=json.loads(control_path.read_bytes());h.validate_runtime(args,control)
fixed=[source,obj,original_audit,repaired_audit,repair_path,prior_continuation_path,prior_audit_json,prior_audit_log,metadata,reuse_path,old_result_path,old_activation,activation,out/'ACTIVATION.json',audit,out/'ENDPOINTS.json',out/'ORIGINAL_RESULT.json',out/'evidence/dependency-reuse.json',helper,control_path,args.compiler,args.checker,args.runtime_receipt,args.runtime_receipt.parent/'runtime_manifest.json',pathlib.Path(__file__)]
snapshots={str(x):digest(x) for x in fixed}
for stage,record in zip(['compile','replay','audit'],ss):
 assert record['dependency_reuse_sha256']==digest(reuse_path)
 for ext in ['json','log']:
  q=old_result_path.parent/'evidence'/(stage+'.'+ext);assert q.is_file()
  if ext=='json':assert json.loads(q.read_bytes())==record
  else:assert digest(q)==record['log_sha256']
  snapshots[str(q)]=digest(q)
for f in reuse['files'].values():
 q=pathlib.Path(f['destination']);assert q.stat().st_size==f['bytes'] and digest(q)==f['sha256'];snapshots[str(q)]=f['sha256']
cpu=a['cpu'];assert cpu in os.sched_getaffinity(0);os.sched_setaffinity(0,{cpu});assert os.sched_getaffinity(0)=={cpu}
h.save(out/'evidence/placement.json',dict(cpu_affinity=sorted(os.sched_getaffinity(0)),one_cpu=True,limits=h.LIMITS));snapshots[str(out/'evidence/placement.json')]=digest(out/'evidence/placement.json')
env=dict(os.environ,PATH=str(args.compiler.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_PATH=str(work),LEAN_NUM_THREADS='1');error=None;axioms=None
try:
 h.run_stage('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)],work,args,env,source,obj,audit,snapshots)
 axioms=h.parse_axioms((out/'evidence/audit.log').read_text(),old['endpoint_names']);assert len(axioms)==old['scope']['full_endpoints'] and all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in axioms.values())
except Exception as e:error=repr(e)
h.check_snapshots(snapshots);h.validate_runtime(args,control);assert h.NATIVE_PROCESSES==1;audit_record=json.loads((out/'evidence/audit.json').read_bytes())
result=dict(schema='p196-same-object-original-audit-proof-repair-v1',status='PASS_COMPOSED_ORIGINAL_AUDIT_PROOF_REPAIR_PENDING_INDEPENDENT_ADMISSION' if error is None else 'FAILED',module=a['module'],source_commit=old_result['source_commit'],continuation_activation_blob=blob(ab),original_result=a['original_result'],source_sha256=digest(source),audit_sha256=digest(audit),object_sha256=digest(obj),object_bytes=obj.stat().st_size,full_endpoints=old['scope']['full_endpoints'],stages=ss[:2]+[audit_record],prior_failed_audit=ss[2],prior_failed_continuation=a['prior_failed_continuation'],audit_repair=a['repair'],original_prior_native_processes=old_result['native_processes']+prior_continuation['new_native_processes'],new_native_processes=h.NATIVE_PROCESSES,new_compilations=0,new_replays=0,old_native=0,axioms=axioms,error=error,acceptance_credit=0,qualification='The original timeout and later failed audit continuation remain immutable. Successful original compile and official replay are reused. Only the audit proof adds explicit definitional normalization; the entire full32 statement and axiom query are byte-identical. The repaired complete audit executes once against the same object and import closure.')
h.save(out/'RESULT.json',result);print(json.dumps(result))
if error:print((out/'evidence/audit.log').read_text()[-16000:]);sys.exit(1)
