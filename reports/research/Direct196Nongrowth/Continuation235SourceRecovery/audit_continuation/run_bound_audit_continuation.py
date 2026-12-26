import argparse,hashlib,importlib.util,json,os,pathlib,sys
def digest(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def bound(d):
 p=pathlib.Path(d['local_path']);b=p.read_bytes();assert len(b)==d['bytes'] and digest(p)==d['sha256'] and blob(b)==d['git_blob'];return p
p=argparse.ArgumentParser();p.add_argument('--activation',required=True);p.add_argument('--activation-sha256',required=True);p.add_argument('--execute-local',action='store_true',required=True);v=p.parse_args()
activation=pathlib.Path(v.activation);ab=activation.read_bytes();assert hashlib.sha256(ab).hexdigest()==v.activation_sha256;a=json.loads(ab)
assert a['schema']=='p196-same-object-audit-continuation-activation-v1' and digest(__file__)==a['driver_sha256']
assert a['scope']==dict(new_native=1,new_compilations=0,new_replays=0,old_native=0,unchanged_complete_audit=True)
old_result_path=bound(a['original_result']);old_result=json.loads(old_result_path.read_bytes());old_activation=bound(a['original_activation']);old=json.loads(old_activation.read_bytes())
assert old_result['status']=='FAILED' and old_result['module']==old['module']==a['module'] and old_result['activation_blob']==blob(old_activation.read_bytes())
ss=old_result['stages'];assert len(ss)==3 and [x['stage'] for x in ss]==['compile','replay','audit']
assert all(x['status']=='PASS' and x['exit_code']==0 for x in ss[:2]) and ss[2]['status']=='TIMEOUT' and ss[2]['exit_code']==124
source=bound(a['source']);obj=bound(a['object']);original_audit=bound(a['audit']);metadata=bound(a['endpoints']);reuse_path=bound(a['original_dependency_reuse']);work=pathlib.Path(old['output'])/'work'
assert source==work/(a['module'].replace('.','/')+'.lean') and obj==source.with_suffix('.olean')
assert digest(source)==old_result['source_sha256']==old['source']['sha256'] and digest(original_audit)==old_result['audit_sha256']==old['audit']['sha256'] and digest(metadata)==old['endpoints']['sha256']
assert all(x['object_sha256']==digest(obj) and x['object_bytes']==obj.stat().st_size and x['source_sha256']==digest(source) and x['audit_source_sha256']==digest(original_audit) for x in ss) and ss[1]['input_object_sha256']==digest(obj)
helper=pathlib.Path(old['stage_helper']);assert digest(helper)==old['stage_helper_sha256'];spec=importlib.util.spec_from_file_location('unchanged_audit_stage_helper',helper);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
assert h.NATIVE_PROCESSES==0 and h.LIMITS==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)
out=pathlib.Path(a['output']);assert not out.exists();(out/'evidence').mkdir(parents=True);audit=out/'ImportedAudit.lean'
for target,src in [(audit,original_audit),(out/'ENDPOINTS.json',metadata),(out/'ACTIVATION.json',activation),(out/'ORIGINAL_RESULT.json',old_result_path),(out/'evidence/dependency-reuse.json',reuse_path)]:h.install(target,src.read_bytes())
reuse=json.loads(reuse_path.read_bytes());assert reuse['old_native']==0
args=argparse.Namespace(output=out,compiler=pathlib.Path(old['compiler']),checker=pathlib.Path(old['checker']),runtime_receipt=pathlib.Path(old['runtime_receipt']));control_path=bound(a['runtime_control']);assert control_path==pathlib.Path(old['runtime_control']);control=json.loads(control_path.read_bytes());h.validate_runtime(args,control)
fixed=[source,obj,original_audit,metadata,reuse_path,old_result_path,old_activation,activation,out/'ACTIVATION.json',audit,out/'ENDPOINTS.json',out/'ORIGINAL_RESULT.json',out/'evidence/dependency-reuse.json',helper,control_path,args.compiler,args.checker,args.runtime_receipt,args.runtime_receipt.parent/'runtime_manifest.json',pathlib.Path(__file__)]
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
result=dict(schema='p196-same-object-original-audit-continuation-v1',status='PASS_COMPOSED_ORIGINAL_PENDING_INDEPENDENT_ADMISSION' if error is None else 'FAILED',module=a['module'],source_commit=old_result['source_commit'],continuation_activation_blob=blob(ab),original_result=a['original_result'],source_sha256=digest(source),audit_sha256=digest(audit),object_sha256=digest(obj),object_bytes=obj.stat().st_size,full_endpoints=old['scope']['full_endpoints'],stages=ss[:2]+[audit_record],prior_failed_audit=ss[2],original_prior_native_processes=old_result['native_processes'],new_native_processes=h.NATIVE_PROCESSES,new_compilations=0,new_replays=0,old_native=0,axioms=axioms,error=error,acceptance_credit=0,qualification='The original timeout remains immutable. Successful original compile and official replay are reused. The unchanged complete imported audit executes once against the same original object and import closure.')
h.save(out/'RESULT.json',result);print(json.dumps(result))
if error:print((out/'evidence/audit.log').read_text()[-16000:]);sys.exit(1)
