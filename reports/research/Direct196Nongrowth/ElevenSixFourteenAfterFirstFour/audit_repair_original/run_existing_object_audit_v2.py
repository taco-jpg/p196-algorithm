import argparse,hashlib,importlib.util,json,os,pathlib,sys
p=argparse.ArgumentParser();p.add_argument('--activation',required=True);p.add_argument('--activation-sha256',required=True);p.add_argument('--execute-local',action='store_true',required=True);v=p.parse_args()
ap=pathlib.Path(v.activation);ab=ap.read_bytes();assert hashlib.sha256(ab).hexdigest()==v.activation_sha256;a=json.loads(ab)
assert a['scope']=={'new_audit_stages':1,'source_compilations':0,'object_replays':0,'old_native':0,'full_endpoints':2}
def exact(d):
 p=pathlib.Path(d['local_path']);b=p.read_bytes();assert len(b)==d['bytes'] and hashlib.sha256(b).hexdigest()==d['sha256'];return p
helper=exact(a['stage_helper']);sp=importlib.util.spec_from_file_location('existing_original_audit_helper',helper);h=importlib.util.module_from_spec(sp);sp.loader.exec_module(h);assert h.NATIVE_PROCESSES==0
source=exact(a['source']);obj=exact(a['object']);audit_input=exact(a['audit']);control_path=exact(a['runtime_control']);exact(a['driver'])
for stage in ['compile','replay']:
 record=json.loads(exact(a['original_'+stage]).read_text());assert record['exit_code']==0 and record['object_sha256']==a['object']['sha256'] and record['source_sha256']==a['source']['sha256']
output=pathlib.Path(a['output']);assert not output.exists();(output/'evidence').mkdir(parents=True);work=pathlib.Path(a['existing_work']);assert source.parent.parent.parent==work
audit=output/'ImportedAudit.lean';h.install(audit,audit_input.read_bytes());h.install(output/'ACTIVATION.json',ab)
args=argparse.Namespace(output=output,compiler=pathlib.Path(a['compiler']),checker=pathlib.Path(a['checker']),runtime_receipt=pathlib.Path(a['runtime_receipt']));control=json.loads(control_path.read_text());h.validate_runtime(args,control)
reuse={str(q.relative_to(work)):{'bytes':q.stat().st_size,'sha256':h.digest(q)} for q in work.rglob('*') if q.is_file()}
h.save(output/'evidence/dependency-reuse.json',dict(old_native=0,source_compilations=0,object_replays=0,files=reuse,existing_target_object=a['object']))
snapshots={str(work/q):v['sha256'] for q,v in reuse.items()}
snapshots[str(output/'evidence/dependency-reuse.json')]=h.digest(output/'evidence/dependency-reuse.json')
for q in [ap,output/'ACTIVATION.json',audit,source,obj,helper,control_path,pathlib.Path(__file__),args.compiler,args.checker,args.runtime_receipt,args.runtime_receipt.parent/'runtime_manifest.json']:snapshots[str(q)]=h.digest(q)
for k in ['original_compile','original_replay']:q=pathlib.Path(a[k]['local_path']);snapshots[str(q)]=a[k]['sha256']
env=dict(os.environ,PATH=str(args.compiler.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_PATH=str(work),LEAN_NUM_THREADS='1');os.sched_setaffinity(0,{min(os.sched_getaffinity(0))});error=None;axioms=None
try:
 h.run_stage('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)],work,args,env,source,obj,audit,snapshots)
 axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),a['endpoint_names'])
except Exception as e:error=repr(e)
h.check_snapshots(snapshots);h.validate_runtime(args,control);assert h.NATIVE_PROCESSES==1
result=dict(schema='p196-existing-object-audit-original-v1',status='PASS_EXISTING_OBJECT_CORRECTED_FULL2_AUDIT' if error is None else 'FAILED',module=a['module'],audit_source_owner=a['audit_source_owner'],source=a['source'],object=a['object'],audit=a['audit'],original_compile=a['original_compile'],original_replay=a['original_replay'],activation_sha256=v.activation_sha256,original_audit_failed=a['original_audit_failed'],source_compilations=0,object_replays=0,old_native=0,native_processes=1,stages=[json.loads((output/'evidence/audit.json').read_text())],axioms=axioms,error=error,github_run=None,acceptance_credit=0)
h.save(output/'RESULT.json',result);print(json.dumps(result));sys.exit(1 if error else 0)
