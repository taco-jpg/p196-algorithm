import argparse,hashlib,importlib.util,json,os,pathlib,sys
R=pathlib.Path('/workspace/scratch/ab208c869d0b')
p=argparse.ArgumentParser();p.add_argument('--activation',required=True);p.add_argument('--activation-sha256',required=True);p.add_argument('--execute-local',action='store_true',required=True);v=p.parse_args()
activation_path=pathlib.Path(v.activation);ab=activation_path.read_bytes();assert hashlib.sha256(ab).hexdigest()==v.activation_sha256
a=json.loads(ab);activation_blob=hashlib.sha1(b'blob '+str(len(ab)).encode()+b'\0'+ab).hexdigest();assert a['scope']['max_native']==3 and a['scope']['new_modules']==1 and a['scope']['old_native']==0
helper=pathlib.Path(a['stage_helper']);assert hashlib.sha256(helper.read_bytes()).hexdigest()==a['stage_helper_sha256']
sp=importlib.util.spec_from_file_location('unchanged_bound_original_helper',helper);h=importlib.util.module_from_spec(sp);sp.loader.exec_module(h);assert h.NATIVE_PROCESSES==0 and h.LIMITS==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)
output=pathlib.Path(a['output']);assert not output.exists();(output/'evidence').mkdir(parents=True);work=output/'work';reuse={}
for d in a['dependencies']:
 old=pathlib.Path(d['original_local_path']);assert old.stat().st_size==d['bytes'] and h.digest(old)==d['sha256'];new=work/d['path'];h.install(new,old.read_bytes());assert h.digest(new)==d['sha256'];reuse[d['path']]=dict(source=str(old),destination=str(new),bytes=d['bytes'],sha256=d['sha256'])
assert sum(k.endswith('.olean') for k in reuse)==a['scope']['old_modules']
source=work/(a['module'].replace('.','/')+'.lean');obj=source.with_suffix('.olean');audit=output/'ImportedAudit.lean'
for key,dest in [('source',source),('audit',audit),('endpoints',output/'ENDPOINTS.json')]:
 src=pathlib.Path(a[key]['local_path']);assert src.stat().st_size==a[key]['bytes'] and h.digest(src)==a[key]['sha256'];h.install(dest,src.read_bytes())
h.install(output/'ACTIVATION.json',ab);h.save(output/'evidence/dependency-reuse.json',dict(old_native=0,files=reuse,scope=a['dependency_status']))
args=argparse.Namespace(output=output,compiler=pathlib.Path(a['compiler']),checker=pathlib.Path(a['checker']),runtime_receipt=pathlib.Path(a['runtime_receipt']))
control_path=pathlib.Path(a['runtime_control']);control=json.loads(control_path.read_bytes());h.validate_runtime(args,control)
snapshots={str(x):h.digest(x) for x in [source,audit,activation_path,output/'ACTIVATION.json',output/'ENDPOINTS.json',output/'evidence/dependency-reuse.json',helper,control_path,args.compiler,args.checker,args.runtime_receipt,args.runtime_receipt.parent/'runtime_manifest.json',pathlib.Path(__file__)]}
for x in reuse.values():snapshots[x['destination']]=x['sha256']
env=dict(os.environ,PATH=str(args.compiler.parent)+os.pathsep+os.environ.get('PATH',''),LEAN_PATH=str(work),LEAN_NUM_THREADS='1');os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
stages=[('compile',[str(args.compiler),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(args.checker),a['module']]),('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)])];error=None;axioms=None
try:
 for stage,command in stages:h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)
 names=a['endpoint_names'];assert len(names)==a['scope']['full_endpoints'];axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),names)
except Exception as e:error=repr(e)
h.check_snapshots(snapshots);h.validate_runtime(args,control)
records=[json.loads((output/'evidence'/(stage+'.json')).read_bytes()) for stage,_ in stages if (output/'evidence'/(stage+'.json')).exists()]
result=dict(schema='p196-root-bound-local-original-v1',status='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' if error is None else 'FAILED',source_commit=a['source_commit'],module=a['module'],activation_blob=activation_blob,source_sha256=h.digest(source),audit_sha256=h.digest(audit),old_native=0,native_processes=h.NATIVE_PROCESSES,stages=records,axioms=axioms,error=error,github_run=None,full_endpoints=a['scope']['full_endpoints'],acceptance_credit=0)
h.save(output/'RESULT.json',result);print(json.dumps(result))
if error:
 for stage,_ in stages:
  q=output/'evidence'/(stage+'.log')
  if q.exists():print(q.read_text()[-16000:])
 sys.exit(1)
