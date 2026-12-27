from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time,traceback
W=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling/next32_after_native7_v1')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,value):
 tmp=p.with_name(p.name+'.tmp')
 with tmp.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 tmp.replace(p)
if not __debug__:raise RuntimeError('Optimized Python is not permitted')
selection=W/'SELECTION.json'
assert sha(selection)=='213f38b4e237015646f16eea6e47b1b43f2d20c6d44d7b5c90870963c1182a36'
s=json.loads(selection.read_text());argv=s['argv']
assert not (W/'sources').exists()
marker=W/'INVOCATION_STARTED.json'
with marker.open('x') as f:json.dump({'status':'SOURCE_GENERATOR_STARTED','argv':argv,'selection_sha256':sha(selection),'generator_sha256':s['generator']['sha256'],'invocations':1,'proof_or_predicate_calls':0},f,indent=2);f.write('\n')
for key in ['generator','prior_manifest','data_source','production_source']:assert sha(s[key]['path'])==s[key]['sha256']
def limits():
 os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
 resource.setrlimit(resource.RLIMIT_CPU,(60,60))
env=dict(os.environ);env.pop('PYTHONOPTIMIZE',None);env['PYTHONDONTWRITEBYTECODE']='1'
record={'schema':'d2-source-generation-invocation-v1','status':'RUNNING','argv':argv,'cwd':str(W),'generator_sha256':s['generator']['sha256'],'selection_sha256':sha(selection),'invocations':1,'limits':{'cpu_affinity_count':1,'address_space_bytes':536870912,'cpu_seconds':60,'wall_seconds':60},'compiler_invoked':False,'checker_invoked':False,'predicate_evaluated':False,'intake_invoked':False,'graph_or_SCC_query':False,'API_called':False}
start=time.monotonic()
try:
 with (W/'generator.stdout').open('xb') as out,(W/'generator.stderr').open('xb') as err:
  completed=subprocess.run(argv,cwd=W,env=env,stdin=subprocess.DEVNULL,stdout=out,stderr=err,preexec_fn=limits,timeout=60,check=False)
 record['exit_code']=completed.returncode
 if completed.returncode!=0:raise RuntimeError('Source generator failed; preserve original attempt')
 for key in ['generator','prior_manifest','data_source','production_source']:assert sha(s[key]['path'])==s[key]['sha256']
 m=W/'sources/manifest.json';raw=json.loads((W/'generator.stdout').read_text())
 assert raw['status']=='SOURCE_READY_NOT_RUN' and raw['blocks']==32 and raw['manifest_sha256']==sha(m)
 record.update(status='SOURCE_GENERATOR_PASS_LEAN_NOT_RUN',manifest_sha256=sha(m),manifest_bytes=m.stat().st_size)
except BaseException as error:
 record.update(status='SOURCE_GENERATION_FAILED_PRESERVED',error=repr(error),traceback=traceback.format_exc())
 raise
finally:
 record['seconds']=time.monotonic()-start
 for name in ['generator.stdout','generator.stderr']:
  p=W/name
  if p.exists():record[name]={'sha256':sha(p),'bytes':p.stat().st_size}
 save(W/'INVOCATION.json',record)
print(json.dumps(record,sort_keys=True))
