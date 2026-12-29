from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time,shutil
BASE=Path('/workspace/scratch/2fda1e9ac317/cap-fourteen-descent001')
PARENT=Path('/workspace/scratch/2fda1e9ac317/native-joint-return/lib')
PLAN=json.loads(Path('/workspace/scratch/2fda1e9ac317/native-eighteen/gate-plan-008.json').read_text())
CHAIN=BASE/sys.argv[1]
MODULES=sys.argv[2:]
LIMIT=PLAN['strict_limits'];CPU=min(os.sched_getaffinity(0))
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(LIMIT['address_space_bytes'],LIMIT['address_space_bytes']))
 resource.setrlimit(resource.RLIMIT_CPU,(LIMIT['cpu_seconds'],LIMIT['cpu_seconds']))
 os.sched_setaffinity(0,{CPU})
assert not CHAIN.exists() and sys.argv[1].startswith('chain')
assert hashlib.sha256(Path(PLAN['compiler']['path']).read_bytes()).hexdigest()==PLAN['compiler']['sha256']
CHAIN.mkdir();summary=[]
for index,module in enumerate(MODULES):
 rel=Path(*module.split('.'))
 source=BASE/'sources'/rel.with_suffix('.lean');sb=source.read_bytes()
 outdir=CHAIN/str(index).zfill(2);outdir.mkdir()
 (outdir/'source.lean').write_bytes(sb)
 out=outdir/(rel.name+'.olean');log=outdir/'strict-build.log'
 before={str(p):pin(p.read_bytes()) for p in (BASE/'lib').rglob('*.olean')}
 cmd=[PLAN['compiler']['path'],'-j1','-DwarningAsError=true','-o',str(out),str(source)]
 env=dict(os.environ,LEAN_PATH=str(BASE/'lib'),LEAN_NUM_THREADS='1');env.pop('LEAN_SYSROOT',None)
 start=time.monotonic();timeout=False
 with log.open('xb') as f:
  proc=subprocess.Popen(cmd,cwd=BASE/'sources',env=env,stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
  try:code=proc.wait(timeout=LIMIT['wall_seconds'])
  except subprocess.TimeoutExpired:
   timeout=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
 assert source.read_bytes()==sb
 assert all(pin(Path(p).read_bytes())==v for p,v in before.items())
 result={'schema':'p196.cap.outer-descent.bounded-strict-stage.v1','module':module,'source':pin(sb),'command':cmd,'compiler':PLAN['compiler'],'limits':LIMIT,'cpu_affinity':[CPU],'LEAN_PATH':env['LEAN_PATH'],'exit_code':code,'wall_timeout':timeout,'elapsed_seconds':time.monotonic()-start,'child_maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'unchanged_dependency_count':len(before),'log':pin(log.read_bytes()),'status':'STRICT_PASS_ONLY' if code==0 and not timeout else 'STRICT_FAILED','official_replay_performed':False,'imported_endpoint_audit_performed':False}
 if code==0 and not timeout:
  ob=out.read_bytes();result['object']=pin(ob)
  dest=BASE/'lib'/rel.with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
  if dest.exists():assert dest.read_bytes()==ob
  else:dest.write_bytes(ob);dest.chmod(0o444)
 (outdir/'result.json').write_text(json.dumps(result,indent=2)+'\n')
 summary.append(result);(CHAIN/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
 print(json.dumps(result),flush=True)
 if code!=0 or timeout:sys.exit(1)
