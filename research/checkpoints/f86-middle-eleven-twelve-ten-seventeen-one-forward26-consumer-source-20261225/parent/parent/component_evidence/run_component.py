from pathlib import Path
import hashlib,json,os,re,resource,signal,subprocess,sys,time
BASE=Path(__file__).resolve().parent
R=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
E=Path('/workspace/scratch/p196-manager365-native-recovery/exact38')
FOUNDATION=E/'objects/P196/Foundations/LychrelDigitSums.olean'
EXPECTED_FOUNDATION='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
D=BASE/sys.argv[1];M=sys.argv[2]
DEPS=[BASE/x for x in sys.argv[3:]]
assert D.is_dir() and not (D/'verification.json').exists()
LEAN=R/'lean4/bin/lean';CHECKER=R/'checker/.lake/build/bin/lean4checker'
def fp(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':format(p.stat().st_mode&0o777,'o')}
assert fp(LEAN)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert fp(CHECKER)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert fp(FOUNDATION)['sha256']==EXPECTED_FOUNDATION
assert not (D/(M+'.olean')).exists()
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
affinity={min(os.sched_getaffinity(0))}
def constrain():
 resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
 resource.setrlimit(resource.RLIMIT_CPU,(60,60))
 resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 os.sched_setaffinity(0,affinity)
env=os.environ.copy();env.update({'LEAN_PATH':':'.join(str(p) for p in [D,*DEPS,E/'objects']),'LEAN_SYSROOT':str(R/'lean4'),'NO_COLOR':'1'})
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
commands=[('compile',[str(LEAN),*flags,'-o',M+'.olean',M+'.lean']),('official_replay',[str(CHECKER),M]),('imported_literal_audit',[str(LEAN),*flags,M+'Audit.lean'])]
plan={'module':M,'source':fp(D/(M+'.lean')),'audit':fp(D/(M+'Audit.lean')),'runtime':fp(LEAN),'checker':fp(CHECKER),'foundation':fp(FOUNDATION),'dependency_objects':[fp(p) for d in DEPS for p in d.glob('*.olean')],'environment':{k:env[k] for k in ['LEAN_PATH','LEAN_SYSROOT','NO_COLOR']},'limits':limits,'affinity':list(affinity),'commands':commands,'authorization':'Root requested new split-component diagnostic; no old module compilation or replay target'}
(D/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
records=[];obj=None
for stage,argv in commands:
 if stage!='compile': assert fp(D/(M+'.olean'))==obj
 for d in plan['dependency_objects']: assert fp(Path(d['path']))==d
 assert fp(FOUNDATION)['sha256']==EXPECTED_FOUNDATION
 start=time.monotonic();start_wall=time.time();before=resource.getrusage(resource.RUSAGE_CHILDREN)
 logpath=D/(stage+'.log');timed_out=False
 (D/(stage+'.started.json')).write_text(json.dumps({'stage':stage,'argv':argv,'start_unix':start_wall,'limits':limits},indent=2)+'\n')
 print(json.dumps({'module':M,'stage':stage,'status':'STARTED','wall_limit_seconds':60}),flush=True)
 with logpath.open('xb') as log:
  proc=subprocess.Popen(argv,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=constrain)
  try:proc.wait(timeout=60)
  except subprocess.TimeoutExpired:
   timed_out=True;os.killpg(proc.pid,signal.SIGKILL);proc.wait(timeout=5)
 elapsed=time.monotonic()-start;after=resource.getrusage(resource.RUSAGE_CHILDREN)
 text=logpath.read_text();reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
 axioms=sorted({a.strip() for _,ss in reports for a in ss.split(',') if a.strip()})
 passed=proc.returncode==0 and not timed_out and set(axioms)<={'propext','Classical.choice','Quot.sound'}
 if stage=='compile' and passed:obj=fp(D/(M+'.olean'))
 rec={'stage':stage,'command':argv,'cwd':str(D),'returncode':124 if timed_out else proc.returncode,'raw_returncode':proc.returncode,'timeout':timed_out,'seconds':elapsed,'cpu_seconds':after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,'wall_start_unix':start_wall,'wall_end_unix':time.time(),'log':text,'log_identity':fp(logpath),'axiom_reports':reports,'axioms':axioms,'foundation_sha256_after':fp(FOUNDATION)['sha256'],'same_dependency_objects':all(fp(Path(d['path']))==d for d in plan['dependency_objects']),'object':obj,'same_object_after':obj is not None and fp(D/(M+'.olean'))==obj,'limits':limits,'affinity':list(affinity),'status':'PASS' if passed else 'FAILED'}
 assert rec['foundation_sha256_after']==EXPECTED_FOUNDATION and rec['same_dependency_objects']
 records.append(rec);(D/'verification.json').write_text(json.dumps(records,indent=2)+'\n')
 print(json.dumps({'module':M,'stage':stage,'status':rec['status'],'seconds':elapsed,'returncode':rec['returncode'],'axioms':axioms,'log':text}),flush=True)
 if not passed:break
result={'module':M,'status':'PASS_COMPILE_REPLAY_LITERAL_AUDIT' if len(records)==3 and all(r['status']=='PASS' for r in records) else 'FAILED_STAGE_RETAINED','stage_count':len(records),'elapsed_seconds':sum(r['seconds'] for r in records),'object':obj,'source':plan['source'],'audit':plan['audit'],'limits':limits,'old_proof_targets_executed':0,'records':records}
(D/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
