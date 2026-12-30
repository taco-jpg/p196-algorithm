import os,sys,json,time,pathlib,resource,subprocess,hashlib,signal
R=pathlib.Path('/workspace/scratch/aaec22e94ece/canonical-integration-full')
G=pathlib.Path('/workspace/scratch/aaec22e94ece/repo_audit_native_review/canonical_gate/changed01')
BASE='1b4a63f677e337c971b27157ae89c0320ceaf654'
TC=pathlib.Path('/workspace/scratch/aaec22e94ece/lean-4.19.0-linux')
CHECKER=pathlib.Path('/workspace/scratch/aaec22e94ece/lean4checker/.lake/build/bin/lean4checker')
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
G.mkdir(parents=True,exist_ok=False)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==BASE
assert H(TC/'bin/lean')=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert H(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
paths=subprocess.check_output(['git','diff','--name-only',BASE],cwd=R,text=True).splitlines()+subprocess.check_output(['git','ls-files','--others','--exclude-standard'],cwd=R,text=True).splitlines()
paths=sorted(set(p for p in paths if p.startswith('lean/') and (p.endswith('.lean') or p.endswith('.json'))))
for p in ['tools/verify.py','tools/lean_source.py','lean/lakefile.toml','lean/lean-toolchain','lean/registry.json']:
 paths.append(p)
before={p:H(R/p) for p in paths}
(G/'input_hashes.json').write_text(json.dumps(before,indent=2,sort_keys=True)+'\n')
cmd=['python3','tools/verify.py','--changed',BASE,'--report-json',str(G/'verification_report.json')]
env=dict(os.environ);env.update(PATH=str(TC/'bin')+os.pathsep+env.get('PATH',''),LEAN_SYSROOT=str(TC),LEAN_NUM_THREADS='1',LEAN4CHECKER=str(CHECKER),KERNEL_REPLAY_JOBS='1',KERNEL_REPLAY_BATCH_SIZE='1')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200));resource.setrlimit(resource.RLIMIT_CORE,(0,0));os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def write(name,x):(G/name).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
start=time.monotonic();trigger=None;seen={};child=None
write('START.json',{'command':cmd,'cwd':str(R),'base':BASE,'lean_sha256':H(TC/'bin/lean'),'checker_sha256':H(CHECKER),'resource_policy':{'per_process_address_space_bytes':8*1024**3,'per_process_cpu_seconds':1200,'per_lean_file_wall_seconds':1200,'affinity_count':1,'checker_batch_size':1},'reused_invented_lake_traces':False,'reused_invented_replay_ledger':False,'status':'RUNNING'})
try:
 with (G/'stdout.log').open('xb') as out,(G/'stderr.log').open('xb') as err,(G/'process_samples.jsonl').open('x') as samples:
  child=subprocess.Popen(cmd,cwd=R,env=env,stdout=out,stderr=err,preexec_fn=limits,start_new_session=True)
  write('CHILD.json',{'pid':child.pid})
  ticks=os.sysconf('SC_CLK_TCK');last=0
  while child.poll() is None:
   now=time.monotonic();uptime=float(pathlib.Path('/proc/uptime').read_text().split()[0]);active=[]
   for pp in pathlib.Path('/proc').iterdir():
    if not pp.name.isdigit():continue
    try:
     stat=(pp/'stat').read_text();tail=stat[stat.rfind(')')+2:].split();sid=int(tail[3]);comm=stat[stat.find('(')+1:stat.rfind(')')]
     if sid!=child.pid or comm not in ['lean','lean4checker']:continue
     age=uptime-int(tail[19])/ticks;key=(int(pp.name),int(tail[19]));cmdline=(pp/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace');cpu=(int(tail[11])+int(tail[12]))/ticks
     active.append({'pid':key[0],'start_ticks':key[1],'comm':comm,'wall_seconds':age,'cpu_seconds':cpu,'command':cmdline});seen[str(key)]=active[-1]
     if age>1200:trigger={'reason':'PER_LEAN_FILE_WALL_LIMIT','process':active[-1]}
    except (FileNotFoundError,ProcessLookupError,ValueError):pass
   if now-last>=15:
    samples.write(json.dumps({'elapsed_seconds':now-start,'active':active})+'\n');samples.flush();last=now
   if os.statvfs(R).f_bavail*os.statvfs(R).f_frsize<128*1024**2:trigger={'reason':'OWNED_BUILD_DISK_HEADROOM'}
   if trigger:
    os.killpg(child.pid,signal.SIGTERM)
    try:child.wait(timeout=5)
    except subprocess.TimeoutExpired:os.killpg(child.pid,signal.SIGKILL);child.wait()
    break
   time.sleep(0.25)
  rc=child.wait()
 after={p:H(R/p) for p in paths};assert before==after
 write('receipt.json',{'status':'PASS' if rc==0 and trigger is None else 'FAILED_OR_INCOMPLETE','native_returncode':rc,'wall_seconds':time.monotonic()-start,'watchdog_trigger':trigger,'source_inputs_unchanged':True,'observed_processes':list(seen.values()),'stdout_sha256':H(G/'stdout.log'),'stderr_sha256':H(G/'stderr.log'),'verification_report_sha256':H(G/'verification_report.json') if (G/'verification_report.json').exists() else None,'canonical_changed_only':True,'no_full_repository_claim':True})
 print(json.dumps({'receipt':str(G/'receipt.json'),'native_returncode':rc,'watchdog_trigger':trigger}),flush=True)
except BaseException as e:
 if child and child.poll() is None:
  os.killpg(child.pid,signal.SIGTERM)
  try:child.wait(timeout=5)
  except subprocess.TimeoutExpired:os.killpg(child.pid,signal.SIGKILL);child.wait()
 write('CONTROLLER_FAILURE.json',{'error':str(e),'observed_native_returncode':child.poll() if child else None,'wall_seconds':time.monotonic()-start})
 raise
