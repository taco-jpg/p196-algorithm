import os,sys,json,time,pathlib,resource,subprocess,hashlib,signal
R=pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
G=pathlib.Path(os.environ['RUNNER_TEMP']).resolve()/'aaec-canonical-pair-evidence'/'changed_gate'
BASE='3f9c7b11fd03445bef34094afc33fdd6512778e1'
TC=pathlib.Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
CHECKER=R/'lean/.lake/lean4checker/.lake/build/bin/lean4checker'
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
G.mkdir(parents=True,exist_ok=False)
M=json.loads((R/'reports/research/AAECCanonicalPairGate/manifest.json').read_bytes())
assert M['base_commit']==BASE and M['parent_commit']=='2ba0dbe9af1dff9287751545a1077bb35bdbd578'
assert subprocess.check_output(['git','rev-parse','HEAD^'],cwd=R,text=True).strip()==M['parent_commit']
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R,text=True).strip()==os.environ['GITHUB_SHA']
assert json.loads((G.parent/'METADATA_RECEIPT.json').read_bytes())['status']=='PASS'
CAT=json.loads((G.parent/'GENERATED_CATALOG.json').read_bytes())
for p,row in CAT['files'].items(): assert H(R/p)==row['sha256'],p
assert H(TC/'bin/lean')=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert H(CHECKER)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
paths=subprocess.check_output(['git','diff','--name-only',BASE],cwd=R,text=True).splitlines()+subprocess.check_output(['git','ls-files','--others','--exclude-standard'],cwd=R,text=True).splitlines()
paths=sorted(set(p for p in paths if p.startswith('lean/') and (p.endswith('.lean') or p.endswith('.json'))))
for p in ['tools/verify.py','tools/lean_source.py','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain','lean/registry.json']:
 paths.append(p)
paths=sorted(set(paths)|set(M['source_intake_files'])|set(M['protected_source_pins'])|set(CAT['files']))
for p,h in M['protected_source_pins'].items(): assert H(R/p)==h,p
before={p:H(R/p) for p in paths}
(G/'input_hashes.json').write_text(json.dumps(before,indent=2,sort_keys=True)+'\n')
cmd=['python3','tools/verify.py','--changed',BASE,'--report-json',str(G/'verification_report.json')]
env=dict(os.environ);env.update(PATH=str(TC/'bin')+os.pathsep+env.get('PATH',''),LEAN_SYSROOT=str(TC),LEAN_NUM_THREADS='1',LEAN4CHECKER=str(CHECKER),KERNEL_REPLAY_JOBS='1',KERNEL_REPLAY_BATCH_SIZE='1',KERNEL_REPLAY_BUDGET_MIN='240')
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3));resource.setrlimit(resource.RLIMIT_CPU,(1200,1200));resource.setrlimit(resource.RLIMIT_CORE,(0,0));os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
def write(name,x):(G/name).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
start=time.monotonic();trigger=None;seen={};child=None
write('START.json',{'command':cmd,'cwd':str(R),'base':BASE,'lean_sha256':H(TC/'bin/lean'),'checker_sha256':H(CHECKER),'resource_policy':{'per_process_address_space_bytes':8*1024**3,'per_process_cpu_seconds':1200,'per_lean_file_wall_seconds':1200,'affinity_count':1,'checker_batch_size':1},'cache_matched_key':os.environ.get('AAEC_CACHE_MATCHED_KEY',''),'reused_invented_lake_traces':False,'reused_invented_replay_ledger':False,'status':'RUNNING'})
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
   if now-start>295*60:trigger={'reason':'BOUNDED_HOSTED_GATE_WALL_LIMIT'}
   if trigger:
    os.killpg(child.pid,signal.SIGTERM)
    try:child.wait(timeout=5)
    except subprocess.TimeoutExpired:os.killpg(child.pid,signal.SIGKILL);child.wait()
    break
   time.sleep(0.25)
  rc=child.wait()
 after={p:H(R/p) for p in paths};assert before==after
 report=json.loads((G/'verification_report.json').read_bytes()) if (G/'verification_report.json').exists() else {}
 accepted=(rc==0 and trigger is None and report.get('status')=='passed' and report.get('mode')=='changed' and not report.get('errors') and all(report.get('phases',{}).get(p,{}).get('status')=='passed' for p in ('rules','build','kernel_replay','axioms')) and report.get('phases',{}).get('kernel_replay',{}).get('incomplete_count')==0 and sorted(report.get('requested_build_modules',[]))==M['expected_build_modules'] and report.get('requested_audit_projects')==['UniformCapPairConstraints'] and report.get('phases',{}).get('axioms',{}).get('endpoint_entries_checked')==15)
 write('receipt.json',{'status':'PASS' if accepted else 'FAILED_OR_INCOMPLETE','native_returncode':rc,'wall_seconds':time.monotonic()-start,'watchdog_trigger':trigger,'source_inputs_unchanged':True,'observed_processes':list(seen.values()),'stdout_sha256':H(G/'stdout.log'),'stderr_sha256':H(G/'stderr.log'),'verification_report_sha256':H(G/'verification_report.json') if (G/'verification_report.json').exists() else None,'canonical_changed_only':True,'no_full_repository_claim':True})
 print(json.dumps({'receipt':str(G/'receipt.json'),'native_returncode':rc,'watchdog_trigger':trigger}),flush=True)
except BaseException as e:
 if child and child.poll() is None:
  os.killpg(child.pid,signal.SIGTERM)
  try:child.wait(timeout=5)
  except subprocess.TimeoutExpired:os.killpg(child.pid,signal.SIGKILL);child.wait()
 write('CONTROLLER_FAILURE.json',{'error':str(e),'observed_native_returncode':child.poll() if child else None,'wall_seconds':time.monotonic()-start})
 raise

sys.exit(0 if accepted else (rc if 0 < rc < 126 else 1))
