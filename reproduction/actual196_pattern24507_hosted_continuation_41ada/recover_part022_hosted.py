#!/usr/bin/env python3
"""One hosted same-object Part022 replay with the exact preserved runtime and imports."""
from pathlib import Path
import contextlib,fcntl,hashlib,importlib.util,json,os,resource,shutil,sys,threading,time
if not __debug__:raise RuntimeError('Python optimization forbidden')
if os.environ.get('GITHUB_ACTIONS')!='true':raise RuntimeError('This one continuation is restricted to the reviewed hosted environment')
R=Path('/workspace/scratch/41adaf5a294f');D=R/'post_v13_defect_delta';P=R/'post_v13_environment_delta/pattern24507_instances';T=R/'toolchains/lean-4.19.0-linux';ST=Path('/tmp/p196_41ada_pattern24507_instances')
NAME='Pattern24507Instances.Part022';MODULE='P196.FoldedDFAMonitor.Native22Refutation.'+NAME
F=D/'transport_kernel_verification'/NAME/'attempt_0001/receipt.json';C=D/'pattern24507_instances_part022_verification/attempt_0001/receipt.json'
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def req(x,msg):
 if not x:raise RuntimeError(msg)
req(sha(F)=='4dc69166698c196a5f1072f6bf0754775328aad8b1493b4ac774c9235c241fc3','failed receipt changed')
req(sha(C)=='db2dcb68f29bd337d77a2451c5e3d70226798a139e62960d3c4556a3b5d3e464','compile receipt changed')
req(sha(D/'run_first_transport_replay.py')=='623ee63fdbbd34b4ccf09038344bdfe8c06d96fadda71d2156e14ecd3570a359','helper changed')
req(sha(T/'src/lean/Lean/Util/Path.lean')=='3f966381e64955d24eba508ccbfe7d931aaba0ce990948f8b447eb47b38a4c98','SDK source changed')
f=json.loads(F.read_text());c=json.loads(C.read_text());req(f['status']=='INCOMPLETE_OR_FAILED' and len(f['steps'])==1 and f['steps'][0]['returncode']==-9,'only known unfinished replay authorized');req(c['status']=='COMPILER_SUCCESS' and c['returncode']==0,'original compilation required')
spec=importlib.util.spec_from_file_location('H',D/'run_first_transport_replay.py');H=importlib.util.module_from_spec(spec);spec.loader.exec_module(H)
req(H.closure(MODULE)==f['before'],'whole input closure changed')
req(sha(H.C)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','checker changed');req(sha(T/'bin/lean')=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','compiler changed')
req(sha(C.parent/'compiler.log')==c['compiler_log_sha256'],'compile log changed');req(sha(F.parent/'official_kernel_replay.log')==f['steps'][0]['log_sha256'],'failed log changed')
lock=(P/'queue.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
hist=ST/'transport_kernel_verification'/NAME
old=hist/'attempt_0001'
if not old.exists():
 old.mkdir(parents=True)
 for source in sorted(F.parent.iterdir()):
  req(source.is_file(),'unexpected prior history entry')
  shutil.copyfile(source,old/source.name)
for source in sorted(F.parent.iterdir()):req(source.is_file() and sha(source)==sha(old/source.name),'preserved first-attempt bytes changed')
req(sha(hist/'attempt_0001/receipt.json')==sha(F),'primary history changed');req(not (hist/'attempt_0002').exists() and not (F.parent.parent/'attempt_0002').exists(),'recovery already attempted')
ctx=ST/'part022_runtime_context_recovery';ctx.mkdir(exist_ok=False)
context={'schema':'p196-hosted-same-object-runtime-context-recovery-v1','status':'RUNNING','module':MODULE,'source_recompile':False,'old_completed_replays':0,'previous_failed_receipt_sha256':sha(F),'successful_compile_receipt_sha256':sha(C),'runner_sha256':sha(Path(__file__)),'official_helper_sha256':sha(D/'run_first_transport_replay.py'),'explicit_LEAN_SYSROOT':str(T),'sdk_lookup_source_sha256':sha(T/'src/lean/Lean/Util/Path.lean'),'change':'Restored byte-identical runtime and input objects on the reviewed hosted runner; explicit verified SDK root is retained. No source compilation or completed gate is repeated.','kill_cause':'UNDETERMINED','address_space_limit_bytes':8*1024**3,'timeout_per_stage':1200,'started_unix':time.time()}
(ctx/'context.json').write_text(json.dumps(context,indent=2)+'\n')
stop=threading.Event();parent=os.getpid();ticks=os.sysconf('SC_CLK_TCK')
def telemetry():
 with (ctx/'telemetry.jsonl').open('w')as out:
  while not stop.is_set():
   row={'time':time.time(),'children':[]}
   try:
    ids=Path('/proc/self/task/'+str(parent)+'/children').read_text().split()
    for pid in ids:
     try:
      p=Path('/proc')/pid;s=(p/'stat').read_text().split();status=(p/'status').read_text().splitlines();io=(p/'io').read_text().splitlines()
      row['children'].append({'pid':int(pid),'command':(p/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace'),'state':s[2],'user_seconds':int(s[13])/ticks,'system_seconds':int(s[14])/ticks,'memory':[x for x in status if x.startswith(('VmSize:','VmRSS:','RssAnon:','RssFile:','VmSwap:'))],'io':io})
     except OSError:pass
    row['mem_available']=[x for x in Path('/proc/meminfo').read_text().splitlines()if x.startswith('MemAvailable:')]
    for file in ['memory.events','memory.current','memory.max']:
     p=Path('/sys/fs/cgroup')/file
     if p.exists():row[file]=p.read_text()
   except OSError as e:row['observation_error']=str(e)
   out.write(json.dumps(row)+'\n');out.flush();stop.wait(1)
thread=threading.Thread(target=telemetry,daemon=True);thread.start()
os.environ['LEAN_SYSROOT']=str(T)
H.TARGETS[NAME]=('Pattern24507Instances.Part022',['bindings_checked','local_claims'],c['source_sha256'],c['object_sha256']);H.D=ST;sys.argv=[str(D/'run_first_transport_replay.py'),NAME]
error=None
try:
 with (ctx/'driver.log').open('w')as log,contextlib.redirect_stdout(log):H.main()
except BaseException as e:error=repr(e)
finally:
 stop.set();thread.join();u=resource.getrusage(resource.RUSAGE_CHILDREN);context.update(ended_unix=time.time(),child_user_seconds=u.ru_utime,child_system_seconds=u.ru_stime,child_max_rss_kib=u.ru_maxrss,error=error)
rp=hist/'attempt_0002/receipt.json'
if rp.exists():
 r=json.loads(rp.read_text());context.update(status=r['status'],new_official_receipt_sha256=sha(rp),stages=r.get('steps',[]))
else:context['status']='NO_COMPLETION_RECEIPT'
context['telemetry_sha256']=sha(ctx/'telemetry.jsonl');context['closure_after_matches_original']=H.closure(MODULE)==f['before'];req(context['closure_after_matches_original'],'post-recovery inputs changed')
(ctx/'context.json').write_text(json.dumps(context,indent=2)+'\n')
def mirror(src,dst):
 for p in src.rglob('*'):
  if not p.is_file():continue
  q=dst/p.relative_to(src);q.parent.mkdir(parents=True,exist_ok=True)
  if q.exists():req(sha(q)==sha(p),'history drift');continue
  temp=q.with_name(q.name+'.copy_pending');temp.write_bytes(p.read_bytes());req(sha(temp)==sha(p),'mirror mismatch');os.replace(temp,q)
try:
 if (hist/'attempt_0002').exists():mirror(hist/'attempt_0002',F.parent.parent/'attempt_0002')
 mirror(ctx,P/'part022_runtime_context_recovery')
except OSError as e:
 if e.errno!=28:raise
 print('ENOSPC: exact recovery evidence retained at '+str(ctx))
print(json.dumps(context))
req(context['status']=='PASS' and not error,'same-object recovery did not pass')
