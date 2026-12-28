import hashlib,json,os,pathlib,resource,signal,subprocess,time
root=pathlib.Path(__file__).resolve().parent
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
module='MiddlePredecessorScalarIsolated'
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
def binding(p):
 b=pathlib.Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
assert binding(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
obj=root/(module+'.olean');report_path=root/'LEAN_VERIFICATION.json'
assert not obj.exists() and not report_path.exists()
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
env=dict(os.environ);env['PATH']=str(runtime/'lean4/bin')+os.pathsep+env.get('PATH','');env['LEAN_PATH']=str(root)+os.pathsep+str(runtime/'lean4/lib/lean');env['LD_LIBRARY_PATH']=str(runtime/'lean4/lib/lean')
cpu=min(os.sched_getaffinity(0))
report={'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'limits':limits,'stages':[],'launch_attempts':0,'native_processes_started':0,'historical_suites_rerun':0,'full_original_consumer_compiled':False,'scope':'New isolated replacement proof only; not an original native route or old scalar replay.'}
def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
save()
commands=[('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
for stage,command in commands:
 log_path=root/(stage+'.log');resource_path=root/(stage+'.resource.json')
 assert not log_path.exists() and not resource_path.exists()
 start=time.monotonic();timed_out=False
 with log_path.open('xb') as log,resource_path.open('xb') as rec:
  fd=rec.fileno()
  def setup():
   os.setsid();os.sched_setaffinity(0,{cpu})
   resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
   resource.setrlimit(resource.RLIMIT_CPU,(60,60))
   resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
   measured={'schema':'P196_ISOLATED_COMPONENT_LIMITS_V1','memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))}
   assert measured['memory']==[8589934592,8589934592] and measured['cpu']==[60,60] and measured['stack']==[67108864,67108864] and len(measured['affinity'])==1
   os.write(fd,(json.dumps(measured,sort_keys=True)+'\n').encode());os.fsync(fd)
  report['launch_attempts']+=1;save()
  proc=subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(fd,))
  report['native_processes_started']+=1;save()
  try:rc=proc.wait(timeout=60)
  except subprocess.TimeoutExpired:
   timed_out=True;os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
 row={'stage':stage,'command':command,'cwd':str(root),'returncode':rc,'seconds':time.monotonic()-start,'timed_out':timed_out,'log':log_path.name,'log_sha256':binding(log_path)['sha256'],'resource_receipt':binding(resource_path),'resource_receipt_file':resource_path.name,'child_maxrss_kib_cumulative':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
 assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
 assert binding(lean)==report['runtime']['compiler'] and binding(checker)==report['runtime']['checker']
 if obj.exists():row['object']=binding(obj)
 report['stages'].append(row);save();print(json.dumps(row),flush=True)
 if rc!=0 or timed_out:report['status']='FAILED';save();break
 if stage=='compile':report['object']=binding(obj)
 else:assert binding(obj)==report['object']
else:
 assert (root/'official_replay.log').read_bytes()==b''
 expected=[("compile.log","P196.Research.MiddlePredecessorScalarIsolated.checked_middle_predecessor_scalar"),("imported_audit.log","P196.Research.MiddlePredecessorScalarIsolatedAudit.literal")]
 axioms=set()
 for name,theorem in expected:
  text=(root/name).read_text();prefix="'"+theorem+"' depends on axioms: ["
  assert text.startswith(prefix) and text.endswith(']\n') and text.count('\n')==1 and 'sorryAx' not in text
  current={x.strip() for x in text[len(prefix):-2].split(',') if x.strip()};assert current<={'propext','Classical.choice','Quot.sound'};axioms|=current
 report['axioms']=sorted(axioms);report['status']='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT';save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'native_processes_started':report['native_processes_started']}),flush=True)
