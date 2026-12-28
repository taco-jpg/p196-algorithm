import hashlib,json,os,pathlib,re,resource,signal,stat,subprocess,time

root=pathlib.Path(__file__).resolve().parent
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root=pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
foundation=foundation_root/'P196/Foundations/LychrelDigitSums.olean'
module='NormalSixteenUpperFourSuccessor'
endpoint='same_u26_nine_one_nine_upper_four_successor'
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
def binding(p):
 b=pathlib.Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def stamp():return {'monotonic_ns':time.monotonic_ns(),'unix_ns':time.time_ns()}
def usage():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return {'user_seconds':r.ru_utime,'system_seconds':r.ru_stime}
assert binding(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
deps=json.loads((root/'INPUT_OBJECT_BINDINGS.json').read_text());initial={p:binding(p) for p in deps}
assert all(initial[p]['sha256']==sha for p,sha in deps.items())
obj=root/(module+'.olean');report_path=root/'LEAN_VERIFICATION.json'
assert not obj.exists() and not report_path.exists()
assert __import__('shutil').disk_usage(root).free>=33554432
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
env=dict(os.environ);env['PATH']=str(runtime/'lean4/bin')+os.pathsep+env.get('PATH','')
env['LEAN_PATH']=os.pathsep.join([str(root),*sorted({str(pathlib.Path(p).parent) for p in deps}),str(foundation_root),'/workspace/scratch/root64-forward-private14-full113/objects',str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH']=str(runtime/'lean4/lib/lean');allowed_affinity=sorted(os.sched_getaffinity(0));cpu=2 if 2 in allowed_affinity else min(allowed_affinity)
report={'schema':2,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'dependency_objects_before':initial,'dependency_count':len(deps),'limits':limits,'stages':[],'launch_attempts':0,'native_processes_started':0,'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'old_stage_reruns':0,'provider_calls':0,'P196':'UNDECIDED','affinity_selection':{'preferred':2,'allowed_before':allowed_affinity,'selected':cpu,'policy':'prefer2_else_minimum','cpus':1},'metrics_contract':{'schema':'NEW_STAGE_PHASES_AND_CHILD_CPU_V1','child_cpu':'RUSAGE_CHILDREN after wait minus immediately before Popen; this wrapper launches stages sequentially and no other children','combined_seconds':'monotonic stage start through post-verification checks','timeout_null':'No timeout detection or cleanup occurred when these timestamps are null.','historical_metrics':'No prior report or UNKNOWN field is changed or backfilled.'}}
delta=json.loads((root/'INSTRUMENTATION_DELTA.json').read_text())
marker_dir=root/'markers'
assert marker_dir.is_dir() and not marker_dir.is_symlink() and not list(marker_dir.iterdir())
assert report['source']==delta['effective_source']
report['effective_source_marker_only']=True
report['instrumentation_delta']=binding(root/'INSTRUMENTATION_DELTA.json')
report['original_uninstrumented_source']=delta['original_source']
report['original_uninstrumented_compile_status']='FAILED_TIMEOUT'
report['original_uninstrumented_compile_repeated']=False
report['prior_pending_commit']=delta['prior_pending_commit']
report['prior_native_processes']=2
report['prior_combined_seconds']=delta['prior_combined_seconds']
report['file_markers']=[]
def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
save()
commands=[('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
for stage,command in commands:
 log_path=root/(stage+'.log');receipt_path=root/(stage+'.resource.json')
 assert not log_path.exists() and not receipt_path.exists()
 phases={'stage_start':stamp(),'launch_start':None,'launch_return':None,'wait_start':None,'wait_end':None,'timeout_detected':None,'timeout_cleanup_start':None,'timeout_cleanup_end':None,'postchecks_start':None,'postchecks_end':None,'stage_end':None}
 timed_out=False
 with log_path.open('xb') as log,receipt_path.open('xb') as rec:
  fd=rec.fileno()
  def setup():
   os.setsid();os.sched_setaffinity(0,{cpu})
   resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
   resource.setrlimit(resource.RLIMIT_CPU,(60,60))
   resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
   measured={'schema':'P196_ISOLATED_COMPONENT_LIMITS_V1','memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))}
   assert measured['memory']==[8589934592,8589934592] and measured['cpu']==[60,60] and measured['stack']==[67108864,67108864] and len(measured['affinity'])==1
   os.write(fd,(json.dumps(measured,sort_keys=True)+'\n').encode());os.fsync(fd)
  report['launch_attempts']+=1;save();cpu_before=usage();phases['launch_start']=stamp()
  proc=subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(fd,))
  phases['launch_return']=stamp();report['native_processes_started']+=1;save();phases['wait_start']=stamp()
  try:rc=proc.wait(timeout=60)
  except subprocess.TimeoutExpired:
   timed_out=True;phases['timeout_detected']=stamp();phases['timeout_cleanup_start']=stamp()
   os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait();phases['timeout_cleanup_end']=stamp()
  phases['wait_end']=stamp();cpu_after=usage()
 phases['postchecks_start']=stamp()
 after={p:binding(p) for p in deps};assert after==initial
 assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
 assert binding(foundation)==report['foundation'] and binding(lean)==report['runtime']['compiler'] and binding(checker)==report['runtime']['checker']
 row={'stage':stage,'command':command,'cwd':str(root),'returncode':rc,'timed_out':timed_out,'log':log_path.name,'log_binding':binding(log_path),'resource_receipt_file':receipt_path.name,'resource_receipt':binding(receipt_path),'dependency_objects_unchanged':True,'foundation_unchanged':True,'runtime_unchanged':True,'child_maxrss_kib_cumulative':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'child_cpu_before':cpu_before,'child_cpu_after':cpu_after,'child_cpu_delta':{k:cpu_after[k]-cpu_before[k] for k in cpu_before}}
 if obj.exists():row['object']=binding(obj)
 phases['postchecks_end']=stamp();phases['stage_end']=stamp();row['phase_timestamps']=phases
 row['seconds']=(phases['stage_end']['monotonic_ns']-phases['stage_start']['monotonic_ns'])/1e9
 row['launch_seconds']=(phases['launch_return']['monotonic_ns']-phases['launch_start']['monotonic_ns'])/1e9
 row['wait_seconds']=(phases['wait_end']['monotonic_ns']-phases['wait_start']['monotonic_ns'])/1e9
 row['timeout_cleanup_seconds']=None if not timed_out else (phases['timeout_cleanup_end']['monotonic_ns']-phases['timeout_cleanup_start']['monotonic_ns'])/1e9
 markers=[]
 for op in delta['literal_insertions']:
  mp=root/op['marker_path']
  if mp.exists():
   assert not mp.is_symlink() and stat.S_ISREG(mp.stat().st_mode)
   assert mp.read_text()==op['marker_text']
   markers.append({'path':op['marker_path'],'binding':binding(mp),'text':op['marker_text']})
 assert [x['path'] for x in markers]==[x['marker_path'] for x in delta['literal_insertions'][:len(markers)]]
 assert sorted(str(x.relative_to(root)) for x in marker_dir.iterdir())==sorted(x['path'] for x in markers)
 row['file_markers']=markers
 if rc==0 and not timed_out:assert len(markers)==delta['marker_count']
 if stage!='compile':assert markers==report['file_markers']
 report['file_markers']=markers
 report['stages'].append(row);save();print(json.dumps(row),flush=True)
 if rc!=0 or timed_out:report['status']='FAILED';save();break
 if stage=='compile':report['object']=binding(obj)
 else:assert binding(obj)==report['object']
else:
 assert (root/'official_replay.log').read_bytes()==b''
 all_axioms=set()
 for file,prefix in [('compile.log','P196.Research.'+module+'.'),('imported_audit.log','P196.Research.'+module+'Audit.literal_')]:
  text=(root/file).read_text();pos=0
  for name in [endpoint]:
   pattern="'"+re.escape(prefix+name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
   match=re.compile(pattern).match(text,pos);assert match and 'sorryAx' not in text,(file,text)
   axioms={a.strip() for a in (match.group(1) or '').split(',') if a.strip()}
   assert axioms<={'propext','Classical.choice','Quot.sound'};all_axioms|=axioms;pos=match.end()
  assert pos==len(text),(file,text)
 report['axioms']=sorted(all_axioms);report['status']='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT';save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'processes':report['native_processes_started']}),flush=True)
