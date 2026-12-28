import hashlib,json,os,pathlib,re,resource,signal,subprocess,time

root=pathlib.Path(__file__).resolve().parent
overlay=root.parent
source_root=overlay/'source'
overlay_receipt=json.loads((overlay/'PLANNED_OBJECT_OVERLAY.json').read_text())
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root=pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
foundation=overlay/'objects/P196/Foundations/LychrelDigitSums.olean'
module='NormalSixteenSixRowsFutureCut'
endpoints=['frame_terminal_room','frame_reflected_b_zero','frame_future_cuts','same_u26_nine_one_nine_six_rows_future_cut']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
def binding(p):
 p=pathlib.Path(p);n=p.stat().st_size;sha=hashlib.sha256();git=hashlib.sha1(b'blob '+str(n).encode()+b'\0');seen=0
 with p.open('rb') as f:
  while True:
   block=f.read(1048576)
   if not block:break
   seen+=len(block);sha.update(block);git.update(block)
 assert seen==n
 return {'bytes':n,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'mode':'100644'}
def stamp():return {'monotonic_ns':time.monotonic_ns(),'unix_ns':time.time_ns()}
def usage():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return {'user_seconds':r.ru_utime,'system_seconds':r.ru_stime}
assert binding(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
assert binding(overlay/'PLANNED_OBJECT_OVERLAY.json')['sha256']=='adab538efc276a8129fcfde70a019200345c0af564bceb0639de6cb7b9fd1949'
rows=overlay_receipt['module_path_and_whole_byte_bindings'];assert len(rows)==55
for row in rows:
 assert binding(row['original_path'])==row['expected_binding']==binding(row['overlay_path'])
for row in overlay_receipt['source_and_audit_copies']:
 assert binding(row['original_path'])==row['binding']==binding(row['overlay_path'])
deps={row['overlay_path']:row['expected_binding']['sha256'] for row in rows if row['role']=='pinned_input'}
assert len(deps)==54
initial={p:binding(p) for p in deps};assert all(initial[p]['sha256']==sha for p,sha in deps.items())
obj=pathlib.Path(overlay_receipt['planned_output_object']);report_path=root/'LEAN_VERIFICATION.json'
assert not obj.exists() and not report_path.exists()
assert __import__('shutil').disk_usage(root).free>=33554432
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
env=dict(os.environ);env['PATH']=str(runtime/'lean4/bin')+os.pathsep+env.get('PATH','')
env['LEAN_PATH']=os.pathsep.join(overlay_receipt['planned_lean_path']);assert env['LEAN_PATH']==os.pathsep.join([str(overlay/'objects'),str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH']=str(runtime/'lean4/lib/lean');allowed_affinity=sorted(os.sched_getaffinity(0));assert 2 in allowed_affinity;cpu=2
report={'schema':2,'status':'RUNNING','source':binding(source_root/(module+'.lean')),'audit':binding(source_root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'dependency_objects_before':initial,'dependency_count':len(deps),'limits':limits,'stages':[],'launch_attempts':0,'native_processes_started':0,'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'old_stage_reruns':0,'provider_calls':0,'P196':'UNDECIDED','affinity_selection':{'preferred':2,'allowed_before':allowed_affinity,'selected':cpu,'policy':'preferred_cpu2_if_allowed','cpus':1},'metrics_contract':{'schema':'NEW_STAGE_PHASES_AND_CHILD_CPU_V1','child_cpu':'RUSAGE_CHILDREN after wait minus immediately before Popen; this wrapper launches stages sequentially and no other children','combined_seconds':'monotonic stage start through post-verification checks','timeout_null':'No timeout detection or cleanup occurred when these timestamps are null.','historical_metrics':'No prior report or UNKNOWN field is changed or backfilled.'}}
report.update({'current_source_commit':'77b7930db172d73a659abc55dbfbc780a46559d4','current_source_readback':'524a457c1d8fb95eb96223e15d16c756378994ee','source_status_before_launch':'SOURCE_ONLY_FIRST_ATTEMPT_PENDING','parent_checked_commit':'c03db0f53e78171be48e0fc12d2c6c5fe12f286f','parent_checked_readback':'c2e008b29edfaebb06d749fc1015265052602de1','prior_native_processes':0,'prior_combined_seconds':0,'parent_current_seconds_separate':20.825999542,'accepted_parent_stages_rerun':0,'pinned_project_input_count':len(deps),'separate_foundation_count':1,'total_input_object_count':len(rows),'result_object_in_addition_to_inputs':1,'new_result':'Five-field Q9 frame forces reflected B0 and C_i9; lowC is preserved and reflected C1 remains conditional on lowC0. Whole checked actual51 parent retained; no complete six-state closure.'})
report.update({'overlay_receipt':binding(overlay/'PLANNED_OBJECT_OVERLAY.json'),'overlay_receipt_path':str(overlay/'PLANNED_OBJECT_OVERLAY.json'),'lean_path':env['LEAN_PATH'],'stream_chunk_bytes':1048576,'whole_standard_runtime_equivalence_established':False,'prior_failure_cause':None,'overlay_performance_effect':'UNESTABLISHED','source_and_audit_cwd':str(source_root),'original_objects_changed':0,'slot_authority':binding(root/'NATIVE_SLOT_AUTHORITY.json')})
authority=json.loads((root/'NATIVE_SLOT_AUTHORITY.json').read_text());assert authority['authorized'] is True and authority['cpu']==cpu and authority['one_attempt_only'] is True
assert authority['restoration_verified'] is True and authority['root_review_complete'] is True
assert authority['source_commit']==report['current_source_commit'] and authority['source_readback']==report['current_source_readback']
assert authority['source']==report['source'] and authority['audit']==report['audit']
assert authority['overlay']==binding(overlay/'PLANNED_OBJECT_OVERLAY.json')
assert authority['project_inputs']==len(deps) and authority['separate_foundation']==1 and authority['total_inputs']==len(rows)
assert authority['task'] is not None and authority['task']['status']=='active' and authority['task']['resultEventId'] is None
assert authority['task']['owner']=='bowen' and authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['root_review_binding'] is not None and authority['physical_restoration_receipt']==binding(overlay/'PHYSICAL_OVERLAY_READBACK.json')
def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
save()
commands=[('compile',[str(lean),*flags,'-o',str(obj),module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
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
  proc=subprocess.Popen(command,cwd=source_root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(fd,))
  phases['launch_return']=stamp();report['native_processes_started']+=1;save();phases['wait_start']=stamp()
  try:rc=proc.wait(timeout=60)
  except subprocess.TimeoutExpired:
   timed_out=True;phases['timeout_detected']=stamp();phases['timeout_cleanup_start']=stamp()
   os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait();phases['timeout_cleanup_end']=stamp()
  phases['wait_end']=stamp();cpu_after=usage()
 phases['postchecks_start']=stamp()
 after={p:binding(p) for p in deps};assert after==initial
 assert binding(source_root/(module+'.lean'))==report['source'] and binding(source_root/(module+'Audit.lean'))==report['audit']
 for original_row in rows:
  assert binding(original_row['original_path'])==original_row['expected_binding']==binding(original_row['overlay_path'])
 assert binding(foundation)==report['foundation'] and binding(lean)==report['runtime']['compiler'] and binding(checker)==report['runtime']['checker']
 row={'stage':stage,'command':command,'cwd':str(source_root),'returncode':rc,'timed_out':timed_out,'log':log_path.name,'log_binding':binding(log_path),'resource_receipt_file':receipt_path.name,'resource_receipt':binding(receipt_path),'dependency_objects_unchanged':True,'foundation_unchanged':True,'runtime_unchanged':True,'child_maxrss_kib_cumulative':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'child_cpu_before':cpu_before,'child_cpu_after':cpu_after,'child_cpu_delta':{k:cpu_after[k]-cpu_before[k] for k in cpu_before}}
 if obj.exists():row['object']=binding(obj)
 phases['postchecks_end']=stamp();phases['stage_end']=stamp();row['phase_timestamps']=phases
 row['seconds']=(phases['stage_end']['monotonic_ns']-phases['stage_start']['monotonic_ns'])/1e9
 row['launch_seconds']=(phases['launch_return']['monotonic_ns']-phases['launch_start']['monotonic_ns'])/1e9
 row['wait_seconds']=(phases['wait_end']['monotonic_ns']-phases['wait_start']['monotonic_ns'])/1e9
 row['timeout_cleanup_seconds']=None if not timed_out else (phases['timeout_cleanup_end']['monotonic_ns']-phases['timeout_cleanup_start']['monotonic_ns'])/1e9
 report['stages'].append(row);save();print(json.dumps(row),flush=True)
 if rc!=0 or timed_out:report['status']='FAILED';save();break
 if stage=='compile':report['object']=binding(obj)
 else:assert binding(obj)==report['object']
else:
 assert (root/'official_replay.log').read_bytes()==b''
 all_axioms=set()
 for file,prefix in [('compile.log','P196.Research.'+module+'.'),('imported_audit.log','P196.Research.'+module+'Audit.literal_')]:
  text=(root/file).read_text();pos=0
  for name in endpoints:
   pattern="'"+re.escape(prefix+name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
   match=re.compile(pattern).match(text,pos);assert match and 'sorryAx' not in text,(file,text)
   axioms={a.strip() for a in (match.group(1) or '').split(',') if a.strip()}
   assert axioms<={'propext','Classical.choice','Quot.sound'};all_axioms|=axioms;pos=match.end()
  assert pos==len(text),(file,text)
 report['axioms']=sorted(all_axioms);report['status']='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT';save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'processes':report['native_processes_started']}),flush=True)
