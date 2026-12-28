from pathlib import Path
import json,hashlib,difflib
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-ten-mirror-zero-normalization-full133')
original=(O/'RUN_TARGET_LOCAL.py').read_text();s=original;changes=[]
def change(label,old,new,count=1):
 global s
 assert s.count(old)==count,(label,s.count(old));s=s.replace(old,new);changes.append({'label':label,'occurrences':count,'old':old,'new':new})
change('next_original_index','assert index==2\n','assert index==3\n')
change('current_target_status','PASS_UNMODIFIED_TEN_MIRROR_AND69_INPUTS','PASS_UNMODIFIED_FIFTEEN_AND70_INPUTS')
change('checked_mirror_review',"mirror=read(B/'MIRROR_REPAIR_ADMISSION.json')","checked_mirror=read(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')\nassert authority['checked_mirror_source_review']==fp(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')\nmirror=read(B/'MIRROR_REPAIR_ADMISSION.json')")
change('checked_mirror_candidate',"mirror['candidate']==authority['selected_candidate']","mirror['candidate']==authority['checked_mirror_candidate']")
change('checked_mirror_original_bindings',"mirror['original_source']==current['source'] and mirror['unchanged_audit']==current['audit']","mirror['original_source']==checked_mirror['source'] and mirror['unchanged_audit']==checked_mirror['audit']")
old="""assert budget['prior_report']==fp(B/'PRIOR_FULL131_RUN.json') and budget['prior_log']==fp(B/'PRIOR_FULL131.log')
prior=read(B/'PRIOR_FULL131_RUN.json')
assert prior['status']=='FAILED_COMPILE' and prior['processes_started']==1 and len(prior['stages'])==1
assert Decimal(budget['prior_recorded_wall_seconds'])==Decimal(str(prior['stages'][0]['seconds']))
"""
new="""assert budget['theorem_module']==targets[index]['target']['module']
assert budget['candidate']==authority['selected_candidate'] and budget['prior_attempts']==0
assert Decimal(budget['prior_recorded_wall_seconds'])==0
assert budget['distinct_public_theorem_from_predecessors'] and not budget['new_same_theorem_budget_reset']
"""
change('new_target_first_attempt_bound',old,new)
change('actual_prior_attempt_count',"'prior_same_theorem_attempts':1}","'prior_same_theorem_attempts':budget['prior_attempts']}")
definitions="""report['timing_definitions']={'canonical_wall':'Existing monotonic elapsed from before Popen through wait/timeout cleanup and file-descriptor close; same metric as the cumulative ceiling.','active_observed_window':'Monotonic-ns interval before Popen to wait completion or timeout observation; includes startup and parent launch bookkeeping, not pure CPU.','timeout_cleanup':'Explicit killpg plus final wait after TimeoutExpired; zero only when that recorded code path was not entered.','child_cpu':'Per-stage RUSAGE_CHILDREN user/system deltas around the single native subprocess; excludes Python parent CPU.','history':'No old unknown field is imputed or rewritten.'}
"""
change('new_metric_definitions','def save():\n',definitions+'def save():\n')
start_at=s.index(" report['launch_attempts']+=1;report['status']='STARTING_'")
end_at=s.index(" row={'stage':stage",start_at)
old=s[start_at:end_at]
new=""" report['launch_attempts']+=1;report['status']='STARTING_'+stage.upper();save()
 cpu_before=resource.getrusage(resource.RUSAGE_CHILDREN)
 start=time.monotonic();start_ns=time.monotonic_ns();timed_out=False
 phases={'stage_start_ns':start_ns,'cleanup_start_ns':None,'cleanup_end_ns':None,'cleanup_entered':False}
 try:
  process=subprocess.Popen(command,cwd=work,env=env,stdout=fd,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(rfd,))
  phases['spawn_return_ns']=time.monotonic_ns()
  report['processes_started']+=1;report['active_pid']=process.pid;report['status']='RUNNING_'+stage.upper();save();print(json.dumps({'index':index,'target':target['label'],'status':report['status'],'pid':process.pid}),flush=True)
  phases['wait_start_ns']=time.monotonic_ns()
  try:
   code=process.wait(timeout=effective['wall_seconds'])
   phases['wait_end_ns']=time.monotonic_ns()
  except subprocess.TimeoutExpired:
   phases['wait_end_ns']=time.monotonic_ns();timed_out=True;phases['cleanup_entered']=True
   phases['cleanup_start_ns']=time.monotonic_ns();os.killpg(process.pid,signal.SIGKILL);code=process.wait();phases['cleanup_end_ns']=time.monotonic_ns()
 finally:os.close(fd);os.close(rfd)
 phases['stage_end_ns']=time.monotonic_ns();duration=time.monotonic()-start
 cpu_after=resource.getrusage(resource.RUSAGE_CHILDREN)
 user_cpu=cpu_after.ru_utime-cpu_before.ru_utime;system_cpu=cpu_after.ru_stime-cpu_before.ru_stime
 assert user_cpu>=0 and system_cpu>=0
 cleanup_seconds=(phases['cleanup_end_ns']-phases['cleanup_start_ns'])/1e9 if phases['cleanup_entered'] else 0.0
 timing={'clock':'time.monotonic_ns','phases':phases,'canonical_recorded_wall_seconds':duration,'startup_wall_seconds':(phases['spawn_return_ns']-start_ns)/1e9,'wait_wall_seconds':(phases['wait_end_ns']-phases['wait_start_ns'])/1e9,'active_observed_window_wall_seconds':(phases['wait_end_ns']-start_ns)/1e9,'timeout_cleanup_wall_seconds':cleanup_seconds,'timeout_cleanup_entered':phases['cleanup_entered'],'child_user_cpu_seconds':user_cpu,'child_system_cpu_seconds':system_cpu,'child_total_cpu_seconds':user_cpu+system_cpu,'cpu_before':{'user':cpu_before.ru_utime,'system':cpu_before.ru_stime},'cpu_after':{'user':cpu_after.ru_utime,'system':cpu_after.ru_stime},'historical_unknowns_imputed':False}
 after=check_inputs();assert fp(source)==report['source'] and fp(audit)==report['audit']
"""
change('measured_lifecycle_and_child_cpu',old,new)
change('attach_actual_timing'," if obj.exists():row['object']=fp(obj)\n"," row['timing']=timing\n if obj.exists():row['object']=fp(obj)\n")
inverse=s
for c in reversed(changes):
 assert inverse.count(c['new'])==c['occurrences'],c['label']
 inverse=inverse.replace(c['new'],c['old'])
assert inverse==original
compile(s,'RUN_TARGET_LOCAL.py','exec');(B/'RUN_TARGET_LOCAL.py').write_text(s)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile='checked133/RUN_TARGET_LOCAL.py',tofile='original135/RUN_TARGET_LOCAL.py')))
def fp(t):
 b=t.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
(B/'WRAPPER_CHANGE_REVIEW.json').write_text(json.dumps({'status':'PASS_EXACT_INVERSE_AND_SYNTAX_ONLY','old':fp(original),'new':fp(s),'changes':changes,'exact_inverse':True,'native_processes':0,'Lean_flags_and_binaries_unchanged':True,'shared_cumulative_wall_ceiling_preserved':True,'separate_new_lifecycle_and_child_cpu_measurements':True,'historical_unknowns_unchanged':True},indent=2)+'\n')
print(json.dumps({'status':'PASS_EXACT_INVERSE_AND_SYNTAX_ONLY','changes':len(changes),'wrapper':fp(s),'native_processes':0}))
