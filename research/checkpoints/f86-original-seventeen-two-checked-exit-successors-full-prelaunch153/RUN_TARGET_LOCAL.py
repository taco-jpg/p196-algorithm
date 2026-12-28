import fcntl,hashlib,json,os,pathlib,re,resource,signal,stat,subprocess,sys,time
from decimal import Decimal
B=pathlib.Path(__file__).resolve().parent
P=B/'current_target'
F=pathlib.Path('/workspace/scratch/root64-forward-private14-normalization112/packet')
G=B/'source'
R=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
M=pathlib.Path('/workspace/scratch/root64-middle-predecessor-full106/full_local')
def fp(path):
 b=pathlib.Path(path).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(path):return json.loads(pathlib.Path(path).read_text())
authority=read(B/'FIVE_LOCAL_AUTHORITY.json');targets=read(B/'EXACT_FIVE_TARGETS.json')['targets'];pins=read('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json')
index=int(sys.argv[1]);assert 0<=index<len(targets)
assert index in authority['authorized_indices']
assert authority['wrapper']==fp(__file__) and authority['targets']==fp(B/'EXACT_FIVE_TARGETS.json')
assert authority['middle_run']==fp(M/'RUN.json') and authority['pins']==fp('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json')
limits=authority['limits'];assert limits=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
refined=read(B/'REFINED_REPAIR_ADMISSION.json')
assert authority['refined_repair_admission']==fp(B/'REFINED_REPAIR_ADMISSION.json')
assert refined['status']=='PASS_ROOT_FULL_SOURCE_ADMISSION'
assert refined['candidate']==authority['checked_refined_candidate']
assert refined['new_source']==fp(G/'FULL_SOURCE_REPAIRED.lean.txt')
assert refined['unchanged_audit']==fp(G/'FULL_AUDIT_UNCHANGED.lean.txt')
assert refined['genuine_peer_main']==fp(B/'peer/INDEPENDENT_SOURCE_REVIEW.json')
assert refined['future22_genuine_peer_main']==fp(B/'peer/FUTURE22_INDEPENDENT_SOURCE_REVIEW.json')
assert refined['public_proof_genuine_peer_main']==fp(B/'peer/PUBLIC_PROOF_INDEPENDENT_REVIEW.json')
assert refined['table_projection_genuine_peer_main']==fp(B/'peer/TABLE_PROJECTION_INDEPENDENT_REVIEW.json')
assert authority['public_source_comparison']==fp(G/'SOURCE_COMPARISON.json')
assert authority['current_source_review']==fp(B/'ROOT_PUBLIC_SOURCE_INPUT_REVIEW.json')
assert index==12
assert authority['current_target_review']==fp(B/'ROOT_CURRENT_TARGET_REVIEW.json')
current=read(B/'ROOT_CURRENT_TARGET_REVIEW.json')
assert current['status']=='PASS_UNMODIFIED_ORIGINAL_TWO_CHECKED_EXIT_SUCCESSORS_AND226_INPUTS' and current['failed']==0
assert current['source']==fp(P/current['source_file']) and current['audit']==fp(P/current['audit_file'])
assert authority['checked_immediate_report']==fp(B/f'target_{index-1:02d}/RUN.json')
assert authority['checked_immediate_source_review']==fp(B/'ROOT_PREVIOUS_TARGET_SOURCE_REVIEW.json')
checked_fifteen=read(B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json')
assert authority['checked_fifteen_source_review']==fp(B/'ROOT_CHECKED_FIFTEEN_SOURCE_REVIEW.json')
assert authority['checked_fifteen_report']==fp(B/'target_03/RUN.json')
assert checked_fifteen['status']=='PASS_UNMODIFIED_FIFTEEN_AND70_INPUTS' and checked_fifteen['failed']==0
checked_mirror=read(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')
assert authority['checked_mirror_source_review']==fp(B/'ROOT_CHECKED_MIRROR_SOURCE_REVIEW.json')
mirror=read(B/'MIRROR_REPAIR_ADMISSION.json')
assert authority['mirror_repair_admission']==fp(B/'MIRROR_REPAIR_ADMISSION.json')
assert mirror['status']=='PASS_ROOT_FOCUSED_SOURCE_ADMISSION' and mirror['candidate']==authority['checked_mirror_candidate']
assert mirror['original_source']==checked_mirror['source'] and mirror['unchanged_audit']==checked_mirror['audit']
assert mirror['new_source']==fp(B/'mirror_source/FULL_SOURCE_REPAIRED.lean.txt')
assert mirror['source_comparison']==fp(B/'mirror_source/SOURCE_COMPARISON.json')
assert mirror['root_source_input_review']==fp(B/'ROOT_MIRROR_SOURCE_INPUT_REVIEW.json')
assert mirror['genuine_review']==fp(B/'mirror_peer/INDEPENDENT_SOURCE_REVIEW.json')
assert mirror['genuine_readback']==fp(B/'mirror_peer/SOURCE_READBACK.json')
budget=read(B/'SAME_THEOREM_COST_LEDGER.json')
assert authority['same_theorem_cost_ledger']==fp(B/'SAME_THEOREM_COST_LEDGER.json')
assert budget['theorem_module']==targets[index]['target']['module']
assert budget['candidate']==authority['selected_candidate'] and budget['prior_attempts']==0
assert Decimal(budget['prior_recorded_wall_seconds'])==0
assert budget['distinct_public_theorem_from_predecessors'] and not budget['new_same_theorem_budget_reset']
assert Decimal(budget['total_wall_ceiling_seconds'])==1200
assert Decimal(budget['remaining_recorded_wall_seconds'])==1200-Decimal(budget['prior_recorded_wall_seconds'])
claim=read(B/'CURRENT_CLAIM.json')
assert claim['taskId']==authority['task_id'] and claim['agentNumber']==468 and claim['fence']==authority['fence'] and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000)
linked=read(B/'CHECKED_SCALAR_INPUTS.json')
assert authority['checked_scalar_inputs']==fp(B/'CHECKED_SCALAR_INPUTS.json')
assert linked['status']=='EXACT_ALREADY_CHECKED_OBJECTS_ONLY' and linked['object_count']==3
assert len(linked['objects'])==3 and linked['new_native_supplier_processes']==0
repair=read(B/'FORWARD_REPAIR_ADMISSION.json')
assert authority['forward_repair_admission']==fp(B/'FORWARD_REPAIR_ADMISSION.json')
assert repair['status']=='PASS_ROOT_FULL_SOURCE_ADMISSION'
assert repair['candidate']=='3a5a5929db64ee3f3cbac504014bbeacda2aa9c7'
assert repair['new_source']==fp(F/'FULL_SOURCE_REPAIRED.lean.txt')
assert repair['unchanged_audit']==fp(F/'FULL_AUDIT_UNCHANGED.lean.txt')
middle=read(M/'RUN.json');assert middle['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT'
objects=B/'objects';accepted={}
for relative,item in pins['accepted_objects'].items():accepted[relative]={k:item[k] for k in ['bytes','sha256']}
middle_rel='P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.olean'
accepted[middle_rel]=middle['object']
for j in range(index):
 previous=read(B/f'target_{j:02d}/RUN.json');assert previous['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT'
 accepted[targets[j]['target']['module'].replace('.','/')+'.olean']=previous['object']
for relative,checked in linked['objects'].items():
 assert relative==checked['module']+'.olean' and relative not in accepted
 assert fp(checked['path'])==checked['binding']
 accepted[relative]=checked['binding']
extras=read(B/'EXTRA_CHECKED_OBJECTS.json')
assert authority['extra_checked_objects']==fp(B/'EXTRA_CHECKED_OBJECTS.json')
assert extras['status']=='PASS_EXACT_CHECKED_SUPPLIER_OBJECT_REUSE' and extras['failed']==0 and extras['native_reruns']==0
for relative,checked in extras['objects'].items():
 assert relative==checked['module'].replace('.','/')+'.olean' and relative not in accepted
 assert fp(checked['path'])==checked['binding']
 accepted[relative]=checked['binding']
if index==0:
 objects.mkdir(exist_ok=False)
 for relative,item in pins['accepted_objects'].items():
  path=objects/relative;path.parent.mkdir(parents=True,exist_ok=True);os.link(M/'objects'/relative,path)
 path=objects/middle_rel;path.parent.mkdir(parents=True,exist_ok=True);os.link(M/'objects'/middle_rel,path)
else:assert objects.is_dir()
def check_inputs():
 for item in [*pins['accepted_objects'].values(),*pins['standard_objects'],*pins['runtime_components']]:
  actual=fp(item['path']);assert actual['bytes']==item['bytes'] and actual['sha256']==item['sha256'],item['path']
 for relative,expected in accepted.items():
  actual=fp(objects/relative);assert all(actual[k]==v for k,v in expected.items()),relative
 return {'original_accepted':63,'checked_new_predecessors':index+1,'checked_scalar_dependencies':3,'checked_standalone_supplier_objects':len(extras['objects']),'total_input_objects':len(accepted),'standard_objects':1471,'runtime_components':5,'full5145_equivalence':False}
before=check_inputs();item=targets[index];target=item['target'];origin=item['origin'];module=target['module']
review=read(P/origin['genuine_review']['file'])
assert all(fp(P/origin['genuine_review']['file'])[k]==origin['genuine_review'][k] for k in ['bytes','sha256','git_blob_sha1'])
assert review['candidate']==origin['candidate'] and review['original_binders']==17 and review['original_premises']==14 and review['conclusion_implications']==5 and review['additional_public_premises']==0
work=B/f'target_{index:02d}';work.mkdir(exist_ok=False)
source=work/(module.replace('.','/')+'.lean');source.parent.mkdir(parents=True)
source.write_bytes((F/'FULL_SOURCE_REPAIRED.lean.txt' if index==0 else G/'FULL_SOURCE_REPAIRED.lean.txt' if index==1 else B/'mirror_source/FULL_SOURCE_REPAIRED.lean.txt' if index==2 else P/target['source_file']).read_bytes())
audit=work/'FullTypeAudit.lean';audit.write_bytes((P/target['audit_file']).read_bytes())
for path,kind in [(source,'source'),(audit,'audit')]:
 expected=repair['new_source'] if index==0 and kind=='source' else refined['new_source'] if index==1 and kind=='source' else mirror['new_source'] if index==2 and kind=='source' else {k:v for k,v in origin[kind].items() if k!='file'}
 assert fp(path)==expected
if index==0:assert fp(audit)==repair['unchanged_audit']
if index==1:assert fp(audit)==refined['unchanged_audit']
obj=objects/(module.replace('.','/')+'.olean');assert not obj.exists();obj.parent.mkdir(parents=True,exist_ok=True)
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(objects),str(R/'lean4/lib/lean')]);env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean');env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'];allowed_cpus=sorted(os.sched_getaffinity(0));cpu=1 if 1 in allowed_cpus else min(allowed_cpus)
report={'schema':1,'status':'PREPARED','index':index,'target':target['label'],'module':module,'candidate':repair['candidate'] if index==0 else refined['candidate'] if index==1 else mirror['candidate'] if index==2 else origin['candidate'],'genuine_source_review':repair['genuine_peer'] if index==0 else refined['genuine_peer'] if index==1 else mirror['genuine_peer'] if index==2 else origin['genuine_review'],'original_candidate':origin['candidate'],'original_genuine_source_review':origin['genuine_review'],'forward_repair_admission':fp(B/'FORWARD_REPAIR_ADMISSION.json'),'refined_repair_admission':fp(B/'REFINED_REPAIR_ADMISSION.json'),'middle_result':'6f9d73bcc1088fef60e5da4271d6b6c948e028a1','source':fp(source),'audit':fp(audit),'wrapper':fp(__file__),'authority':fp(B/'FIVE_LOCAL_AUTHORITY.json'),'limits':limits,'input_scope':before,'input_objects':accepted,'stages':[],'launch_attempts':0,'processes_started':0,'provider_calls':0,'old_original_requests':0,'accepted_dependency_rebuilds':0,'native_route_acceptance':False,'P196':'UNDECIDED','same_theorem_cost_ledger':budget,'prior_same_theorem_attempts':budget['prior_attempts']}
report['cpu_selection']={'allowed_before_pin':allowed_cpus,'preferred':1,'selected':cpu,'exactly_one':True}
report['timing_definitions']={'canonical_wall':'Existing monotonic elapsed from before Popen through wait/timeout cleanup and file-descriptor close; same metric as the cumulative ceiling.','active_observed_window':'Monotonic-ns interval before Popen to wait completion or timeout observation; includes startup and parent launch bookkeeping, not pure CPU.','timeout_cleanup':'Explicit killpg plus final wait after TimeoutExpired; zero only when that recorded code path was not entered.','child_cpu':'Per-stage RUSAGE_CHILDREN user/system deltas around the single native subprocess; excludes Python parent CPU.','history':'No old unknown field is imputed or rewritten.'}
def save():
 (work/'RUN.json').write_text(json.dumps(report,indent=2)+'\n')
 (B/'CURRENT.json').write_text(json.dumps({'index':index,'target':target['label'],'status':report['status'],'report':str(work/'RUN.json'),'active_pid':report.get('active_pid')},indent=2)+'\n')
save()
commands=[('compile',[str(R/'lean4/bin/lean'),*flags,'-o',str(obj),str(source.relative_to(work))]),('official_replay',[str(R/'checker/.lake/build/bin/lean4checker'),module]),('full_literal_audit',[str(R/'lean4/bin/lean'),*flags,audit.name])]
for stage,command in commands:
 prior_cost=Decimal(budget['prior_recorded_wall_seconds'])
 new_cost=sum((Decimal(str(x['seconds'])) for x in report['stages']),Decimal(0))
 remaining=Decimal(budget['total_wall_ceiling_seconds'])-prior_cost-new_cost
 if remaining<=3:
  report.update(status='STOPPED_CUMULATIVE_BUDGET',same_theorem_remaining_seconds=str(remaining));save();raise SystemExit(1)
 effective=dict(limits)
 effective['wall_seconds']=float(remaining-Decimal(budget['stage_shutdown_reserve_seconds']))
 effective['cpu_seconds']=min(limits['cpu_seconds'],int(remaining-Decimal(budget['stage_shutdown_reserve_seconds'])))
 assert 0<effective['wall_seconds']<=limits['wall_seconds'] and 0<effective['cpu_seconds']<=limits['cpu_seconds']
 if stage!='compile':assert fp(obj)==report['object']
 log=work/(stage+'.log');receipt=work/(stage+'.resource.json')
 fd=os.open(log,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o600)
 rfd=os.open(receipt,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
 def setup():
  os.setsid();os.sched_setaffinity(0,{cpu})
  resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2);resource.setrlimit(resource.RLIMIT_CPU,(effective['cpu_seconds'],)*2);resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
  assert stat.S_ISREG(os.fstat(1).st_mode) and fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND
  measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0)),'stdout_regular_append':True}
  os.write(rfd,(json.dumps(measured,sort_keys=True)+'\n').encode());os.fsync(rfd)
 report['launch_attempts']+=1;report['status']='STARTING_'+stage.upper();save()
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
 row={'stage':stage,'command':command,'cwd':str(work),'returncode':code,'seconds':duration,'timed_out':timed_out,'log':fp(log),'resource':fp(receipt),'postcheck':after,'effective_limits':effective,'same_theorem_remaining_before_stage':str(remaining),'child_maxrss_kib_cumulative':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
 row['timing']=timing
 if obj.exists():row['object']=fp(obj)
 report['stages'].append(row);report.pop('active_pid',None)
 cumulative=prior_cost+sum((Decimal(str(x['seconds'])) for x in report['stages']),Decimal(0))
 report['same_theorem_cumulative_recorded_wall_seconds']=str(cumulative)
 report['same_theorem_remaining_recorded_wall_seconds']=str(Decimal(budget['total_wall_ceiling_seconds'])-cumulative)
 if cumulative>Decimal(budget['total_wall_ceiling_seconds']):
  report['status']='EXCEEDED_CUMULATIVE_BUDGET';save();print(json.dumps(row),flush=True);raise SystemExit(1)
 if code or timed_out:report['status']='FAILED_'+stage.upper();save();print(json.dumps(row),flush=True);raise SystemExit(1)
 if stage=='compile':report['object']=fp(obj)
 else:assert fp(obj)==report['object']
 report['status']='PASS_'+stage.upper();save();print(json.dumps({'index':index,'target':target['label'],'stage':stage,'seconds':duration,'object':report['object']}),flush=True)
assert not (work/'official_replay.log').read_bytes()
axioms=set();pattern=r"'([^']+)' depends on axioms: \[([^\]]*)\]"
for stage in ['compile','full_literal_audit']:
 content=(work/(stage+'.log')).read_text();entries=re.findall(pattern,content,re.S)
 assert [n for n,_ in entries]==target['endpoints'] and not re.sub(pattern+r'\s*','',content,flags=re.S)
 for _,a in entries:
  current={x.strip() for x in a.split(',') if x.strip()};assert current<={'propext','Classical.choice','Quot.sound'};axioms|=current
report['axioms']=sorted(axioms);report['status']='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT';save();print(json.dumps({'index':index,'target':target['label'],'status':report['status'],'object':report['object']}),flush=True)
