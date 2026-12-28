from pathlib import Path
from decimal import Decimal
import hashlib,json,os,re,resource,signal,subprocess,time

root=Path(__file__).resolve().parent
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean'
source=root/'source/ExistingNeutralBandRunSupplier.lean'
canonical=root/'reference/ExistingNeutralBandRunSupplier.lean'
output=root/'diagnostic_object/ExistingNeutralBandRunSupplier.olean'
marker_file=source.parent/'CARRIER_DIAGNOSTIC_PROGRESS_170.txt'
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0}
task_id='p196-f86-lower-nine-first-matched-exit-carry-ports'
source_commit='af6ce8dbc8074e0455e6579456b75ba4029dfbc5'
source_root='research/checkpoints/f86-existing-neutral-run-import-adaptation-source'
source_readback='67f41d82eca3c8cc84359d85ed5b0e07ba58e03b'
expected_execution_paths={'CURRENT_NATIVE_CLAIM.json','CURRENT_PREPARATION_SCOPE.json','INPUT_BINDINGS.json','MARKER_STRIPPING_INVERSE.json','PRIOR_ATTEMPT_HISTORY.json','RUN_DIAGNOSTIC.py','reference/CLOSED_EXEC_RECEIPTS.json','reference/CLOSED_FAILURE_PUBLICATION.json','reference/CLOSED_FIRST_ATTEMPT_REPORT.json','reference/ExistingNeutralBandRunSupplier.lean','reference/ExistingNeutralBandRunSupplierAudit.lean','reference/LowerFirstExitCarryPorts.lean','reference/LowerFirstExitCarryPortsAudit.lean','source/ExistingNeutralBandRunSupplier.lean'}
queries=['PaperBandBudgets.band_mirror','PaperBandBudgets.band_carry','PaperBandBudgets.nine_run_no_overflow']
def stamp():
 return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
wrapper_start=stamp()
def pin(p):
 p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return {'bytes':n,'sha256':h.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def load(name):return json.loads((root/name).read_text())
def decimal_seconds(a,b):return Decimal(b['monotonic_ns']-a['monotonic_ns'])/Decimal(1000000000)
def save():
 tmp=root/'DIAGNOSTIC_RESULT.json.tmp'
 tmp.write_text(json.dumps(report,indent=2)+'\n');os.replace(tmp,root/'DIAGNOSTIC_RESULT.json')
def check_inputs():
 assert len(inputs['objects'])==62 and len(inputs['runtime_and_standard'])==1476
 assert sum(x['kind']=='standard' for x in inputs['runtime_and_standard'])==1471
 assert sum(x['kind']=='runtime' for x in inputs['runtime_and_standard'])==5
 actual={str(p.relative_to(root/'objects')) for p in (root/'objects').rglob('*.olean')}
 assert actual=={x['relative_path'] for x in inputs['objects']}
 for x in inputs['objects']:
  assert Path(x['path'])==root/'objects'/x['relative_path']
  assert pin(x['path'])==x['binding'],x['path']
  assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
 for x in inputs['runtime_and_standard']:
  assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
  assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
 for x in inputs['sources'].values():assert pin(x['path'])==x['binding'],x['path']
 assert pin(canonical)==inverse['canonical_source']==inputs['sources']['canonical']['binding']
 assert pin(source)==inverse['instrumented_source']==inputs['sources']['instrumented']['binding']
 restored=source.read_text()
 assert len(inverse['markers'])==28
 for m in inverse['markers']:
  assert restored.count(m['text'])==1
  restored=restored.replace(m['text'],'',1)
 assert restored.encode()==canonical.read_bytes()
 return {'objects':62,'standard':1471,'runtime':5,'source_files':5,'all_bytes_and_modes_exact':True,
  'marker_stripping_inverse_exact':True,'whole5145_runtime_equivalence_claimed':False}
def marker_observation():
 if not marker_file.exists():return None
 assert marker_file.stat().st_size<4096
 text=marker_file.read_text()
 rows=[m for m in inverse['markers'] if m['expected_body']==text]
 assert len(rows)==1,'Unexpected marker content'
 m=rows[0]
 return {'index':m['index'],'label':m['label'],'original_line':m['before_original_line'],
  'binding':pin(marker_file),'path':str(marker_file),'mtime_ns':marker_file.stat().st_mtime_ns,
  'interpretation':'Last completed file-marker command only; failure cause remains unestablished.'}
def query_reports(log):
 assert log.stat().st_size<=limits['log_bytes']
 text=log.read_text();position=0;rows=[]
 for name in queries:
  pattern=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*")
  m=pattern.match(text,position);assert m is not None,{'expected':name,'position':position}
  axioms={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}
  assert axioms<={'propext','Classical.choice','Quot.sound'}
  rows.append({'name':name,'axioms':sorted(axioms)});position=m.end()
 assert position==len(text) and 'sorryAx' not in text
 return rows

# Root supplies these only after current control review. Preparation has no enabled authority.
authority=load('ROOT_DIAGNOSTIC_AUTHORIZATION.json')
publication=load('PRELAUNCH_PUBLICATION.json')
pinset=load('EXECUTION_PINSET.json')
inputs=load('INPUT_BINDINGS.json')
inverse=load('MARKER_STRIPPING_INVERSE.json')
history=load('PRIOR_ATTEMPT_HISTORY.json')
assert authority['native_enabled'] is True
assert authority['agent']==468 and authority['fence']==1
assert authority['task']['taskId']==task_id and authority['task']['agentNumber']==468
assert authority['task']['owner']=='bowen' and authority['task']['fence']==1
assert authority['task']['status']=='active' and authority['task']['resultEventId'] is None
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['kind']=='compile-diagnostic-only' and authority['new_processes_allowed']==1
assert authority['limits']==limits
assert authority['source_commit']==inputs['source_commit']==source_commit
assert authority['source_root']==inputs['source_root']==source_root
assert authority['source_readback']==inputs['source_readback']==source_readback
assert inputs['source_readback_root']==source_root+'-readback'
assert authority['effective_source']==inverse['instrumented_source']
assert inverse['canonical_source']['sha256']=='c7368a1eb59681f2f41cb562be25883694c499a88b4e851b2e3e7eccd348e2ce'
assert inverse['instrumented_source']['sha256']=='484649fd2fb123fb0d5b9632378e23d621b7eaf5bc3d625dbe38c8f274676fd3'
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
assert publication['source_commit']==source_commit and publication['source_root']==source_root
assert publication['source_readback']==source_readback
assert re.fullmatch('[0-9a-f]{40}',publication['commit'])
assert authority['approved_preparation_commit']==publication['approved_preparation_commit']
assert re.fullmatch('[0-9a-f]{40}',authority['approved_preparation_commit'])
assert authority['approved_preparation_commit']!=publication['commit']
assert publication['authority']==pin(root/'ROOT_DIAGNOSTIC_AUTHORIZATION.json')
assert authority['execution_pinset']==publication['execution_pinset']==pin(root/'EXECUTION_PINSET.json')
assert authority['review']['complete_current_controls'] is True
assert authority['review']['artifact_kind'] in ['prior_actual_review_artifact','reviewed_disabled_preparation']
assert re.fullmatch('[0-9a-f]{40}',authority['review']['commit'])
assert authority['review']['commit']!=publication['commit']
assert authority['review']['binding']==pin(root/'CURRENT_CONTROL_REVIEW.json')
assert set(pinset['files'])==expected_execution_paths
for name,binding in pinset['files'].items():
 p=root/name;assert p.resolve().is_relative_to(root.resolve())
 assert pin(p)==binding,name
assert history['scope']=='Lower carry ports; single carrier import/declaration localization'
prior=Decimal(history['prior_full_history_lower_bound_seconds'])
prior_native=Decimal(history['prior_comparable_native_seconds'])
assert prior==Decimal('447.78576110099588')
assert prior_native==Decimal('295.73671175799588')
assert history['historical_first_wrapper_overhead']=='UNKNOWN'
assert history['original153_ledger_is_separate'] is True and history['cost_reset'] is False
assert authority['prior_full_history_lower_bound_seconds']==str(prior)
assert authority['prior_comparable_native_seconds']==str(prior_native)
assert authority['last_failed_carrier_commit']==history['last_failed_carrier']['commit']
assert authority['last_failed_carrier_readback']==history['last_failed_carrier']['readback']
assert history['last_failed_carrier']['report_binding']==pin(root/'reference/CLOSED_FIRST_ATTEMPT_REPORT.json')
assert not(root/'ACTIVATION_CONSUMED.json').exists() and not(root/'DIAGNOSTIC_RESULT.json').exists()
assert not output.exists() and not marker_file.exists()
assert not(root/'compile.log').exists() and not(root/'compile.resource.json').exists()
assert 0 in os.sched_getaffinity(0)
assert inputs['search_path']=={
 'LEAN_PATH':str(root/'objects')+':'+str(runtime/'lean4/lib/lean'),
 'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin',
 'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean')}
command=[str(lean),*flags,'-o',str(output),source.name]
env=dict(os.environ);env.update(inputs['search_path'])
report={'schema':1,'status':'RUNNING_COMPILE_DIAGNOSTIC_ONLY','source_commit':source_commit,'source_root':source_root,
 'source_readback':source_readback,'authority':pin(root/'ROOT_DIAGNOSTIC_AUTHORIZATION.json'),
 'publication':publication,'input_bindings':pin(root/'INPUT_BINDINGS.json'),'history':history,
 'canonical_source':inverse['canonical_source'],'effective_source':inverse['instrumented_source'],
 'command':command,'cwd':str(source.parent),'search_path':inputs['search_path'],'limits':limits,
 'allowed_affinity_before':sorted(os.sched_getaffinity(0)),'phase_timestamps':{'wrapper_start':wrapper_start},
 'native_launch_attempts':0,'native_processes_started':0,'replay_executions':0,'audit_executions':0,
 'accepted_parent_stages_rerun':0,'diagnostic_object_acceptance':False,'downstream_launches':0,
 'prior_full_history_lower_bound_seconds':str(prior),'prior_comparable_native_seconds':str(prior_native),
 'historical_first_wrapper_overhead':'UNKNOWN','original153_ledger_is_separate':True,
 'cause':'UNESTABLISHED','P196':'UNDECIDED'}
process=None;before_cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
log=root/'compile.log';resource_file=root/'compile.resource.json'
def cleanup(kind):
 if process is None or process.poll() is not None:return
 report['phase_timestamps'][kind+'_start']=stamp();save()
 try:os.killpg(process.pid,signal.SIGKILL)
 except ProcessLookupError:pass
 try:
  process.wait(timeout=2);report['cleanup_complete']=True
 except subprocess.TimeoutExpired:
  report['cleanup_complete']=False;report['child_still_running']=True
 report['phase_timestamps'][kind+'_end']=stamp();save()
def external_signal(signum,frame):raise RuntimeError('External termination signal '+str(signum))
signal.signal(signal.SIGTERM,external_signal);signal.signal(signal.SIGINT,external_signal)
try:
 save()
 with(root/'ACTIVATION_CONSUMED.json').open('x') as f:
  json.dump({'authority':report['authority'],'prelaunch_commit':publication['commit'],
   'approved_preparation_commit':publication['approved_preparation_commit'],'one_process_only':True},f)
 report['phase_timestamps']['precheck_start']=stamp()
 report['input_precheck']=check_inputs()
 report['phase_timestamps']['precheck_end']=stamp();save()
 assert authority['task']['expiresAt']-time.time_ns()//1000000>=62000
 output.parent.mkdir(exist_ok=False)
 def setup():
  os.setsid();os.sched_setaffinity(0,{0})
  resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
  resource.setrlimit(resource.RLIMIT_CPU,(60,60))
  resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
  resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
  measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
   'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
   'affinity':sorted(os.sched_getaffinity(0))}
  assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[0]}
  with resource_file.open('x') as f:json.dump(measured,f,sort_keys=True)
 report['phase_timestamps']['launch_start']=stamp()
 report['native_launch_attempts']=1;report['inflight']={'stage':'compile_diagnostic','command':command};save()
 deadline=report['phase_timestamps']['launch_start']['monotonic_ns']+60000000000
 with log.open('xb') as out:
  process=subprocess.Popen(command,cwd=source.parent,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup)
  report['native_processes_started']=1;report['pid']=process.pid
  report['phase_timestamps']['launch_end']=stamp();report['phase_timestamps']['wait_start']=stamp();save()
  timed_out=False
  try:
   remaining=max(0,deadline-time.monotonic_ns())/1000000000
   code=process.wait(timeout=remaining);report['phase_timestamps']['wait_end']=stamp()
  except subprocess.TimeoutExpired:
   timed_out=True;report['phase_timestamps']['wait_end']=stamp()
   cleanup('timeout_cleanup');code=process.returncode
 report['phase_timestamps']['native_interval_end']=stamp()
 report.update(returncode=code,timed_out=timed_out,inflight=None)
 if report.get('child_still_running'):raise RuntimeError('Cleanup incomplete; no additional process allowed')
 save();report['phase_timestamps']['postcheck_start']=stamp()
 report['input_postcheck']=check_inputs();report['phase_timestamps']['postcheck_end']=stamp()
 observed=marker_observation();report['last_marker']=observed
 index=observed['index']+1 if observed else 0
 report['next_marker']=inverse['markers'][index]['label'] if index<len(inverse['markers']) else None
 report['log_binding']=pin(log);report['diagnostic_object']=pin(output) if output.exists() else None
 report['resources']=json.loads(resource_file.read_text());report['resource_binding']=pin(resource_file)
 if code==0 and not timed_out:
  assert observed and observed['index']==27 and output.exists()
  report['axiom_reports']=query_reports(log)
  report['status']='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED'
 else:report['status']='DIAGNOSTIC_COMPILE_FAILED'
except BaseException as exc:
 cleanup('exception_cleanup')
 report['status']='DIAGNOSTIC_WRAPPER_FAILED'
 report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)}
 if process is not None:
  report['returncode']=process.returncode
  report['phase_timestamps'].setdefault('native_interval_end',stamp())
 for label,p in [('log_binding',log),('diagnostic_object',output),('resource_binding',resource_file)]:
  if p.exists():report[label]=pin(p)
 try:report['last_marker']=marker_observation()
 except BaseException as e:report['marker_capture_error']={'type':type(e).__name__,'message':str(e)}
finally:
 after_cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
 report['child_cpu_delta']={'user_seconds':after_cpu.ru_utime-before_cpu.ru_utime,'system_seconds':after_cpu.ru_stime-before_cpu.ru_stime}
 report['child_maxrss_cumulative_kib']=after_cpu.ru_maxrss
 finish=stamp();report['phase_timestamps']['wrapper_end']=finish
 t=report['phase_timestamps'];charge=decimal_seconds(wrapper_start,finish)
 native=decimal_seconds(t['launch_start'],t['native_interval_end']) if t.get('launch_start') and t.get('native_interval_end') else Decimal(0)
 report['current_full_wrapper_charge_seconds']=str(charge)
 report['current_charge_scope']='Wrapper entry through final measurement; final JSON write and terminal print excluded.'
 report['native_interval_scope']='launch, wait and cleanup through the last recorded observation'
 report['native_interval_is_lower_bound']=bool(report.get('child_still_running'))
 report['unobserved_post_report_child_cost']='UNKNOWN' if report.get('child_still_running') else 'NO_CHILD_REMAINS'
 report['current_native_interval_seconds']=str(native)
 report['cumulative_comparable_native_stage_seconds']=str(prior_native+native)
 report['full_history_cost_lower_bound_seconds']=str(prior+charge)
 report['full_history_cost_qualification']='The earliest historical wrapper overhead remains UNKNOWN; every recorded later full-wrapper charge is retained, and the comparable native sum is tracked separately.'
 for key,a,b in [('launch_seconds','launch_start','launch_end'),('wait_seconds','wait_start','wait_end'),
  ('timeout_cleanup_seconds','timeout_cleanup_start','timeout_cleanup_end'),('precheck_seconds','precheck_start','precheck_end'),
  ('postcheck_seconds','postcheck_start','postcheck_end')]:
  report[key]=str(decimal_seconds(t[a],t[b])) if t.get(a) and t.get(b) else None
 save()
print(json.dumps({k:report.get(k) for k in ['status','returncode','timed_out','native_processes_started',
 'last_marker','next_marker','current_native_interval_seconds','current_full_wrapper_charge_seconds',
 'cumulative_comparable_native_stage_seconds','diagnostic_object_acceptance']}),flush=True)
raise SystemExit(0 if report['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' else 1)
