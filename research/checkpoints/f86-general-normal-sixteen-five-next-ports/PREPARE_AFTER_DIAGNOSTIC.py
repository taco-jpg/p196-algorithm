from pathlib import Path
import json,hashlib,shutil
B=Path(__file__).resolve().parent
D=Path('/workspace/scratch/cap-normal-sixteen-five-next-audit-diagnostic-0001')
def fp(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
old=json.loads((B/'LEAN_VERIFICATION.json').read_text());diag=json.loads((D/'run/RUN.json').read_text());verified=json.loads((D/'COMPLETE_LITERAL_AUDIT_VERIFICATION.json').read_text())
assert old['status']=='FAILED' and [x['returncode'] for x in old['stages']]==[0,0,-9]
assert diag['status']=='DIAGNOSTIC_COMPLETED' and verified['status']=='PASS_COMPLETE_INSTRUMENTED_EXPANDED_LITERAL_AUDIT'
assert verified['original_audit']==old['audit'] and verified['actual_report']==fp(D/'run/RUN.json')
ph=diag['phase_timestamps']
stage=dict(stage='imported_audit',command=diag['command'],cwd=diag['cwd'],returncode=0,timed_out=False,log='diagnostic/run/ORIGINAL_STDOUT_STDERR.log',log_binding=diag['log'],resource_receipt_file='diagnostic/run/RESOURCE_RECEIPT.json',resource_receipt=diag['resource_receipt'],dependency_objects_unchanged=diag['all_inputs_unchanged'],foundation_unchanged=diag['all_inputs_unchanged'],runtime_unchanged=diag['all_inputs_unchanged'],child_maxrss_kib_cumulative=None,child_cpu_before=diag['child_cpu_before'],child_cpu_after=diag['child_cpu_after'],child_cpu_delta=diag['child_cpu_delta'],object=old['object'],object_binding_method='The already compiled and officially replayed object is included in all48 diagnostic before/after pins; this audit creates no object.',phase_timestamps=ph,seconds=diag['combined_seconds'],launch_seconds=(ph['launch_return']['monotonic_ns']-ph['launch_start']['monotonic_ns'])/1e9,wait_seconds=diag['wait_seconds'],timeout_cleanup_seconds=None,effective_audit=diag['source'],instrumentation_verification='diagnostic/COMPLETE_LITERAL_AUDIT_VERIFICATION.json',actual_report_file='diagnostic/run/RUN.json')
current=dict(old)
current.update(schema=3,status='PASS_COMPILE_OFFICIAL_REPLAY_EXACT_INSTRUMENTED_EXPANDED_LITERAL_AUDIT',stages=old['stages'][:2]+[stage],launch_attempts=4,native_processes_started=4,selected_successful_processes=3,failed_processes=1,effective_audit=verified['effective_audit'],original_uninstrumented_audit_status='FAILED_TIMEOUT',original_failure_report='history/attempt1/LEAN_VERIFICATION.json',original_failure_cause='UNESTABLISHED',original_types_and_applications_unchanged=True,instrumentation_inverse='diagnostic/INSTRUMENTATION_DELTA.json',selected_audit_verification='diagnostic/COMPLETE_LITERAL_AUDIT_VERIFICATION.json',axioms=['Classical.choice','Quot.sound','propext'],successful_source_compile_repetitions=0,successful_official_replay_repetitions=0,authorized_marker_diagnostic_processes=1,aggregate_saved_evidence_only=True)
p=B/'SELECTED_THREE_STAGE_VERIFICATION.json';assert not p.exists();p.write_text(json.dumps(current,indent=2)+'\n')
hist=B/'author_preparation_history';hist.mkdir(exist_ok=False)
for n in ['PREPARE_METADATA.py','SEAL_COMPONENT.py','CHECK_COMPONENT_DATA.py','FINALIZE_DATA_METADATA.py']:shutil.copyfile(B/n,hist/n)
checker=(B/'CHECK_COMPONENT_DATA.py').read_text()
checker=checker.replace("run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'","run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXACT_INSTRUMENTED_EXPANDED_LITERAL_AUDIT'")
checker=checker.replace("run['schema']==2","run['schema']==3")
checker=checker.replace("'imported_audit':M+'Audit.lean'","'imported_audit':'/workspace/scratch/cap-normal-sixteen-five-next-audit-diagnostic-0001/PROGRESS_LITERAL_AUDIT.lean'")
checker=checker.replace("for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:","for file,namespace,prefix in [('compile.log',M,''),('diagnostic/run/ORIGINAL_STDOUT_STDERR.log',M+'Audit','literal_')]:")
checker=checker.replace("  log=T(file);cursor=0;union=set();valid=True","""  log=T(file)
  if file.startswith('diagnostic/'):
   expected=J('diagnostic/INSTRUMENTATION_DELTA.json')['physical_lines'];lines=log.splitlines(keepends=True)
   got=[x[:-1] for x in lines if x.startswith('P196_FIVE_NEXT_AUDIT_PROGRESS ')]
   ck('exact_five_physical_markers',got==expected and all(log.count(x+'\\n')==1 for x in expected))
   log=''.join(x for x in lines if not x.startswith('P196_FIVE_NEXT_AUDIT_PROGRESS '))
  cursor=0;union=set();valid=True""")
checker=checker.replace("run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==rep['total_component_actual_processes']==3 and rep['failed_attempts']==[]","run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==rep['total_component_actual_processes']==4 and run['selected_successful_processes']==3 and len(rep['failed_attempts'])==1")
marker=" enc=J('OBJECT_ENCODING.json')"
extra=r''' prior=J('history/attempt1/LEAN_VERIFICATION.json');dv=J('diagnostic/COMPLETE_LITERAL_AUDIT_VERIFICATION.json');dr=J('diagnostic/run/RUN.json');delta=J('diagnostic/INSTRUMENTATION_DELTA.json')
 ck('original_failed_audit_retained',prior['status']=='FAILED' and [x['returncode'] for x in prior['stages']]==[0,0,-9] and prior['stages'][2]['timed_out'])
 ck('original_compile_replay_exact_reuse',run['stages'][:2]==prior['stages'][:2])
 ck('failed_empty_audit_log',T('history/attempt1/imported_audit.log')=='' and fp(T('history/attempt1/imported_audit.log'))==prior['stages'][2]['log_binding'])
 ck('failed_resource_retained',fp(T('history/attempt1/imported_audit.resource.json'))==prior['stages'][2]['resource_receipt'])
 ck('diagnostic_current_success',dr['status']=='DIAGNOSTIC_COMPLETED' and dr['returncode']==0 and not dr['timed_out'] and dv['status']=='PASS_COMPLETE_INSTRUMENTED_EXPANDED_LITERAL_AUDIT')
 ck('diagnostic_saved_binding',fp(T('diagnostic/run/RUN.json'))==dv['actual_report'] and fp(T('diagnostic/run/ORIGINAL_STDOUT_STDERR.log'))==dv['actual_log'])
 ck('original_audit_exact',a==T('diagnostic/ORIGINAL_LITERAL_AUDIT.lean') and fp(a)==dv['original_audit']==delta['original'])
 instrumented=T('diagnostic/PROGRESS_LITERAL_AUDIT.lean');inverse=instrumented
 ck('effective_audit_exact',fp(instrumented)==run['effective_audit']==dv['effective_audit']==delta['instrumented'])
 for i,op in enumerate(reversed(delta['operations'])):
  ck('instrumentation_unique.'+str(i),inverse.count(op['insert'])==1);inverse=inverse.replace(op['insert'],'')
 ck('whole_audit_stripping_inverse',inverse==a)
 ck('same_checked_object_in_diagnostic',dr['dependencies_before']['/workspace/scratch/cap-normal-sixteen-five-next-ports-0001/'+M+'.olean']==run['object'] and dr['all_inputs_unchanged'])
 ck('current_effective_audit_truthful',rep['original_uninstrumented_audit_remains_failed'] and rep['original_timeout_cause']=='UNESTABLISHED' and rep['authorized_marker_diagnostic_processes']==1)
 ck('no_successful_stage_rerun',run['successful_source_compile_repetitions']==run['successful_official_replay_repetitions']==0)
'''
assert checker.count(marker)==1;checker=checker.replace(marker,extra+marker)
(B/'CHECK_COMPONENT_DATA.py').write_text(checker)
sealer=(B/'SEAL_COMPONENT.py').read_text()
sealer=sealer.replace("(B/'LEAN_VERIFICATION.json')","(B/'SELECTED_THREE_STAGE_VERIFICATION.json')").replace("run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'","run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXACT_INSTRUMENTED_EXPANDED_LITERAL_AUDIT'")
sealer=sealer.replace("'LEAN_VERIFICATION.json','compile.log'","'SELECTED_THREE_STAGE_VERIFICATION.json','PREPARE_AFTER_DIAGNOSTIC.py','CURRENT_SEAL_COMPONENT.py','compile.log'")
sealer=sealer.replace("for n in own:copy(B/n,n)","""for n in own:copy(B/n,n)
copy(B/'SELECTED_THREE_STAGE_VERIFICATION.json','LEAN_VERIFICATION.json')
for n in ['LEAN_VERIFICATION.json','imported_audit.log','imported_audit.resource.json']:
 copy(B/n,'history/attempt1/'+n)
D=Path('/workspace/scratch/cap-normal-sixteen-five-next-audit-diagnostic-0001')
for p in sorted(D.rglob('*')):
 if p.is_file():copy(p,'diagnostic/'+str(p.relative_to(D)))
for p in sorted((B/'author_preparation_history').iterdir()):copy(p,'history/author_preparation/'+p.name)""")
sealer=sealer.replace("current_source_actual_processes=3,total_component_actual_processes=3,failed_attempts=[]","current_source_actual_processes=4,total_component_actual_processes=4,failed_attempts=[dict(stage='imported_audit',report='history/attempt1/LEAN_VERIFICATION.json',processes=1,timeout=True)],effective_audit=run['effective_audit'],original_uninstrumented_audit_remains_failed=True,original_timeout_cause='UNESTABLISHED',authorized_marker_diagnostic_processes=1,successful_stage_repetitions=0")
sealer=sealer.replace("status='CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED'","status='CHECKED_CONDITIONAL_COMPONENT_WITH_EXACT_INSTRUMENTED_AUDIT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED'")
sealer=sealer.replace(",'imported_audit.log','imported_audit.resource.json'",'',1)
(B/'CURRENT_SEAL_COMPONENT.py').write_text(sealer)
print(json.dumps(dict(status=current['status'],selected_processes=3,total_processes=4,source_unchanged=True,object_unchanged=True,successful_stage_repetitions=0)))
