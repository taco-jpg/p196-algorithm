from pathlib import Path
from decimal import Decimal
import json,hashlib,zipfile,time
r=Path('/workspace/scratch/root516-library-transport198');p=r/'packet'
operative=Path('/workspace/scratch/cap-three-unrun-after-reflected195')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(name,data):(p/name).write_text(json.dumps(data,indent=2)+'\n')
prep=json.loads((r/'PREPARATION_PUBLICATION.json').read_text())
previous=json.loads((r/'PREPARATION_MANIFEST.json').read_text())
renewal=json.loads((r/'FRESH_TASK_RENEWAL.json').read_text());task=renewal['task'];now=time.time_ns()//1000000
assert task['agentNumber']==516 and task['fence']==8 and task['owner']=='bowen' and task['status']=='active'
assert task['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation' and task['expiresAt']-now>750000
assert not (operative/'ACTIVATION_CONSUMED.json').exists() and not (operative/'LEAN_VERIFICATION.json').exists()
active=[]
for proc in Path('/proc').iterdir():
 if not proc.name.isdigit():continue
 try:comm=(proc/'comm').read_text().strip()
 except (FileNotFoundError,PermissionError,ProcessLookupError):continue
 if comm in ['lean','lean4checker']:active.append({'pid':int(proc.name),'comm':comm})
assert not active,active
save('CURRENT_TASK_SNAPSHOT.json',{'schema':198,'task':task,'source':'Actual fresh Serotine516/f8 renewal receipt','renewal_receipt':renewal})
ledger=json.loads((p/'LATE_COLUMN_LEDGER.json').read_text())
assert ledger['base_seconds']=='2071.6336299349926' and len(ledger['additional_closed_events'])==1
assert pin((p/'reference/Closed56324/LEAN_VERIFICATION.json').read_bytes())==ledger['base_report_binding']
event=ledger['additional_closed_events'][0]
assert event['session']==54148 and event['closed'] and event['accepted_parent_replays']==0
assert pin((p/event['report_file']).read_bytes())==event['report_binding']
assert event['prior_seconds']==ledger['base_seconds'] and event['current_seconds']=='107.576769131'
assert Decimal(event['prior_seconds'])+Decimal(event['current_seconds'])==Decimal('2179.2103990659926')
assert event['new_column_seconds']==ledger['closed_cost_before_interruption_seconds']=='2179.2103990659926'
assert ledger['prior_consumed_seconds'] is None and ledger['exact_cumulative_cost_known'] is False
assert len(ledger['interrupted_events'])==1 and len(ledger['unknown_remainders'])==1
interrupted=ledger['interrupted_events'][0];unknown=ledger['unknown_remainders'][0]
assert interrupted['session']==70705 and interrupted['closed'] is False and interrupted['terminal_outcome'] is None
assert pin((p/interrupted['report_file']).read_bytes())==interrupted['report_binding']
assert interrupted['observed_prefix_seconds']=='25.769516415' and interrupted['prefix_counted_once'] is True
assert unknown['session']==70705 and unknown['status']=='UNQUANTIFIED' and unknown['seconds'] is None and unknown['zero_assumed'] is False
assert Decimal('2179.2103990659926')+Decimal('25.769516415')==Decimal('2204.9799154809926')
expected_events=[(45161,'FAILED_FULL_LITERAL_AUDIT','179.495578402','2384.4754938829926'),(36692,'FAILED_FULL_LITERAL_AUDIT','463.825113432','2848.3006073149926'),(50425,'PASS_FULL_LITERAL_AUDIT_ROOT_JOINED_ADMISSION','329.466786958','3177.7673942729926')]
assert len(ledger['additional_closed_lower_bound_events'])==3
running=Decimal('2204.9799154809926')
for last,(session,status,charge,total) in zip(ledger['additional_closed_lower_bound_events'],expected_events):
 assert last['session']==session and last['closed'] is True and last['status']==status
 assert last['accepted_parent_replays']==0 and last['exact_cumulative_seconds'] is None
 if session==50425:
  adm=last['root_joined_admission'];assert pin((p/adm['file']).read_bytes())==adm['binding']
  assert adm['binding']['sha256']=='2723254b96c7d67b743c18f3d1290d39bc311b6b6c7eb62e6d81b46e74d4222b'
 else:assert last['component_admitted'] is False
 assert Decimal(last['prior_known_lower_bound_seconds'])==running and last['current_seconds']==charge
 assert pin((p/last['report_file']).read_bytes())==last['report_binding']
 running+=Decimal(charge)
 assert running==Decimal(last['new_known_lower_bound_seconds'])==Decimal(total)
assert running==Decimal(ledger['known_prior_lower_bound_seconds'])==Decimal('3177.7673942729926')
ledger.update(status='ROOT_THREE_UNRUN_AFTER_REFLECTED_LEDGER_BOUND',no_other_native_running=True,root_serialization_review_complete=True)
save('LATE_COLUMN_LEDGER.json',ledger)
review=json.loads((p/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW' and review['native_authorized'] is False
review.update(native_authorized=True,approved_preparation=prep);save('ROOT_CURRENT_CONTROL_REVIEW.json',review)
authority=json.loads((p/'PRELAUNCH_AUTHORITY.json').read_text())
order=authority['requested_module_order']
assert order==['OneEightLow111ZeroNineFutureEntry','OneEightLow111ZeroPositiveMatchedReturn','OneEightLow111FourReturn']
assert authority['requested_processes_after_fresh_grant']==9 and authority['new_processes_allowed']==0
assert authority['reflected_joined_admission_binding']==pin((p/'REQUIRED_REFLECTED_ADMISSION.json').read_bytes())
assert authority['reflected_admission_validator_binding']==pin((p/'REFLECTED_ADMISSION_VALIDATOR.py').read_bytes())
assert authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':600,'wall_seconds':900,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}
assert review['approved_runner']==pin((p/'verify_serial_stages.py').read_bytes())
assert review['approved_inputs']==pin((p/'INPUT_BINDINGS.json').read_bytes())
assert review['approved_reflected_admission_validator']==authority['reflected_admission_validator_binding']
assert review['source_audit_changes']==0 and review['maximum_new_processes']==9
grant={'schema':198,'status':'ROOT_ENABLED_THREE_DEPENDENT_MODULES','agent':516,'fence':8,'task':task,'checked_at_unix_ms':now,'active_native_processes':active,
'prior_column_seconds':None,'known_prior_lower_bound_seconds':'3177.7673942729926','exact_cumulative_cost_known':False,'interrupted_session':70705,'interrupted_status':'INTERRUPTED_UNKNOWN','actual_old_native_count':None,'unquantified_remainder_retained':True,
'preparation':prep,'preparation_readback_binding':pin((p/'LIBRARY_PREPARATION_READBACK.json').read_bytes()),
'independent_serial_peer':review['independent_serial_control_review_binding'],'independent_transport_peer':review['independent_library_transport_review_binding'],
'source_commit':authority['source_commit'],'source_readback':authority['source_readback'],'authorized_module_order':order,'source_compile_processes_allowed':3,'official_replay_processes_allowed':3,'full_literal_audit_processes_allowed':3,'new_object_generation_allowed':3,'maximum_new_processes':9,
'physical_revalidation':'Exact48 admitted inputs,1476 runtime rows and6 unchanged source/audit bodies checked by current Root streamed custody receipt.',
'retained_closed_sessions':[56324,54148,45161,36692,50425],'accepted_reflected_component_reused_without_native_repeat':True,
'reflected_joined_admission_binding':authority['reflected_joined_admission_binding'],'reflected_admission_validator_binding':authority['reflected_admission_validator_binding'],
'headten_joined_admission_binding':pin((p/'REQUIRED_HEADTEN_ADMISSION.json').read_bytes()),
'current_physical_binding':pin((p/'ROOT_CURRENT_PHYSICAL_BINDING.json').read_bytes()),
'limits':authority['limits'],'original153_hard_disabled':True,'canonical_pool_admission':False,'accepted_parent_stage_repeats':0,'current_continuation_native_runs_before_grant':0,'source_audit_changes':0,'P196':'UNDECIDED; all7 original obligations OPEN'}
grant['prior_preflight_failure']={'status':'PRE_NATIVE_CONTROLLER_REJECTION_RETAINED','native_stages_started':0,'activation_consumed':False,'failure_custody_binding':pin((r/'prelaunch_failure01/FAILURE_CUSTODY.json').read_bytes()),'original_grant':json.loads((r/'prelaunch_failure01/GRANT_PUBLICATION.json').read_text()),'actual_launch':json.loads((r/'prelaunch_failure01/LAUNCH_RECEIPT.json').read_text()),'actual_terminal':json.loads((r/'prelaunch_failure01/NATIVE_TERMINAL.json').read_text()),'stderr':(r/'prelaunch_failure01/NATIVE_STDERR.log').read_text(),'fix':'Only correct Root ledger status to unchanged runner required literal; renew actual task and rebuild bound grant. Source/runner unchanged.'}
save('ROOT_GRANT_DATA.json',grant)
authority.update(status='ROOT_ENABLED_LIBRARY_READBACK_STILL_REQUIRED',native_enabled=True,task=task,authorized_module_order=order,new_processes_allowed=9,root_review_complete=True,column_ledger_serialization_review_complete=True,runtime_hosting_review_complete=True,resource_change_review_complete=True,prior_consumed_seconds=None,column_ledger_binding=pin((p/'LATE_COLUMN_LEDGER.json').read_bytes()),root_control_review_binding=pin((p/'ROOT_CURRENT_CONTROL_REVIEW.json').read_bytes()),task_snapshot_binding=pin((p/'CURRENT_TASK_SNAPSHOT.json').read_bytes()),root_grant_data_binding=pin((p/'ROOT_GRANT_DATA.json').read_bytes()),headten_joined_admission_binding=pin((p/'REQUIRED_HEADTEN_ADMISSION.json').read_bytes()))
save('PRELAUNCH_AUTHORITY.json',authority)
files={str(f.relative_to(p)):pin(f.read_bytes()) for f in sorted(p.rglob('*')) if f.is_file()}
changed={k for k,v in previous['files'].items() if files[k]!=v};added=set(files)-set(previous['files'])
assert changed=={'PRELAUNCH_AUTHORITY.json','CURRENT_TASK_SNAPSHOT.json','LATE_COLUMN_LEDGER.json','ROOT_CURRENT_CONTROL_REVIEW.json'}
assert added=={'LIBRARY_PREPARATION_READBACK.json','ROOT_GRANT_DATA.json'}
manifest={'schema':'p196-library-prelaunch-payload-v1','kind':'ENABLED_PRELAUNCH_GRANT','agent':516,'git_transport_used':False,'P196':'UNDECIDED','files':files}
out=Path('/workspace/scratch/P196_Root516_Three_Dependent_Modules_Grant198_Repair01.zip');assert not out.exists()
with zipfile.ZipFile(out,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for name in sorted(files):
  info=zipfile.ZipInfo(name,(2000,1,1,0,0,0));info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED;z.writestr(info,(p/name).read_bytes())
 z.writestr('LIBRARY_PAYLOAD_MANIFEST.json',json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(out) as z:assert z.testzip() is None
result={'file':str(out),'binding':pin(out.read_bytes()),'payload_files':len(files),'changed':sorted(changed),'added':sorted(added),'task_expiresAt':task['expiresAt'],'authorized_new_stages':9,'native_started':0}
(r/'GRANT_ARCHIVE.json').write_text(json.dumps(result,indent=2)+'\n')
(r/'GRANT_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(result))
