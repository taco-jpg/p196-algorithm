#!/usr/bin/env python3
"""Preserve the exact failed pilot attempt as inert records; no proof execution."""
from pathlib import Path
import hashlib,json
P=Path('/tmp/f86_sparse_pilot_actual_51705040388')
R='research/checkpoints/f86-original-pilot-sparse-activation-20261225/actual_51705040388_1'
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(o):return (json.dumps(o,indent=2,sort_keys=True)+'\n').encode()
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':sha(b)}
payload={};origin={};seen={}
def add(rel,b,source=None,dedup=False):
 key=(sha(b),len(b))
 if dedup and key in seen:return seen[key]
 target=R+'/'+rel
 assert target not in payload
 payload[target]=b.decode('utf-8')
 if source is not None:origin[target]=source
 seen.setdefault(key,target)
 return target
binding=json.loads((P/'ACTUAL_FAILURE_BINDINGS.json').read_bytes())
assert binding['status']=='PASS_BINDING_OF_ACTUAL_SPARSE_PILOT_STACK_OVERFLOW_FAILURE'
meta=json.loads((P/'artifact_metadata.json').read_bytes())
lib=json.loads((P/'LIBRARY_READBACK.json').read_bytes())
inv=json.loads((P/'ZIP_INVENTORY.json').read_bytes())
assert lib['sha256']==meta['digest'][7:]
members={};binary=[]
for f in sorted((P/'exact_members').rglob('*')):
 if not f.is_file():continue
 member=f.relative_to(P/'exact_members').as_posix();b=f.read_bytes()
 row=inv['files'][member]
 assert sha(b)==row['sha256'] and len(b)==row['bytes']
 if member.endswith('.bundle'):
  binary.append({'member':member,**row,'preservation':'Exact original ZIP in Library','library_file_id':lib['library_file_id']})
  continue
 target=add('members/'+member,b,{'original_artifact_member':member},dedup=True)
 members[member]={'stored_path':target,**row}
local_names=[
 'ACTIVATION.json','PROFILE.json','WORKFLOW.yml','INDEPENDENT_CONTROL_REVIEW.json',
 'INPUT_PINS.json','TERMINAL_INPUT_PINS.json','artifact_metadata.json','job.log',
 'INITIAL_RUNS.json','FINAL_JOBS.json','POLL_001.json','POLL_005.json','POLL_006.json',
 'DOWNLOAD_RECEIPT.json','LIBRARY_SAVE.json','LIBRARY_READBACK.json','ACTUAL_ARCHIVE_AUDIT.json',
 'ACTUAL_FAILURE_BINDINGS.json','ZIP_INVENTORY.json','EXTRACTED_MEMBERS.json',
 'AUDITOR_PREPARATION.json','ACQUISITION_PREPARATION.json','auditor_scope_delta.patch',
 'audit_actual_artifact.py','audit_failure_bindings.py','acquire_original_artifact.py','freeze_failure_evidence.py']
for name in local_names:
 add('collector/'+name,(P/name).read_bytes(),{'local_evidence_file':str(P/name)},dedup=True)
for f in sorted((P/'collector_history').rglob('*')):
 if f.is_file():add('collector_history/'+f.relative_to(P/'collector_history').as_posix(),f.read_bytes(),{'local_evidence_file':str(f)},dedup=True)
add('ORIGINAL_MEMBER_BINDINGS.json',dump({'artifact_id':meta['id'],'artifact_sha256':meta['digest'][7:],'files':members,'alias_storage_is_byte_exact':True,'archive_only_binary_members':binary}))
finish=json.loads((P/'exact_members/round_0001/verification_exit.json').read_bytes())
source=json.loads((P/'exact_members/round_0001/source_receipt.json').read_bytes())
outcome={
 'status':'ACTUAL_ORIGINAL_SPARSE_PILOT_STACK_OVERFLOW_NO_ACCEPTANCE',
 'run_id':51705040388,'job_id':159835321431,'attempt':1,
 'bootstrap':'f49d74883cb362c5d7599e82d9c456ac17f4f7e0',
 'branch':'research/f86-original-pilot-sparse-20261225',
 'profile_sha256':'e63eb4b73d5b82632f066075974913e7d6cc35c1928c85fb5b6c9521c90f79bb',
 'activation_sha256':'b02c889299412e74ef803f17f55caf4b6f8dfe7537a2763fc85a7de69515b100',
 'original_artifact':meta,'local_original_zip':json.loads((P/'DOWNLOAD_RECEIPT.json').read_bytes())['destination'],
 'Library':lib,'actual_archive_audit':pin(P/'ACTUAL_ARCHIVE_AUDIT.json'),
 'actual_failure_binding':pin(P/'ACTUAL_FAILURE_BINDINGS.json'),
 'prepared_source_receipt':source,'prepared_source_is_not_accepted':True,
 'official':{'command':finish['command'],'exit_code':finish['exit_code'],'elapsed_seconds':finish['elapsed_seconds'],'timed_out':finish['timed_out'],'termination_reason':finish['termination_reason'],'report':pin(P/'exact_members/round_0001/verification.json'),'exit_receipt':pin(P/'exact_members/round_0001/verification_exit.json'),'output':pin(P/'exact_members/processes/official_verify/output.log'),'rules':'passed','build':'failed','kernel_replay':'not_reached','axioms':'not_reached','full_internal_Lake_output_available':finish['full_internal_Lake_output_available']},
 'actual_Lean_exit_code_from_original_log':134,
 'actual_diagnostic':'Stack overflow detected. Aborting.',
 'pilot_process':binding['pilot_process'],'resource_limits':finish['lean_limits'],
 'selected_sources':binding['selected_sources'],'selected_module_count':4,'selected_endpoint_count':1,
 'data_module_build_messages_observed':['Periods','Phase129','Phase130'],
 'data_build_messages_are_not_official_acceptance':True,
 'old_import_modules_unchanged':345,'required_old_import_modules':110,
 'old_ledger_entries_unchanged':237,'new_ledger_modules':[],
 'new_acceptance_receipt':False,'new_accepted_export':False,
 'actual_source_bundle':binary,
 'original_monolithic_failed_run':51694975728,'original_monolithic_failure_retained':True,
 'single_original_acquisition':True,'Library_fresh_readback_complete':True,
 'new_Lean_or_query_execution_by_collector':False,'identical_retry_authorized':False,
 'numerical_checkB_equations_discharged':False,'P196_resolved':False}
add('OUTCOME.json',dump(outcome))
index={'schema':'p196-original-artifact-evidence-index-v1','status':'EXACT_FAILURE_EVIDENCE_FROZEN_PENDING_GIT_READBACK','root':R,'files':{k:{'sha256':sha(v.encode()),'bytes':len(v.encode()),'origin':origin.get(k)} for k,v in sorted(payload.items())},'original_archive_id':17817236795,'original_archive_sha256':meta['digest'][7:],'original_archive_members':inv['member_count'],'original_member_bindings':len(members),'archive_only_binary_members':binary,'P196_resolved':False}
add('EVIDENCE_INDEX.json',dump(index))
raw=dump(payload)
for name,data in [('EVIDENCE_BODY_MAP.json',raw),('EVIDENCE_INDEX.json',dump(index)),('OUTCOME.json',dump(outcome))]:
 with (P/name).open('xb') as f:f.write(data)
git_rows={k:{'sha1':hashlib.sha1(('blob '+str(len(v.encode()))).encode()+b'\0'+v.encode()).hexdigest(),'sha256':sha(v.encode()),'bytes':len(v.encode())} for k,v in payload.items()}
with (P/'EVIDENCE_GIT_BINDINGS.json').open('xb') as f:f.write(dump(git_rows))
print(json.dumps({'payload_files':len(payload),'body_map':{'sha256':sha(raw),'bytes':len(raw)},'outcome':pin(P/'OUTCOME.json'),'index':pin(P/'EVIDENCE_INDEX.json'),'original_members':inv['member_count'],'bundle_bytes':binary[0]['bytes']}))

