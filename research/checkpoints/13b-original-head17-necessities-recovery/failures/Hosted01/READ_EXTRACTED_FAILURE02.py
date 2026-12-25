from pathlib import Path, PurePosixPath
import json, hashlib, zipfile, re, time
root=Path('/tmp/p196_audit_original_head17_failed01')
def sha(b): return hashlib.sha256(b).hexdigest()
def load(p): return json.loads((root/p).read_text())
def save(p,v):
 b=(json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
 q=root/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 return {'path':p,'sha256':sha(b),'bytes':len(b)}
expected=load('EXPECTED.json')
inp=load('INPUTS_FROM_GIT.json')
start=time.monotonic()
members={}
payload={}
# The original first pass already read every ZIP member and verified extraction byte equality.
# Resume only from those exact extracted files; do not open or download the ZIP again.
for q in sorted((root/'original').rglob('*')):
 if q.is_file():
  name=q.relative_to(root/'original').as_posix();data=q.read_bytes()
  payload[name]=data;members[name]={'sha256':sha(data),'bytes':len(data)}
assert len(members)==94
report=json.loads(payload['verification.json'])
wrap=json.loads(payload['wrapper_receipt.json'])
assert payload['inputs.json']==(root/'INPUTS_FROM_GIT.json').read_bytes()
assert report['source_commit']==expected['source_commit'] and report['base']==expected['base']
assert report['status']=='failed'
assert report['phases']['rules']['status']=='passed'
assert report['phases']['build']['status']=='failed'
assert report['phases']['build']['returncode']==1
assert set(report['phases'])=={'rules','build'}
assert report['errors']==['lake build failed']
assert sorted(report['requested_build_modules'])==sorted(expected['target_modules'])
assert report['requested_audit_projects']==['OriginalHead17Necessities']
assert report['allowed_axioms']==['Classical.choice','Quot.sound','propext']
assert report['toolchain']=='leanprover/lean4:v4.19.0'
assert report['kernel_replay_batch_size']==1
assert report['verification_script_sha256']==expected['policy']['tools/verify.py']
assert report['verification_support_sha256']['lean_source.py']==expected['policy']['tools/lean_source.py']
assert wrap['status']=='NOT_ACCEPTED' and wrap['exit_code']==1
assert wrap['cpu_affinity']==[0] and wrap['virtual_memory_limit_bytes']==8589934592
assert wrap['per_process_cpu_limit_seconds']==1200
assert wrap['per_native_process_wall_limit_seconds']==1210
assert wrap['whole_gate_wall_limit_seconds']==19500
assert wrap['official_verifier_sha256']==expected['policy']['tools/verify.py']
assert wrap['official_report_sha256']==members['verification.json']['sha256']
assert wrap['log_sha256']==members['verification.log']['sha256']
source_pins={}
rsource=report['source_modules_sha256']
assert len(rsource)>=78
for mod,pin in expected['source_closure'].items():
 name='source/'+pin['path']
 assert members[name]['sha256']==pin['sha256']
 rp=rsource[mod]
 assert (rp['sha256'] if isinstance(rp,dict) else rp)==pin['sha256']
 source_pins[mod]={'path':pin['path'],**members[name]}
assert len(source_pins)==78
assert {n for n in payload if n.startswith('source/')}=={'source/'+p['path'] for p in expected['source_closure'].values()}
objects={}
for mod in expected['target_modules']:
 o=wrap['objects'][mod]
 assert o['object_exists'] is False
 assert o['source_sha256']==source_pins[mod]['sha256']
 objects[mod]=o
assert not any(n.endswith('.olean') for n in payload)
present_scaffold={}
prefix='research/checkpoints/13b-original-head17-necessities-recovery/'
for name,data in payload.items():
 if prefix+name in inp['file_sha256']:
  assert sha(data)==inp['file_sha256'][prefix+name]
  present_scaffold[name]=sha(data)
log=payload['verification.log'].decode()
errors=list(dict.fromkeys(re.findall(r'^error: (.*?\.lean):(\d+):(\d+): ([^\n]+)',log+'\n'+report['phases']['build']['diagnostic_tail'],re.M)))
diagnostic={'errors':[{'path':x,'line':int(y),'column':int(z),'message':m} for x,y,z,m in errors],
 'build_modules_failed':expected['target_modules'],'target_object_status':objects,
 'replay_phase':'UNREACHED','official_axiom_audit_phase':'UNREACHED',
 'printed_sorryAx':'Failed elaboration output only; no accepted endpoint inventory.',
 'source_cause_inference':None}
assert errors and {x.rsplit('/',1)[-1] for x,_,_,_ in errors}=={'Second.lean','OddSecondThird.lean'}
pins={}
pins['MEMBER_SHA256.json']=save('MEMBER_SHA256.json',members)
pins['SOURCE_BINDINGS.json']=save('SOURCE_BINDINGS.json',source_pins)
pins['DIAGNOSTIC.json']=save('DIAGNOSTIC.json',diagnostic)
evidence={}
for p in ['original_evidence/job.log','original_evidence/job_status.json','original_evidence/artifact_api.json','EXPECTED.json','INPUTS_FROM_GIT.json']:
 b=(root/p).read_bytes();evidence[p]={'sha256':sha(b),'bytes':len(b)}
intake={'schema':1,'status':'PASS_ACTUAL_FAILED_ARTIFACT_BYTE_BINDING','mathematical_status':'NOT_ACCEPTED',
 'run_id':expected['run_id'],'job_id':expected['job_id'],'source_commit':expected['source_commit'],
 'artifact':{k:expected[k] for k in ['artifact_id','file_id','archive_name','archive_sha256','archive_bytes']},
 'github_artifact_downloads':1,'complete_member_passes':1,
 'members':94,'sources':78,'official_report_total_source_identities':len(rsource),'selected_source_identities':78,'validation_resume_from_extracted_files_only':True,'reader_correction':'First byte pass completed extraction, then an incorrect report-total-count assertion failed. The official report includes the whole repository; this resume verifies all 78 selected identities without reopening the archive.','target_objects_absent':objects,
 'source_pins':source_pins,'present_scaffold_pins':present_scaffold,'original_files':{k:members[k] for k in ['verification.json','verification.log','wrapper_receipt.json','inputs.json','input_check.json','native_process_watchdog.json']},
 'external_evidence':evidence,'generated_metadata':pins,'byte_reader_seconds':time.monotonic()-start,
 'no_compiler_replay_query_or_source_function_execution':True}
selected=dict(report)
selected['source_modules_sha256']={m:rsource[m] for m in expected['source_closure']}
selected['_projection']={'original_report':members['verification.json'],'total_original_source_identities':len(rsource),'selected_count':78,'omitted_identities':len(rsource)-78,'full_original_report_retained':'original/verification.json and original ZIP','all_other_original_fields_unchanged':True}
save('REPORT_SELECTED.json',selected)
ipin=save('ACTUAL_FAILED_ARTIFACT_INTAKE.json',intake)
manifest={'schema':1,'status':'NOT_ACCEPTED_ORIGINAL_FAILURE_PRESERVED','source_commit':expected['source_commit'],
 'base':expected['base'],'run_id':expected['run_id'],'job_id':expected['job_id'],'seconds':wrap['seconds'],
 'artifact':intake['artifact'],'actual_byte_intake':ipin,
 'input_sha256':members['inputs.json']['sha256'],'source_modules':source_pins,
 'target_modules':objects,'original_report':members['verification.json'],'original_log':members['verification.log'],
 'original_wrapper':members['wrapper_receipt.json'],'diagnostic':pins['DIAGNOSTIC.json'],
 'rules':'PASS','build':'FAILED','official_replay':'UNREACHED','official_axiom_audit':'UNREACHED',
 'error_scope':'Two new target modules; arithmetic tactic failures at the recorded original source locations.',
 'no_unproved_endpoint_accepted':True,'resource_settings_unchanged':True,'policy':expected['policy'],
 'original_failed_sources_preserved_in_source_tree_and_packet':True,'P196_verdict':'UNRESOLVED'}
mpin=save('FAILURE_MANIFEST.json',manifest)
print(json.dumps({'status':intake['status'],'manifest':mpin,'intake':ipin,'members':94,'sources':78,'errors':diagnostic['errors'],'report':members['verification.json'],'log':members['verification.log'],'wrapper':members['wrapper_receipt.json']},ensure_ascii=False))
