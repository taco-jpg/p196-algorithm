#!/usr/bin/env python3
"""Bind the original failed pilot receipts; no retained code is executed."""
from pathlib import Path
import hashlib,json,zipfile
P=Path('/tmp/f86_sparse_pilot_actual_51705040388')
A=Path('/home/agent/f86_sparse_pilot_artifact_51705040388/P196_Original_Sparse_Pilot_51705040388_Original_Artifact.zip')
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(p):
 b=p.read_bytes();return {'sha256':sha(b),'bytes':len(b)}
def obj(n):return json.loads((P/'exact_members'/n).read_bytes())
c=json.loads((P/'ACTIVATION.json').read_bytes())
p=json.loads((P/'PROFILE.json').read_bytes())
inv=json.loads((P/'ZIP_INVENTORY.json').read_bytes())
report=obj('round_0001/verification.json');source=obj('round_0001/source_receipt.json')
finish=obj('round_0001/verification_exit.json');compare=obj('IMPORT_COMPARE_AFTER.json')
intent=obj('RUN_INTENT.json');failure=obj('FAILURE.json');restored=obj('IMPORT_RESTORE.json')
own={m:r['sha256'] for m,r in p['source_modules'].items()}
assert len(own)==4 and set(report['requested_build_modules'])==set(own)
assert report['status']=='failed' and report['errors']==['lake build failed']
assert report['mode']=='changed' and report['base']==c['source_equivalent_base']=='2330d30ef6ed6e7baf95035ad86601f364eaec0b'
assert source['bootstrap']=='f49d74883cb362c5d7599e82d9c456ac17f4f7e0'
assert source['commit']==finish['source_commit']==report['source_commit']=='b7e3a3cdb74464a96f040c8048e9c474751589de'
assert report['toolchain']=='leanprover/lean4:v4.19.0'
assert report['verification_script_sha256']==c['policy']['tools/verify.py']['sha256']
assert report['verification_support_sha256']['lean_source.py']==c['policy']['tools/lean_source.py']['sha256']
assert set(report['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert report['phases']['rules']['status']=='passed'
assert report['phases']['build']['status']=='failed'
assert 'kernel_replay' not in report['phases'] and 'axioms' not in report['phases']
assert not report.get('endpoint_audits')
assert all(report['source_modules_sha256'][m]==h for m,h in own.items())
assert finish['exit_code']==1 and finish['timed_out'] is False and finish['termination_reason'] is None
assert finish['lean_limits']=={'rss_bytes':8589934592,'wall_seconds':1200}
assert finish['command']==['python3','tools/verify.py','--changed',report['base'],'--report-json','/home/runner/work/_temp/f86-sparse-incremental/round_0001/verification.json']
assert finish['operation']=='official_verify' and finish['retry_permitted'] is False
assert finish['elapsed_seconds']==426.1590459
log=(P/'exact_members/processes/official_verify/output.log').read_bytes()
assert len(log)==finish['log_bytes'] and sha(log)==finish['log_sha256']
assert (P/'exact_members/processes/official_verify/exit_receipt.json').read_bytes()==(P/'exact_members/round_0001/verification_exit.json').read_bytes()
text=log.decode()
assert 'Stack overflow detected. Aborting.' in text and 'error: Lean exited with code 134' in text
assert 'Stack overflow detected. Aborting.' in report['phases']['build']['diagnostic_tail']
assert compare=={'after_official_verification':True,'new_ledger_modules':[],'old_import_modules':345,'old_ledger_entries':237,'status':'OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED'}
assert len(restored['preserved_modules'])==345 and len(restored['required_modules'])==110
assert intent['configuration_sha256']==pin(P/'ACTIVATION.json')['sha256']
assert intent['official_verify_invocations_maximum']==1 and intent['separate_full_build'] is False
assert failure['identical_retry_authorized'] is False
assert obj('ORIGINAL_ARTIFACT_AFTER.json')['unchanged'] is True
assert 'acceptance_receipt.json' not in inv['files'] and 'COMPLETE.json' not in inv['files']
assert not any(n.startswith('accepted_objects/') for n in inv['files'])
bundle=obj('round_0001/bundle_receipt.json')
assert bundle['prerequisite']==report['base'] and bundle['head']==source['commit']
assert pin(P/'exact_members/round_0001/checked_source.bundle')=={'sha256':bundle['sha256'],'bytes':bundle['bytes']}
pilot=[r for r in finish['lean_processes'] if any(v.endswith('/Pilot129.lean') for v in r['command'])]
assert len(pilot)==1 and pilot[0]['peak_rss_bytes']<finish['lean_limits']['rss_bytes']
for name in ['Periods','Phase129','Phase130']:
 assert 'Built P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.'+name in text
with zipfile.ZipFile(A) as z:
 old=json.loads(z.read('original/accepted_objects/FILE_MANIFEST.json'))
 assert sha(z.read('original/accepted_objects/FILE_MANIFEST.json'))==c['upstream']['manifest']['sha256']
 assert len(old['P196_import_closure'])==345
 assert len(json.loads(z.read('original/accepted_objects/lean/.lake/kernel-replay-ok.json')))==237
 rows={r['module']:r for r in old['P196_import_closure']}
 assert set(restored['preserved_modules'])==set(rows)
 assert all(restored['keys'][m]==r['official_replay_key'] for m,r in rows.items())
result={
 'status':'PASS_BINDING_OF_ACTUAL_SPARSE_PILOT_STACK_OVERFLOW_FAILURE',
 'run_id':51705040388,'job_id':159835321431,'attempt':1,'bootstrap':source['bootstrap'],
 'prepared_source_commit':source['commit'],'prepared_source_tree':source['tree'],
 'official_exit_code':1,'official_elapsed_seconds':finish['elapsed_seconds'],
 'actual_Lean_exit_code_from_original_log':134,'actual_diagnostic':'Stack overflow detected. Aborting.',
 'timed_out':False,'termination_reason':None,'memory_guard_kill_recorded':False,
 'pilot_process':pilot[0],'resource_limits':finish['lean_limits'],
 'full_internal_Lake_output_available':finish['full_internal_Lake_output_available'],
 'original_output_is_complete_capture_but_Lake_internal_tail_only':True,
 'selected_sources':own,'selected_module_count':4,'selected_endpoint_count':1,
 'rules_status':'passed','build_status':'failed','official_kernel_replay_phase_reached':False,
 'endpoint_axiom_audit_phase_reached':False,'new_acceptance_receipt':False,'new_accepted_export':False,
 'data_module_build_messages_observed':['Periods','Phase129','Phase130'],
 'data_build_messages_are_not_official_acceptance':True,
 'old_import_modules_unchanged':345,'old_ledger_entries_unchanged':237,'new_ledger_modules':[],
 'required_old_import_modules':110,
 'source_bundle':bundle,'receipt_hashes':{n:pin(P/'exact_members'/n) for n in ['FAILURE.json','round_0001/source_receipt.json','round_0001/verification.json','round_0001/verification_exit.json','processes/official_verify/output.log','IMPORT_RESTORE.json','IMPORT_COMPARE_AFTER.json']},
 'archive_audit':pin(P/'ACTUAL_ARCHIVE_AUDIT.json'),'Library_readback':pin(P/'LIBRARY_READBACK.json'),
 'identical_retry_authorized':False,'new_proof_query_or_predicate_execution_by_collector':False,
 'numerical_checkB_discharged':False,'P196_resolved':False}
raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
with (P/'ACTUAL_FAILURE_BINDINGS.json').open('xb') as f:f.write(raw)
print(json.dumps({'path':str(P/'ACTUAL_FAILURE_BINDINGS.json'),'sha256':sha(raw),'bytes':len(raw)}))

