"""Bind retained failed-run bytes without any Lean or predicate execution."""
import hashlib, json
from pathlib import Path
H=Path(__file__).resolve().parent
E=H/'exact_members'
def sha(b):return hashlib.sha256(b).hexdigest()
def obj(p):return json.loads(p.read_bytes())
def pin(p):return {'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size}
cfg=obj(H/'ACTIVATION.json');profile=obj(H/'PROFILE.json')
inventory=obj(H/'ZIP_INVENTORY.json');report=obj(E/'round_0001/verification.json')
finish=obj(E/'round_0001/verification_exit.json');source=obj(E/'round_0001/source_receipt.json')
own={m:r['sha256'] for m,r in profile['source_modules'].items()}
assert inventory['archive_sha256']=='5b32b5d392a96210a9fcf88024b45f527e2ddd36aeb5e30a935e3b1da610d701'
assert inventory['archive_bytes']==117507794 and inventory['member_count']==5533
assert len(own)==6 and profile['endpoint_count']==30
assert source['bootstrap']=='c9333b0fdea035eabf40c6db0df51f4171369128'
assert source['base']==report['base']==cfg['source_equivalent_base']=='0f1cfc3e9b4e5cb014e4339559655f3636ccf750'
assert source['commit']==report['source_commit']==finish['source_commit']=='8316193694c7cf5407c6989c0ac403ec2a1066f8'
assert source['tree']=='f057d5a6334937a9cf2934b2920673aa339b1b63'
assert report['mode']=='changed' and report['status']=='failed'
assert report['phases']['rules']['status']=='passed'
assert report['phases']['build']['status']=='failed' and report['phases']['build']['returncode']==1
assert 'kernel_replay' not in report['phases'] and 'axioms' not in report['phases']
assert set(report['requested_build_modules'])==set(own)
assert all(report['source_modules_sha256'][m]==s for m,s in own.items())
material={'modules':report['source_modules_sha256'],'registry':report['registry_sha256'],'toolchain':report['toolchain']}
assert sha(json.dumps(material,sort_keys=True).encode())==report['source_tree_sha256']
assert finish['exit_code']==1 and finish['timed_out'] is False and finish['termination_reason'] is None
assert finish['operation']=='official_verify' and finish['full_internal_Lake_output_available'] is False
assert finish['command'][:4]==['python3','tools/verify.py','--changed',source['base']]
assert finish['command'][4]=='--report-json' and finish['command'][5].endswith('/round_0001/verification.json')
log=E/'processes/official_verify/output.log'
assert pin(log)=={'sha256':finish['log_sha256'],'bytes':finish['log_bytes']}
assert (E/'round_0001/verification_exit.json').read_bytes()==(E/'processes/official_verify/exit_receipt.json').read_bytes()
bundle=obj(E/'round_0001/bundle_receipt.json')
assert pin(E/'round_0001/checked_source.bundle')=={'sha256':bundle['sha256'],'bytes':bundle['bytes']}
assert not any(n in inventory['files'] for n in ['COMPLETE.json','acceptance_receipt.json','accepted_objects/FILE_MANIFEST.json'])
old=E/'original/accepted_objects/FILE_MANIFEST.json'
assert pin(old)=={k:cfg['upstream']['manifest'][k] for k in ['sha256','bytes']}
old_modules=obj(old)['P196_import_closure'];restore=obj(E/'IMPORT_RESTORE.json');compare=obj(E/'IMPORT_COMPARE_AFTER.json')
assert len(old_modules)==339 and len(restore['preserved_modules'])==339 and len(restore['required_modules'])==157
assert compare['status']=='OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED'
assert compare['old_import_modules']==339 and compare['new_ledger_modules']==[] and compare['after_official_verification'] is True
assert obj(E/'ORIGINAL_ARTIFACT_AFTER.json')['unchanged'] is True
diagnostic=report['phases']['build']['diagnostic_tail'].encode()
assert (H/'BUILD_DIAGNOSTIC_TAIL.log').read_bytes()==diagnostic
actual_errors=[line for line in diagnostic.decode().splitlines() if line.startswith('error:')]
assert all('SparseCoverage.lean' in line or line in ['error: Lean exited with code 1','error: build failed'] for line in actual_errors)
for line in [54,82,101,107]:assert f'SparseCoverage.lean:{line}:' in diagnostic.decode()
result={'schema':'p196-authenticated-physical6-actual-failure-v1','status':'PASS_AUTHENTICATED_ACTUAL_LEAN_BUILD_FAILURE_NO_NEW_ACCEPTANCE',
    'run_id':51697741805,'job_id':159811448621,'bootstrap':source['bootstrap'],'source_commit':source['commit'],'source_tree':source['tree'],
    'artifact_id':17813153587,'archive_sha256':inventory['archive_sha256'],'archive_bytes':inventory['archive_bytes'],'all_archive_members_authenticated':5533,
    'official_command':finish['command'],'official_exit_code':1,'official_elapsed_seconds':finish['elapsed_seconds'],'timed_out':False,'termination_reason':None,
    'full_internal_Lake_output_available':False,'actual_Lean_diagnostics':actual_errors,'report_errors':report['errors'],
    'kernel_replay_performed':False,'new_endpoint_acceptance':False,'new_modules_accepted':False,'new_export_present':False,'source_modules':own,
    'old_imports_unchanged':339,'required_old_imports':157,'new_ledger_modules':[],
    'receipt_files':{p:pin(E/p) for p in ['round_0001/verification.json','round_0001/verification_exit.json','round_0001/source_receipt.json','round_0001/bundle_receipt.json','FAILURE.json','IMPORT_COMPARE_AFTER.json','processes/official_verify/output.log']},
    'diagnostic_tail':pin(H/'BUILD_DIAGNOSTIC_TAIL.log'),'source_bundle':pin(E/'round_0001/checked_source.bundle'),
    'archive_auditor_actual_source':pin(H/'audit_actual_artifact.py'),'binding_auditor_source':pin(Path(__file__)),
    'new_Lean_runs_by_collector':0,'new_verifier_runs_by_collector':0,'new_native_queries':0,'identical_retry_performed':False,'P196_resolved':False}
raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();(H/'ACTUAL_FAILURE_BINDINGS.json').write_bytes(raw)
print(json.dumps({'status':result['status'],'receipt_sha256':sha(raw),'bytes':len(raw),'source_bundle':result['source_bundle'],'official_log':pin(log)}))
