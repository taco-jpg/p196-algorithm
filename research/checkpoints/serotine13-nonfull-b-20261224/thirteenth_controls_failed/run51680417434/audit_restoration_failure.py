from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,zipfile
root=Path('/workspace/scratch/4b38b451f007/nonfull_b_thirteenth_run51680417434');e=root/'evidence'
sha=lambda b:hashlib.sha256(b).hexdigest()
run=json.loads((root/'run_metadata.json').read_text());jobs=json.loads((root/'jobs_metadata.json').read_text());arts=json.loads((root/'artifact_metadata.json').read_text())
assert run['id']==51680417434 and run['head_sha']=='d5f55f6d918dc5eee6933b9f3c84e6d6604b85d1'
assert run['status']=='completed' and run['conclusion']=='failure' and run['run_attempt']==1
assert jobs[0]['id']==159754221728 and jobs[0]['status']=='completed' and jobs[0]['conclusion']=='failure'
art=next(x for x in arts if x['id']==17805479900);archive=root/'artifact17805479900.zip';zbytes=archive.read_bytes()
assert len(zbytes)==art['size_in_bytes']==2803912
assert sha(zbytes)=='7a17dc32da528be0d9dcf01592b14834f8c7dfd51644e83b5984fb19924e0dca'
assert art['digest']=='sha256:'+sha(zbytes) and art['workflow_run']['head_sha']==run['head_sha']
raw=(e/'receipt.json').read_bytes();r=json.loads(raw);praw=(e/'pins.json').read_bytes();p=json.loads(praw)
assert sha(praw)==r['pins_sha256']=='28802362fd24acb9f46493d6cc2f06a9fcc8ae8c3af7e0334d65c09a3aaea8ce'
assert r['runner_sha256']==sha((e/'frozen_packet/runner.py').read_bytes())=='a5bc8d059880f80c9a9c62763e3b2cd06f4ff195b3f4d2b97aa2e777da4125b4'
assert r['workflow_commit']==run['head_sha'] and str(r['workflow_run'])=='51680417434'
assert r['status']=='FAILED' and r['phase']=='accepted_research_identity'
assert r['error']=='ValueError: original research P196 dependencies are exact current accepted subset'
assert r['steps']==[] and r['modules']==[] and r['native_processes_started']==0
assert all(r[k]==0 for k in ['proof_module_compilations','mathematical_module_replays','imported_audit_compilations'])
assert not r['all_requested_module_gates_passed'] and not r['canonical_whole_project_pass']
assert len(p['prepared_files'])==94 and p['module_count']==13 and sum(len(x['audited_endpoints']) for x in p['modules'])==54
for name,digest in p['prepared_files'].items():assert sha((e/'frozen_packet'/name).read_bytes())==digest
with zipfile.ZipFile(archive) as z:
 names=[x.filename for x in z.infolist() if not x.is_dir()]
 assert len(names)==len(set(names))==310
 assert not any(x.startswith('candidate_objects/') for x in names)
 inventory=json.loads((root/'extraction_receipt.json').read_text())['members']
 assert set(names)=={x['path'] for x in inventory}
 for x in inventory:
  b=z.read(x['path']);assert len(b)==x['bytes'] and sha(b)==x['sha256']
  if x['extracted']:assert (e/x['path']).read_bytes()==b
oldpath=Path('/workspace/scratch/4b38b451f007/nonfull_b_twelfth_final_run51678333356/evidence/pins.json')
oldraw=oldpath.read_bytes();assert sha(oldraw)=='a1365cd38568b152b702b79d8b1a4a3280837c0c006d04e1e1cedca3e6fd6f59'
old=json.loads(oldraw);current={x['module']:x for x in p['dependencies']}
extra=[x for x in old['dependencies'] if x['module'] not in current]
assert {x['module'] for x in extra}=={'P196.Direct196Overflow.ZeroGapBValue','P196.Foundations.IncomingCarry'}
assert len(current)==91 and len(old['dependencies'])==93
assert all(current[x['module']]==x for x in old['dependencies'] if x['module'] in current)
report=dict(status='ORIGINAL_RESTORATION_FAILURE_DATA_AUDIT_PASSED',reviewed_at_utc=datetime.now(timezone.utc).isoformat(),run_id=51680417434,source_commit=run['head_sha'],artifact_id=17805479900,original_zip_sha256=sha(zbytes),receipt_sha256=sha(raw),pins_sha256=sha(praw),runner_sha256=r['runner_sha256'],aggregate_status='FAILED',phase=r['phase'],error=r['error'],new_native_processes_started=0,new_modules_accepted=0,original_source_inputs_checked=94,current_proof_closure_p196=91,original_job_p196=93,common_records_exact=91,unused_original_provenance_records=extra,no_new_mathematical_source_repair_required=True)
(root/'restoration_failure_review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],native_processes_started=0,accepted_modules=0,review_sha256=sha((root/'restoration_failure_review.json').read_bytes()),unused_provenance=[x['module'] for x in extra])))
