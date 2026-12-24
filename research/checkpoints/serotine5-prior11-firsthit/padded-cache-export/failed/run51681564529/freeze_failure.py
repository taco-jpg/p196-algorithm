#!/usr/bin/env python3
"""Freeze the sole original failed copy-export intake without another action."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
INTAKE=ROOT.parent
def read(p):return json.loads(Path(p).read_text())
def pin(p):
 raw=Path(p).read_bytes()
 return {'local_path':str(p),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
         'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
result=read(ROOT/'observed_intake/original/result.json')
outcome=read(ROOT/'observed_intake/original/workflow_outcome.json')
receipt=read(ROOT/'observed_intake/intake_receipt.json')
observed=read(ROOT/'observed_intake/observed_members.json')
binding=read(ROOT/'binding.actual.json')
log=(ROOT/'original_job.log').read_text()
expected='Failed to restore cache entry. Exiting as fail-on-cache-miss is set. Input key: '+result['expected_cache_key']
assert expected in log
assert len(observed)==12 and result['accepted_transport'] is False and result['accepted_modules']=={}
assert receipt['historical_transport_validated'] is False and receipt['accepted_modules']=={}
assert result['cache_restore']['restore_outcome']=='failure' and result['cache_restore']['cache_hit']==result['cache_restore']['matched_key']==''
assert not any(n.endswith(('.olean','.trace')) for n in observed)
files={'original-artifact.zip':pin(ROOT/'original-export-51681564529.zip'),
       'original_job.log':pin(ROOT/'original_job.log'),
       'metadata/binding.actual.json':pin(ROOT/'binding.actual.json'),
       'intake/materialization_receipt.json':pin(ROOT/'materialization_receipt.json'),
       'intake/intake_execution.json':pin(ROOT/'intake_execution.json'),
       'intake/intake_receipt.json':pin(ROOT/'observed_intake/intake_receipt.json'),
       'intake/observed_members.json':pin(ROOT/'observed_intake/observed_members.json'),
       'intake/export_intake.py':pin(INTAKE/'export_intake.py'),
       'intake/independent_source_review.json':pin(INTAKE/'independent_source_review.json'),
       'intake/read_blob_chunk.py':pin(INTAKE.parent.parent/'runs/51675628732/read_blob_chunk.py'),
       'freeze_failure.py':pin(Path(__file__))}
for name,p in observed.items():
 entry=pin(ROOT/'observed_intake/original'/name)
 assert entry['bytes']==p['bytes'] and entry['sha256']==p['sha256']
 files['original/'+name]=entry
assert files['original-artifact.zip']['git_blob']=='09b8dbe57913053dadd9a195c3e90a8dcd8da059'
assert files['intake/export_intake.py']['sha256']=='6416b036f78b51f40df7946d17dee494bb4a2d875b67620163f4ef72f4ed3137'
manifest={'schema':'p196-original-failed-copy-export-preservation-v1',
 'status':'ORIGINAL_EXACT_CACHE_MISS_PRESERVED_NO_ACCEPTED_OBJECTS',
 'source_commit':binding['source_commit'],'workflow_run':binding['workflow_run'],
 'workflow_attempt':binding['workflow_attempt'],'workflow_job':binding['workflow_job'],
 'artifact_id':binding['artifact']['id'],'artifact_digest':binding['artifact']['digest'],
 'original_artifact_members':12,'files':files,
 'actual_result':result,'actual_workflow_outcome':outcome,
 'exact_restore_log_message':expected,'miss_cause':'NOT_ESTABLISHED',
 'api_restore_step_conclusion':'success','actual_restore_outcome':'failure',
 'normalized_step_explanation':'The action used continue-on-error; the original exporter records the failure outcome.',
 'accepted_modules':{},'carrier_created':False,'new_mathematical_credit':False,
 'root_owned_github_downloads':1,'local_materializations':1,'actual_intake_calls':1,
 'native_proof_calls':0,'same_key_retry_requests':0,'private_download_url_excluded':True,
 'publication_note':'Reuse the already published original ZIP blob and existing frozen input/report/control blobs. No private URL file is selected.'}
(ROOT/'publication_manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':manifest['status'],'files':len(files),'manifest':pin(ROOT/'publication_manifest.json'),'original_zip':files['original-artifact.zip'],'accepted_modules':0},sort_keys=True))
