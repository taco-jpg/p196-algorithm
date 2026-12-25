"""Freeze actual failure evidence; no proof or verifier is executed."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent
ROOT='research/checkpoints/f86-physical-direct-activation-20261225/actual_51697741805_1'
def sha(b):return hashlib.sha256(b).hexdigest()
def js(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def pin(p):b=p.read_bytes();return {'bytes':len(b),'sha256':sha(b)}
bindings=json.loads((H/'ACTUAL_FAILURE_BINDINGS.json').read_bytes())
library=json.loads((H/'LIBRARY_READBACK.json').read_bytes())
assert library['status']=='PASS_FRESH_LIBRARY_BYTES_AND_XATTRS'
assert library['sha256']==bindings['archive_sha256']
outcome={**bindings,
    'status':'ACTUAL_PHYSICAL6_BUILD_FAILURE_FULL_ORIGINAL_ARTIFACT_PRESERVED',
    'supersedes_collection_status_only':'COLLECTION_PENDING.json',
    'original_collection_record_retained_unchanged':True,
    'Library':library,
    'original_transfer_exit_reconciled':json.loads((H/'ORIGINAL_TRANSFER_EXIT.json').read_bytes()),
    'post_reset_old_reference_failure':json.loads((H/'EXPIRED_REFERENCE_FAILURE.json').read_bytes()),
    'post_reset_recovery':json.loads((H/'DOWNLOAD_RECEIPT.json').read_bytes()),
    'source_repair_or_new_gate_performed_by_collector':False,
    'future_sparse_pilot_inactive':True,
    'canonical_gate_not_reexecuted':True,
    'old_expired_reference_HTTP_403_not_GitHub_API_rate_limit':True,
    'only_new_source_failure_observed':'P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage',
    'elaboration_sorryAx_is_failed_output_not_accepted_axiom':True}
(H/'OUTCOME.json').write_bytes(js(outcome))
bodies={};index=[];binary=[]
def put(path,raw,archive_member=None):
    text=raw.decode('utf-8');assert text.encode('utf-8')==raw
    assert path not in bodies and 'PRIVATE' not in path
    bodies[path]=text
    row={'path':path,'bytes':len(raw),'sha256':sha(raw),
         'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
    if archive_member is not None:row['original_archive_member']=archive_member
    index.append(row)
for p in sorted((H/'exact_members').rglob('*')):
    if not p.is_file():continue
    rel=p.relative_to(H/'exact_members').as_posix()
    if rel.startswith('original/'):continue
    if p.suffix=='.bundle':
        binary.append({'original_archive_member':rel,**pin(p),'preserved_in_original_Library_ZIP':True})
        continue
    put(ROOT+'/'+rel,p.read_bytes(),rel)
for old,new in [
    ('original/accepted_objects/FILE_MANIFEST.json','upstream_accepted_inventory.json'),
    ('original/acceptance_receipt.json','upstream_acceptance_receipt.json')]:
    put(ROOT+'/'+new,(H/'exact_members'/old).read_bytes(),old)
names=['OUTCOME.json','ACTUAL_FAILURE_BINDINGS.json','ACTUAL_ARCHIVE_AUDIT.json','ZIP_INVENTORY.json',
       'BUILD_DIAGNOSTIC_TAIL.log','LIBRARY_SAVE.json','LIBRARY_READBACK.json','LIBRARY_MATERIALIZATION_EXIT.json',
       'ORIGINAL_TRANSFER_EXIT.json','EXPIRED_REFERENCE_FAILURE.json','HTTP_403_OBSERVATION.json','DOWNLOAD_RECEIPT.json',
       'recover_original_bytes.py','transfer.stdout','transfer.stderr','audit_actual_artifact.py','bind_actual_failure.py',
       'freeze_evidence.py','ACTIVATION.json','PROFILE.json']
for name in names:put(ROOT+'/'+name,(H/name).read_bytes())
eindex={'schema':'p196-complete-failed-physical6-evidence-index-v1','status':'SOURCE_BYTES_AND_FAILURE_RECORDS_ONLY',
    'artifact':{'id':17813153587,'sha256':bindings['archive_sha256'],'bytes':bindings['archive_bytes'],'members':5533},
    'library':{'library_file_id':library['library_file_id'],'file_id':library['file_id'],'file_name':library['file_name'],'version':0},
    'binary_members_in_exact_original_ZIP':binary,'files':index,
    'private_signed_transfers_excluded':True,'old_import_objects_not_duplicated_in_Git':True,
    'new_proof_execution':False,'P196_resolved':False}
(H/'EVIDENCE_INDEX.json').write_bytes(js(eindex));put(ROOT+'/EVIDENCE_INDEX.json',js(eindex))
raw=json.dumps(bodies,ensure_ascii=False,separators=(',',':')).encode();(H/'EVIDENCE_BODY_MAP.json').write_bytes(raw)
print(json.dumps({'bodymap_sha256':sha(raw),'bodymap_bytes':len(raw),'files':len(bodies),
    'outcome':pin(H/'OUTCOME.json'),'index':pin(H/'EVIDENCE_INDEX.json'),'archive_preservation':library['library_file_id']}))
