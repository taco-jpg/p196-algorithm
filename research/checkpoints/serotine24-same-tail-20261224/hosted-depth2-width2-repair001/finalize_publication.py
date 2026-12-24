"""Bind the prospective retry packet to an actually published, read-back carrier."""
from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
RECEIPT=P.parent/'depth2_repair_checkpoint/publication_receipt.json'
def read(p):return json.loads(Path(p).read_text())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name,value):
 p=P/name;b=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
r=read(RECEIPT)
assert r['status']=='PUBLISHED_EXACT_READBACK_VERIFIED' and r['repository']=='taco-jpg/p196-algorithm'
assert r['archive_sha256']=='deb8225a182bde92d1674a63a69b09224fae2a5f2dc2c02ec1de4bc569e8a074'
assert r['archive_bytes']==262893 and r['archive_members']==61
assert all(x['exact'] for x in r['readbacks']) and len(r['readbacks'])==9
commit=r['commit'];assert re.fullmatch(r'[0-9a-f]{40}',commit)
assert r['parent']=='33b9e3866cd5dd547f30250c77dee3aaecc031c3'
def bind(v):
 if isinstance(v,list):return [bind(x) for x in v]
 if isinstance(v,dict):
  return {k:(commit if k in ['commit','repair_commit','checkpoint_source_commit'] and x is None else bind(x)) for k,x in v.items()}
 return v
inv=bind(read(P/'artifact_inventory.template.json'))
extra=bind(read(P/'checkpoint_restore_map.template.json'))
manifest=bind(read(P/'host_manifest.template.json'))
inv['publication_status']='PUBLISHED_EXACT_READBACK_VERIFIED'
extra['status']='FROZEN_EXACT_PUBLICATION_BOUND_BYTE_MAP'
assert inv['repair_carrier']['commit']==commit
assert inv['repair_carrier'] in inv['repository_carriers']
for row in extra['files']:
 if row['locator']['path']==r['archive_path']:assert row['locator']['commit']==commit
assert manifest['workflow_trigger_ref']=='refs/heads/research/serotine24-depth2-width2-hosted-31-20261224'
save('artifact_inventory.json',inv);save('checkpoint_restore_map.json',extra)
manifest.pop('host_files_pending_publication_binding')
manifest['publication_status']='PUBLISHED_EXACT_READBACK_VERIFIED'
manifest['host_files']=[{'path':n,'sha256':sha(P/n),'bytes':(P/n).stat().st_size} for n in
 ['host_runner.py','restore.py','workflow.yml.txt','artifact_inventory.json','input_byte_locators.json','checkpoint_restore_map.json']]
manifest['repair_carrier_publication_receipt_sha256']=sha(RECEIPT)
save('host_manifest.json',manifest)
result={'schema':'p196-depth2-retry-final-publication-binding-v1',
 'status':'FROZEN_FOR_ROOT_FINAL_HOSTED_REVIEW_NO_ACTIVATION',
 'manifest_sha256':sha(P/'host_manifest.json'),'carrier_commit':commit,'carrier_archive_sha256':r['archive_sha256'],
 'source_sha256':manifest['source_sha256'],'controller_sha256':manifest['controller_sha256'],
 'workflow_trigger_ref':manifest['workflow_trigger_ref'],'restored_file_count':270,
 'local_runtime_preflight_sha256':manifest['local_runtime_preflight_sha256'],
 'native_processes_launched':0,'graph_queries':0,'refs_changed':0,'jobs_dispatched':0,'proof_credit':0,
 'hosted_review_present':(P/'hosted_review.json').exists(),'activation_present':(P/'activation.json').exists(),
 'execution_inputs':manifest['host_files'],'finalizer_sha256':sha(__file__)}
assert result['hosted_review_present'] is False and result['activation_present'] is False
save('publication_binding.json',result)
print(json.dumps({'status':result['status'],'manifest_sha256':result['manifest_sha256'],'binding_sha256':sha(P/'publication_binding.json'),'carrier_commit':commit,'native_processes_launched':0}))
