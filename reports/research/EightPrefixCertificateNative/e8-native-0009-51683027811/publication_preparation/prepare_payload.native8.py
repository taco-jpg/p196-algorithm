#!/usr/bin/env python3
"""Copy unchanged native8 evidence into an isolated publication candidate."""
from pathlib import Path
import hashlib,json,stat
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
R=N/'recovery/hosted_native8_51676832276';O=R/'original_output';G=O/'history/e8-native-0008-51676832276'
P=Path('/workspace/library-files/.scratch-e8-public-native8-results')
D=P/'reports/research/EightPrefixCertificateNative/e8-native-0008-51676832276'
T=N/'tooling/native8_result_publication_v1'
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
 with p.open('xb') as f:f.write(b)
 return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
assert not D.exists();D.mkdir(parents=True)
master=json.loads((G/'execution.json').read_bytes())
assert digest(G/'execution.json')=='8dad429d9a251b95f5e41b3e065da905d017397fedfa3e12787ad8a1659a689a'
assert master['status']=='passed' and len(master['completed_targets'])==34
index=json.loads((R/'ORIGINAL_FILES_17805870790.json').read_bytes())
by={x['path']:x for x in index['files']};copies=[]
def copy(src,rel,expected=None):
 src=Path(src);assert src.is_file() and not src.is_symlink(),str(src)
 dst=D/rel;assert not dst.exists(),str(dst)
 if src.is_relative_to(O):
  item=by[src.relative_to(O).as_posix()];expected=expected or item['sha256'];assert expected==item['sha256']
 dst.parent.mkdir(parents=True,exist_ok=True);h=hashlib.sha256();git=hashlib.sha1(b'blob '+str(src.stat().st_size).encode()+b'\0');size=0
 with src.open('rb') as inp,dst.open('xb') as out:
  for b in iter(lambda:inp.read(1024*1024),b''):h.update(b);git.update(b);size+=len(b);out.write(b)
 assert expected is None or h.hexdigest()==expected,(str(src),h.hexdigest(),expected)
 assert size==src.stat().st_size
 dst.chmod(stat.S_IMODE(src.stat().st_mode)&0o777)
 copies.append({'source':str(src),'path':str(rel),'bytes':size,'sha256':h.hexdigest(),'git_blob':git.hexdigest(),'mode':oct(stat.S_IMODE(dst.stat().st_mode))})
for src in sorted(G.iterdir()):
 if src.is_file():copy(src,Path('gate')/src.name)
for name in master['completed_targets']:
 t=master['targets'][name]
 for key in ['source','object']:
  rel=Path(t[key]).relative_to(Path(master['native_history_root'])/master['native_run_id'])
  copy(G/rel,Path('gate')/rel,t[key+'_sha256'])
for name in ['evidence','receipts']:
 for src in sorted((O/name).rglob('*')):
  if src.is_file():copy(src,src.relative_to(O))
copy(O/'accepted282/RESTORATION_ACTION.json',Path('baseline282/RESTORATION_ACTION.json'))
for name in ['PACKER_RECEIPT.json','PACKET_FILES.json','transport_artifact.json']:
 copy(O/'result_packet'/name,Path('result_packet')/name)
for src in sorted((O/'result_packet/native_source').iterdir()):
 if src.is_file():copy(src,src.relative_to(O))
copy(N/'tooling/native8_result_audit_v1/ORIGINAL_RESULT_AUDIT.json',Path('reviews/periodic_gluing_actual_result_audit.json'),'9dbf09e2b8aeec7ea797ff64773591bba52329ef0fa40e817e944aeea723e20f')
for name in ['ACTUAL_RESULT_INSPECTION.json', 'RECOVERY_RECEIPT.json', 'RECOVERY_HANDOFF.json', 'RECOVERY_EXPECTATIONS.json', 'INITIAL_TERMINAL_HANDOFF.json', 'TRANSPORT_CROSSCHECK.json', 'RECOVERY_SOURCE_FREEZE.json', 'PREPARATION_RECEIPT.json', 'PREPARATION_FAILURE_01.json', 'PRE_TERMINAL_READER_PREPARATION.json', 'RECOVERY_STARTED.json', 'DOWNLOAD_STARTED_17805022991.json', 'DOWNLOAD_STARTED_17805870790.json', 'DOWNLOAD_RECEIPT_17805022991.json', 'DOWNLOAD_RECEIPT_17805870790.json', 'ORIGINAL_FILES_17805022991.json', 'ORIGINAL_FILES_17805870790.json', 'terminal_run.json', 'terminal_jobs.json', 'terminal_artifacts.json', 'terminal_job.log', 'recover_original_artifacts.py', 'recover_original_artifacts.TEMPLATE_ONLY.py', 'inspect_original_result.py']:
 copy(R/name,Path('recovery')/name)
for src in sorted((R/'polls').iterdir()):
 if src.is_file():copy(src,Path('recovery/polls')/src.name)
copy(R/'original_upload_receipt/ACTUAL_UPLOAD.json',Path('recovery/ACTUAL_UPLOAD.json'))
copy(O/'native_context.json',Path('native_context.json'),master['native_context_sha256'])
for src in sorted((N/'tooling/native8_activation_v1').iterdir()):
 if src.is_file():copy(src,Path('activation')/src.name)
for name in ['PUBLICATION_RECEIPT.json','FINAL_RECEIPT.json','CANDIDATE_TREE.json']:
 copy(N/'tooling/native8_publication_validation_v1'/name,Path('source_publication')/name)
for name in ['CLOUD_PRESERVATION.json','FIRST_UPLOAD_READ_FAILURE.json','INVOCATION.json','PREPARATION.json','stdout.log','stderr.log']:
 copy(N/'tooling/native8_source_freeze_v1'/name,Path('source_freeze_execution')/name)
for name in ['freeze_receipt.json','changed_paths.json']:
 copy(N/'source-freezes/e8-native-0008'/name,Path('source_freeze')/name)
for name in ['CHECKOUT_RECEIPT.json','PREPARE_SOURCE_RECONCILIATION.json','prepare_payload.py','native7_to_native8_prepare.diff','adapt_prepare_payload.py']:
 copy(T/name,Path('publication_preparation')/name)
copy(T/'baseline/prepare_payload.native7.py',Path('publication_preparation/prepare_payload.native7.py'))
archive=O/'result_packet/native_result.zip';expected='76f4d8dc145d000e4561946b258f562bacffdf5537b2fd8563d4df4ffce265a4'
assert archive.stat().st_size==7771755 and digest(archive)==expected
parts=[];whole=hashlib.sha256()
with archive.open('rb') as f:
 i=0
 while True:
  b=f.read(4*1024*1024)
  if not b:break
  whole.update(b);name=f'native_result.zip.part{i:03d}';p=D/'result_packet/native_result.parts'/name;p.parent.mkdir(parents=True,exist_ok=True)
  with p.open('xb') as out:out.write(b)
  parts.append({'path':name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()});i+=1
assert len(parts)==2 and sum(x['bytes'] for x in parts)==7771755 and whole.hexdigest()==expected and digest(archive)==expected
part_manifest={'schema':'opaque-original-zip-parts-v1','original_name':'native_result.zip','bytes':7771755,'sha256':expected,'part_size_bytes':4194304,'parts':parts,'reconstruction':'Concatenate listed parts in order into a fresh output; require exact total size and SHA256 before opening. No ZIP recompression or receipt alteration.'}
part_pin=save(D/'result_packet/native_result.parts/PARTS.json',part_manifest)
copy_pin=save(D/'INITIAL_COPY_INVENTORY.json',{'schema':'unchanged-native8-evidence-copy-v1','source_root':str(O),'parent_commit':'fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12','copied_files':copies,'original_packet_unchanged':True,'original_packet_parts_manifest':part_pin,'excluded_private_material':['artifact materialization download URLs'],'proof_or_intake_execution':False})
ready={'schema':'native8-result-publication-payload-preparation-v1','status':'RAW_PAYLOAD_PREPARED_PENDING_ACTUAL316_INTAKE_README_CATALOG','public_repo':str(P),'prefix':str(D.relative_to(P)),'parent_commit':'fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12','parent_tree':'6735a97182069e8efd1fbcf5a3f63014d566e112','copied_files':len(copies),'copy_inventory':copy_pin,'parts_manifest':part_pin,'parts':parts,'pending_root_owned_metadata_intake_pairs':316,'readme_and_final_inventory_pending':True,'catalog_validation_pending':True,'proofs_executed':0,'intakes_executed':0}
pin=save(T/'PREPARED_BASE_PAYLOAD.json',ready);print(json.dumps(dict(ready,preparation_receipt=pin)))
