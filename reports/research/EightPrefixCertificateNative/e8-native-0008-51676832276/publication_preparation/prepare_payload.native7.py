#!/usr/bin/env python3
"""Copy unchanged native7 evidence into an isolated publication candidate."""
from pathlib import Path
import hashlib,json,stat
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
R=N/'recovery/hosted_native7_51669797786';O=R/'original_output';G=O/'history/e8-native-0007-51669797786'
P=Path('/workspace/library-files/.scratch-e8-public-native7-results')
D=P/'reports/research/EightPrefixCertificateNative/e8-native-0007-51669797786'
T=N/'tooling/native7_result_publication_v1'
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
assert digest(G/'execution.json')=='1614fb348bec39d07a529f778e5b98355080436e2aee5d0c465d32daa62c30ab'
assert master['status']=='passed' and len(master['completed_targets'])==33
index=json.loads((R/'ORIGINAL_FILES_17801698486.host_restore_02_fresh.json').read_bytes())
by={x['path']:x for x in index['files']};copies=[]
def copy(src,rel,expected=None):
 src=Path(src);assert src.is_file() and not src.is_symlink(),str(src)
 dst=D/rel;assert not dst.exists(),str(dst)
 if src.is_relative_to(O):
  item=by[src.relative_to(O).as_posix()];expected=expected or item['sha256'];assert expected==item['sha256']
 dst.parent.mkdir(parents=True,exist_ok=True);h=hashlib.sha256();size=0
 with src.open('rb') as inp,dst.open('xb') as out:
  for b in iter(lambda:inp.read(1024*1024),b''):h.update(b);size+=len(b);out.write(b)
 assert expected is None or h.hexdigest()==expected,(str(src),h.hexdigest(),expected)
 assert size==src.stat().st_size
 dst.chmod(stat.S_IMODE(src.stat().st_mode)&0o777)
 copies.append({'source':str(src),'path':str(rel),'bytes':size,'sha256':h.hexdigest(),'mode':oct(stat.S_IMODE(dst.stat().st_mode))})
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
copy(O/'accepted249/RESTORATION_ACTION.json',Path('baseline249/RESTORATION_ACTION.json'))
for name in ['PACKER_RECEIPT.json','PACKET_FILES.json','transport_artifact.json']:
 copy(O/'result_packet'/name,Path('result_packet')/name)
for src in sorted((O/'result_packet/native_source').iterdir()):
 if src.is_file():copy(src,src.relative_to(O))
copy(N/'tooling/native7_result_audit_v1/COMPACT_CONTINUITY_RECORD.json',Path('reviews/periodic_gluing_actual_result_compact_continuity.json'),'9f052d4eb2aff92295b83d83954916a02349bf9707cf7802b20e36ad941397b0')
for name in [
 'ACTUAL_RESULT_INSPECTION.json','RECOVERY_RECEIPT.json',
 'RECOVERY_RECEIPT.host_restore_02.json','RECOVERY_RECEIPT.host_restore_02_fresh.json',
 'DOWNLOAD_RECEIPT_17803115122.host_restore_02_fresh.json','DOWNLOAD_RECEIPT_17801698486.host_restore_02_fresh.json',
 'ORIGINAL_FILES_17803115122.host_restore_02_fresh.json','ORIGINAL_FILES_17801698486.host_restore_02_fresh.json',
 'github_run_terminal.json','github_jobs_terminal.json','github_artifacts.json','github_job.log']:
 copy(R/name,Path('recovery')/name)
copy(R/'original_upload_receipt/ACTUAL_UPLOAD.json',Path('recovery/ACTUAL_UPLOAD.json'))
copy(N/'tooling/native7_publication_parent_restore_v1/RESTORATION_RECEIPT.json',Path('publication_preparation/PARENT_RESTORATION_RECEIPT.json'),'d84398f01f4fdf49f357364f9c9fd2e3895f45c65eb01d507beeda83a9157513')
current=N/'intakes/native282_host3'
for name,h in {
 'source_pins.json':'edb731079c700f49d0c743a4b4ad3dda15b7f75e98a829576a2a79792f1a0bb8',
 'intake_receipt.json':'c79f97a6bc0518b483fefd66e634d22f5a561fdfd2ffb52a9ab885c8942a49e3',
 'modules.json':'48ed7c333a9c2acfd9fa6742e32a70107e2f0cc2ccfb1d7f390fb159c452c48e'}.items():
 copy(current/name,Path('accepted282_host3')/name,h)
assert len(json.loads((current/'modules.json').read_bytes()))==282
for src in sorted((N/'tooling/native282_host3_intake_v1').iterdir()):
 if src.is_file():copy(src,Path('accepted282_host3/execution')/src.name)
archive=O/'result_packet/native_result.zip';expected='befe49e5038977e6d1394a6130e2a66271dabe4edafd31f630199f51e4d41746'
assert archive.stat().st_size==7165010 and digest(archive)==expected
parts=[];whole=hashlib.sha256()
with archive.open('rb') as f:
 i=0
 while True:
  b=f.read(4*1024*1024)
  if not b:break
  whole.update(b);name=f'native_result.zip.part{i:03d}';p=D/'result_packet/native_result.parts'/name;p.parent.mkdir(parents=True,exist_ok=True)
  with p.open('xb') as out:out.write(b)
  parts.append({'path':name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()});i+=1
assert len(parts)==2 and sum(x['bytes'] for x in parts)==7165010 and whole.hexdigest()==expected and digest(archive)==expected
part_manifest={'schema':'opaque-original-zip-parts-v1','original_name':'native_result.zip','bytes':7165010,'sha256':expected,'part_size_bytes':4194304,'parts':parts,'reconstruction':'Concatenate listed parts in order into a fresh output; require exact total size and SHA256 before opening. No ZIP recompression or receipt alteration.'}
part_pin=save(D/'result_packet/native_result.parts/PARTS.json',part_manifest)
copy_pin=save(D/'COPY_INVENTORY.json',{'schema':'unchanged-native7-evidence-copy-v1','source_root':str(O),'parent_commit':'aae27ae9600fe32621f4ff6393fe3946e45fd9ff','copied_files':copies,'original_packet_unchanged':True,'original_packet_parts_manifest':part_pin,'excluded_private_material':['artifact materialization download URLs'],'proof_or_intake_execution':False})
ready={'schema':'native7-result-publication-payload-preparation-v1','status':'RAW_PAYLOAD_PREPARED_PENDING_README_CATALOG','public_repo':str(P),'prefix':str(D.relative_to(P)),'parent_commit':'aae27ae9600fe32621f4ff6393fe3946e45fd9ff','parent_tree':'e36935425d4cdc0a6aacba67baa6edb7d4d12280','copied_files':len(copies),'copy_inventory':copy_pin,'parts_manifest':part_pin,'parts':parts,'actual_root_owned_metadata_intake_pairs':282,'readme_and_final_inventory_pending':True,'catalog_validation_pending':True,'proofs_executed':0,'intakes_executed':0}
pin=save(T/'PREPARED_PAYLOAD.json',ready);print(json.dumps(dict(ready,preparation_receipt=pin)))
