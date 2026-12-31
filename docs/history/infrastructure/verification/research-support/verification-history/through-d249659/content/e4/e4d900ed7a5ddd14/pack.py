#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,zipfile
X=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root121-independent-three-native-v2')
E=Path('/workspace/library-files/p196-root121-independent-three-evidence-5c8c105226cc')
D=Path('/workspace/library-files/p196-root120-runtime-provider-recovery-5c8c105226cc')
P=Path('/workspace/library-files/p196-root121-independent-three-controls-export-5c8c105226cc')
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def dump(p,q):p.write_text(json.dumps(q,indent=2)+'\n')
items=[]
def add(p,name):
 assert p.is_file() and not p.is_symlink();b=p.read_bytes()
 if name.endswith('.lean'):name+='.txt'
 items.append(dict(archive_path=name,original_path=str(p),**pin(b)))
for p in sorted(W.rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts:add(p,'native/'+str(p.relative_to(W)))
for p in sorted(E.rglob('*')):
 if p.is_file() and 'object_parts' not in p.parts and p.name!='publication_queue.json' and not p.name.startswith('publication_batch_'):add(p,'evidence/'+str(p.relative_to(E)))
for p in sorted((X/'controller_review').rglob('*')):
 if p.is_file():add(p,'controller_review/'+str(p.relative_to(X/'controller_review')))
old=json.loads((D/'reference/metadata_inventory').read_bytes())
for i,root in enumerate(old['roots']):
 for row in root['files']:
  p=Path(root['root'])/row['relative_path'];assert pin(p.read_bytes())=={k:row[k] for k in ('bytes','sha256','git_blob')};add(p,f'original_authority/root{i}/'+row['relative_path'])
for name in ['runtime_restoration_result.json','runtime_path_binding.json','union128_restoration.json','current_cache_publication.json','restore_exact_runtime.py','restore_archived_metadata.py','archived_metadata_restoration.json','restore_providers.local.v2.py','local_io.py','build_new128_context.py']:
 p=D/name
 if p.exists():add(p,'recovery/'+name)
for name in ['archive_descriptor.json','core_publication.json','archive_publication.json','v2_delta_publication.json','original_native_invocation.json','capture_actual_results.py']:add(P/name,'reference/'+name)
assert len({x['archive_path'] for x in items})==len(items)
assert len([r for r in items if r['archive_path'].endswith('.olean')])==3
assert not any('/providers_union128/' in r['original_path'] or '/official/lean-' in r['original_path'] for r in items)
member=dict(schema='p196.root121.accepted-three-complete-backup.v1',files=items,new_acceptances=3,full_theorem_assertions=7,predicate_bodies=1,successful_required_actions=12,original_session=24775,original_exit_code=0,old_provider_objects_included=False,runtime_binaries_included=False,object_text_carriers_included=False,original8810='HOST_LOSS_UNKNOWN_UNCHANGED')
dump(X/'member_manifest.json',member);A=X/'P196_Root121_15214_1525_687Refinement_Original_Acceptance.zip'
with zipfile.ZipFile(A,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for r in items:
  b=Path(r['original_path']).read_bytes();assert pin(b)=={k:r[k] for k in ('bytes','sha256','git_blob')};info=zipfile.ZipInfo(r['archive_path'],(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,b)
 z.writestr('member_manifest.json',(X/'member_manifest.json').read_bytes())
with zipfile.ZipFile(A) as z:
 assert z.testzip() is None and len(z.namelist())==len(items)+1
 for r in items:assert pin(z.read(r['archive_path']))=={k:r[k] for k in ('bytes','sha256','git_blob')}
 assert z.read('member_manifest.json')==(X/'member_manifest.json').read_bytes()
record=dict(schema='p196.root121.accepted-three-archive-export.v1',archive_filename=A.name,archive=pin(A.read_bytes()),member_manifest=pin((X/'member_manifest.json').read_bytes()),members=len(items)+1,all_members_whole_verified=True,all_crc_verified=True,raw_new_objects=3,raw_existing_provider_objects=0,runtime_binaries=0,actual_evidence_map='4c05b13a84556921ba02e413e411e30ea2b9cb7f',controller_peer='a0394f61e3aa63bacb71db1901ca64df48218a81',selected_controls='70f8079a3e23aa49c91474493b32cdfd3cfa309c',native_actions_by_archive_code=0)
dump(X/'export_record.json',record);print(json.dumps(record))
