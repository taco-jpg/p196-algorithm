#!/usr/bin/env python3
"""Preserve the sealed accepted handoff once; no native or remote invocation."""
import hashlib,json,os,tempfile,zipfile
from pathlib import Path
R=Path(__file__).resolve().parent
H=R.parent/'c4_remaining2_terminal_review/accepted_remaining2_handoff'
PARENT='e4ac8f09cbbc092df4a51aacaed3beffc34b55b4'
TREE='2f51f9df2e6b45ea2a20dbf216cb1c149906d6ae'
PREFIX='research/checkpoints/manager85-wide-b-core-verification/c4-remaining-two-accepted'
sha=lambda b:hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);fd,n=tempfile.mkstemp(dir=p.parent)
 try:
  with os.fdopen(fd,'wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
  os.replace(n,p)
 finally:
  if os.path.exists(n):os.unlink(n)
def fixed(p,d):
 b=p.read_bytes();assert sha(b)==d,(p,sha(b));return b
def record(name,p):
 b=p.read_bytes();return {'path':name,'local_path':str(p),'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644','encoding':'base64' if p.suffix in ('.zip','.olean') else 'utf-8'}
def main():
 archive=R/'ACCEPTED_C4_REMAINING2_CAPSULE.zip';assert not archive.exists()
 ib=fixed(H/'HANDOFF_FILES.json','b0c42149ed51b79a33a70b5602cd7544a2b30fe04e4e0648a175cdad7d06ad95');inventory=json.loads(ib)
 hb=fixed(H/'accepted_input_handoff.json','1ca159786a6e0c0fc20133afc902b371e8d1955fe30b7ddcfe10d217766c6f28');h=json.loads(hb)
 rb=fixed(H/'review/independent_terminal_review.json','2d1f1e3a35dca4681081b6d43fc21c9d77d559cf3cd994073fdfb5a72543c16c');review=json.loads(rb)
 assert h['status']=='ACCEPTED_EXACT_TWO_SOURCE_OBJECT_PAIRS_THREE_ENDPOINTS' and h['accepted_new_module_count']==2 and h['accepted_new_endpoint_count']==3
 assert review['status']=='PASS_SCOPED_TWO_MODULE_THREE_ENDPOINT_NATIVE_ACCEPTANCE' and review['failed_checks']==review['global_failed_checks']==[]
 expected={x['path'] for x in inventory['files']}|{'HANDOFF_FILES.json'}
 assert len(inventory['files'])==72 and {str(p.relative_to(H)) for p in H.rglob('*') if p.is_file()}==expected
 payload={}
 for row in inventory['files']:
  p=H/row['path'];assert p.is_file() and not p.is_symlink() and not Path(row['path']).is_absolute() and '..' not in Path(row['path']).parts
  b=p.read_bytes();assert len(b)==row['bytes'] and sha(b)==row['sha256'];payload['handoff/'+row['path']]=b
 payload['handoff/HANDOFF_FILES.json']=ib
 summary='# Accepted C4 zero/phase 和 history: two modules, three endpoints\n\n'
 summary+='Actual attempt `'+h['attempt_id']+'` completed with outer exit0. Independent review `2d1f1e3a` passed850 checks with zero failures. All six original stages returned0 with recorded cleanup. This publication preserves their bytes 和 executes no proof.\n\n'
 summary+='All original canonical predecessor, width, carry, prefix, 和 first-palindrome hypotheses remain in the complete public declarations below. The history result returns the same `MiddleHistory` witness. These are conditional statements; no reachability, global branch exclusion, or original196 resolution follows.\n\n'
 summary+='Source credit stays57 for zero,125 for its phase appendix, 和 original70/current authenticated125 for history. Root85 supplied the private tactic repair only.\n\n'
 for row in h['accepted_inputs']:
  summary+='## '+row['module']+'\n\nSource `'+row['source_sha256']+'`; object '+str(row['object_bytes'])+' bytes / `'+row['object_sha256']+'`.\n\n| Stage | Seconds | Exit |\n|---|---:|---:|\n'
  for stage in row['stage_records']:summary+='| '+stage['name']+' | '+str(stage['wall_seconds'])+' | '+str(stage['returncode'])+' |\n'
  summary+='\nAll selected endpoint axiom sets are exactly `propext`, `Classical.choice`, `Quot.sound`.\n\n'
  for declaration in row['complete_public_declarations'].values():summary+='```lean\n'+declaration+'\n```\n\n'
 summary+='The capsule contains all73 sealed handoff files, including source/object/ilean/C files, full type audits, six logs/receipts, complete850-check review/auditor, controls, authorization, outer evidence, 和 original provenance. The original289-member attempt archive `38e0e42110427f41e981808b75895ef5765fc8cb1193f04e2bb5c6da6f149d38` is referenced without recapture. No89 old objects/runtime binaries are duplicated. New canonical keys 和 traces remain null. Original decimal196 remains unresolved.\n'
 put(R/'SUMMARY.md',summary.encode());payload['publication/SUMMARY.md']=summary.encode();payload['publication/build_capsule.py']=Path(__file__).read_bytes()
 members=[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(payload.items())]
 manifest={'schema':'manager85-c4-accepted-remaining2-capsule-manifest-v1','status':'EXACT_ACCEPTED_TWO_MODULE_THREE_ENDPOINT_EVIDENCE',
  'parent_source_publication':PARENT,'accepted_handoff_sha256':sha(hb),'original_handoff_inventory_sha256':sha(ib),
  'independent_review_sha256':sha(rb),'independent_checks':850,'independent_failed_checks':0,
  'payload_files':len(members),'payload_bytes':sum(x['bytes'] for x in members),'files':members,
  'complete_original_capture':h['complete_original_capture'],'original_capture_rebuilt':False,
  'old89_objects_copied':0,'runtime_binaries_copied':0,'native_calls':0,'p196_decided':False}
 mb=enc(manifest);put(R/'PUBLICATION_MANIFEST.json',mb);payload['CAPSULE_MANIFEST.json']=mb
 fd,n=tempfile.mkstemp(dir=R,prefix='.accepted-capsule-');os.close(fd)
 try:
  with zipfile.ZipFile(n,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
   for name,b in sorted(payload.items()):
    info=zipfile.ZipInfo(name,(2026,12,25,0,0,0));info.create_system=3;info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
    z.writestr(info,b,compresslevel=9)
  with zipfile.ZipFile(n) as z:
   assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==len(payload)
   assert set(z.namelist())==set(payload)
   for name,b in payload.items():assert z.read(name)==b
  os.replace(n,archive)
 finally:
  if os.path.exists(n):os.unlink(n)
 ar=record(archive.name,archive)
 receipt={'schema':'manager85-c4-remaining2-accepted-capsule-build-v1','status':'PASS_COMPLETE_CRC_AND_EVERY_MEMBER_BYTES',
  'archive':{k:v for k,v in ar.items() if k!='local_path'},'members':len(payload),'preserved_handoff_files':73,
  'all_original_handoff_payloads':72,'manifest_sha256':sha(mb),'independent_review_sha256':sha(rb),
  'native_calls':0,'original_attempt_recaptures':0,'zip_builds':1,'old89_objects_copied':0}
 put(R/'BUILD_RECEIPT.json',enc(receipt))
 named={name:R/name for name in [archive.name,'SUMMARY.md','PUBLICATION_MANIFEST.json','BUILD_RECEIPT.json','build_capsule.py']}
 for name in ['accepted_input_handoff.json','HANDOFF_FILES.json']:named[name]=H/name
 named['independent_terminal_review.json']=H/'review/independent_terminal_review.json'
 for row in h['accepted_inputs']:
  relative=row['module'].replace('.','/')
  for category,suffix in [('source','.lean'),('audit','.lean'),('object','.olean')]:named[category+'/'+relative+suffix]=H/category/(relative+suffix)
 rows=[record(name,p) for name,p in sorted(named.items())]
 plan={'schema':'manager85-immutable-publication-plan-v1','repository':'taco-jpg/p196-algorithm','parent':PARENT,'parent_tree':TREE,'prefix':PREFIX,'files':rows,'file_count':len(rows),'total_bytes':sum(x['bytes'] for x in rows),'ref_write':False,'native_calls':0}
 put(R/'publication_plan.json',enc(plan));print(json.dumps({'files':len(rows),'total_bytes':plan['total_bytes'],'capsule':ar,'members':len(payload),'manifest_sha256':sha(mb),'build_receipt_sha256':sha(enc(receipt))},sort_keys=True))
if __name__=='__main__':main()
