#!/usr/bin/env python3
"""Preserve exact reviewed source-only R88 repair; no native or remote invocation."""
import hashlib,json,os,tempfile,zipfile
from pathlib import Path
R=Path(__file__).resolve().parent;M=R.parent
D=M/'recovered88_task/proof_structure_diagnostic'
V=M/'recovered88_task/proof_structure_diagnostic_review'
P=Path('/workspace/scratch/075963184f49/manager88_actual_first_hit_marker/empty_joint_relation')
PARENT='5cd6eb9f7bf457318e7769b49cdf8ed7603a9a90'
TREE='72787ca149e2cd83c598b5d24f46988f26ed93cf'
PREFIX='research/checkpoints/manager85-wide-b-core-verification/r88-b3-source-only-repair'
sha=lambda b:hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);fd,n=tempfile.mkstemp(dir=p.parent)
 try:
  with os.fdopen(fd,'wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
  os.replace(n,p)
 finally:
  if os.path.exists(n):os.unlink(n)
def record(n,p):
 b=p.read_bytes();return {'path':n,'local_path':str(p),'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644','encoding':'base64' if p.suffix=='.zip' else 'utf-8'}
def main():
 zpath=R/'R88_B3_SOURCE_ONLY_CAPSULE.zip';assert not zpath.exists()
 sources={
  'sources/ZeroGapEmptyCollarOneJointRelation.lean':D/'ZeroGapEmptyCollarOneJointRelation.lean',
  'sources/ActualFirstHitMarkerOneJointRelation.lean':P/'actual_companion/draft/ActualFirstHitMarkerOneJointRelation.lean.txt',
  'audits/PhysicalImportedAudit.lean':P/'marker_one/draft/ImportedAudit.lean.txt',
  'audits/ActualImportedAudit.lean':P/'actual_companion/draft/ImportedAudit.lean.txt',
  'review/independent_source_review.json':V/'independent_source_review.json',
  'review/original_actual_companion_review.json':P/'actual_companion/review/INDEPENDENT_SOURCE_REVIEW.json'}
 pins={
  'sources/ZeroGapEmptyCollarOneJointRelation.lean':(22534,'b3efec561eb13ab474ed6176cb6c5caac48fa287ecd06fb6c4a953d67241e612'),
  'sources/ActualFirstHitMarkerOneJointRelation.lean':(9391,'1250ef290bde17509a8c8c2f91d30892220be82d57cf55443e10203b3e4b0a90'),
  'audits/PhysicalImportedAudit.lean':(1510,'992f79b6e3e9d391c99bca38de6c21f3bf5df7368a2944c92ae684f321897f02'),
  'audits/ActualImportedAudit.lean':(4838,'219e61a183cfc06f50fa5f0bb868ad76624346bcf9d54ef08c41f499e3b0f654'),
  'review/independent_source_review.json':(11130,'0c59fbcb179fecb8901bd5c3edd103962bf7915a563d9c0d9eb72adfce0baab5'),
  'review/original_actual_companion_review.json':(40781,'9f7ec638ed32d98cb2b4d697575e541f4743e6ad38b8477104114a3ea3ec178b')}
 for n,p in sources.items():
  b=p.read_bytes();assert (len(b),sha(b))==pins[n],(n,len(b),sha(b))
 review=json.loads((V/'independent_source_review.json').read_text())
 assert review['status']=='PASS_STATIC_SOURCE_REFACTOR_NOT_COMPILED' and review['blockers']==[]
 payload_paths=dict(sources)
 for p in sorted(D.rglob('*')):
  if p.is_file() and p.name!='ZeroGapEmptyCollarOneJointRelation.lean':payload_paths['diagnostic/'+str(p.relative_to(D))]=p
 for p in sorted(V.rglob('*')):
  if p.is_file() and p.name!='independent_source_review.json':payload_paths['review/repair/'+str(p.relative_to(V))]=p
 payload_paths['original/ZeroGapEmptyCollarOneJointRelation.lean.txt']=P/'marker_one/draft/ZeroGapEmptyCollarOneJointRelation.lean.txt'
 payload_paths['provenance/original_timeout_review.json']=M/'recovered88_task/retry_terminal_review/independent_terminal_review.json'
 summary='# R88 b3 proof-only source publication\n\nSOURCE_ONLY_UNCOMPILED. No native activation or proof acceptance is created by this publication.\n\n'
 summary+='The physical source is `b3efec561eb13ab474ed6176cb6c5caac48fa287ecd06fb6c4a953d67241e612` (22534 bytes). The actual companion remains `1250ef290bde17509a8c8c2f91d30892220be82d57cf55443e10203b3e4b0a90` (9391 bytes). Both complete original type/axiom audits are unchanged. Independent source review `0c59fbcb` passed33 static checks; the original actual-companion review `9f7ec638` is preserved in full.\n\n'
 summary+='Researcher88 retains mathematical/source credit. The proof-context draft is credited to manager85 ownership_audit. It replaces only the private `one_neighbour_tail` proof body 和 adds three private arithmetic helpers. The complete1074-byte public declaration (`bb62ee19`), public proof body, import, 和 other original private proofs remain unchanged. The exact patch, premise map, argument, builder, source review, reviewer program, 和 original5d source are inside the complete capsule.\n\n'
 summary+='The original native attempt timed out in its first physical compile with an empty log. No declaration-level cause or measured speedup is known. Existing runtime, cap, scope, accepted objects, 和 original controls are unchanged. The historical `dab4ce2ce53dc761fb7eca5cc8d2db306ff95cf6` publication identifies the original5d source only; this new publication is the distinct immutable b3 anchor. Historical draft metadata remains byte-exact. Original decimal196 remains unresolved.\n'
 put(R/'SUMMARY.md',summary.encode());payload_paths['publication/SUMMARY.md']=R/'SUMMARY.md';payload_paths['publication/build_capsule.py']=Path(__file__)
 payload={}
 for name,p in sorted(payload_paths.items()):
  assert p.is_file() and not p.is_symlink() and not Path(name).is_absolute() and '..' not in Path(name).parts
  payload[name]=p.read_bytes()
 members=[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(payload.items())]
 manifest={'schema':'manager85-r88-b3-source-only-capsule-v1','status':'SOURCE_ONLY_UNCOMPILED','source_owner':88,
  'proof_structure_draft_credit':'manager85 ownership_audit','parent':PARENT,'prefix':PREFIX,
  'original5d_publication':'dab4ce2ce53dc761fb7eca5cc8d2db306ff95cf6','new_b3_native_acceptance':False,
  'source_review_sha256':pins['review/independent_source_review.json'][1],
  'native_processes_started':0,'cap_changes':0,'performance_gain_measured':False,'p196_decided':False,
  'files':members,'payload_files':len(members),'payload_bytes':sum(x['bytes'] for x in members)}
 mb=enc(manifest);put(R/'PUBLICATION_MANIFEST.json',mb);payload['CAPSULE_MANIFEST.json']=mb
 fd,n=tempfile.mkstemp(dir=R,prefix='.b3-capsule-');os.close(fd)
 try:
  with zipfile.ZipFile(n,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
   for name,b in sorted(payload.items()):
    info=zipfile.ZipInfo(name,(2026,12,25,0,0,0));info.create_system=3;info.external_attr=0o100644<<16;info.compress_type=zipfile.ZIP_DEFLATED
    z.writestr(info,b,compresslevel=9)
  with zipfile.ZipFile(n) as z:
   assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==len(payload) and set(z.namelist())==set(payload)
   for name,b in payload.items():assert z.read(name)==b
  os.replace(n,zpath)
 finally:
  if os.path.exists(n):os.unlink(n)
 ar=record(zpath.name,zpath)
 receipt={'schema':'manager85-r88-b3-source-only-capsule-build-v1','status':'PASS_COMPLETE_CRC_AND_ALL_MEMBER_BYTES','archive':{k:v for k,v in ar.items() if k!='local_path'},'members':len(payload),'manifest_sha256':sha(mb),'zip_builds':1,'native_processes_started':0,'source_edits':0}
 put(R/'BUILD_RECEIPT.json',enc(receipt))
 named=dict(sources)
 for name in [zpath.name,'SUMMARY.md','PUBLICATION_MANIFEST.json','BUILD_RECEIPT.json','build_capsule.py']:named[name]=R/name
 rows=[record(n,p) for n,p in sorted(named.items())]
 plan={'schema':'manager85-immutable-publication-plan-v1','repository':'taco-jpg/p196-algorithm','parent':PARENT,'parent_tree':TREE,'prefix':PREFIX,'files':rows,'file_count':len(rows),'total_bytes':sum(x['bytes'] for x in rows),'ref_write':False,'native_calls':0}
 put(R/'publication_plan.json',enc(plan));print(json.dumps({'files':len(rows),'bytes':plan['total_bytes'],'capsule':ar,'members':len(payload),'manifest_sha256':sha(mb),'build_receipt_sha256':sha(enc(receipt))},sort_keys=True))
if __name__=='__main__':main()
