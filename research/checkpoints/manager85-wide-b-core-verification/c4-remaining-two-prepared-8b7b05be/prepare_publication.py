#!/usr/bin/env python3
"""Freeze named inactive inputs only; no native or network operation."""
import hashlib,json,os,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent;B=R.parent;M=B.parent
O=R/'publication_preparation/prepared_c4_two'
PARENT='d67635a4af8b82bbde076986962035134688a37c'
TREE='9ff656a255580fe1333c328f4dc02dbdc662f76f'
PREFIX='research/checkpoints/manager85-wide-b-core-verification/c4-remaining-two-prepared-8b7b05be'
sha=lambda b:hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,sort_keys=True,ensure_ascii=False,indent=2)+'\n').encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);fd,n=tempfile.mkstemp(dir=p.parent)
 try:
  with os.fdopen(fd,'wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
  os.replace(n,p)
 finally:
  if os.path.exists(n):os.unlink(n)
def row(n,p):
 assert p.is_file() and not p.is_symlink(),p
 b=p.read_bytes()
 return dict(path=n,local_path=str(p),bytes=len(b),sha256=sha(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644',encoding='base64' if p.suffix=='.olean' else 'utf-8')
def main():
 assert not (O/'publication_plan.json').exists()
 review=M/'c4_two_consumer_control_review/independent_control_review.json'
 assert sha(review.read_bytes())=='467f4ac8de2e140357a32351cf6bd96722486cb9f0d2a631726164c9bcc9f631'
 v=json.loads(review.read_text());assert v['status'].startswith('PASS') and v['blockers']==[]
 assert v['controller_sha256']==sha((R/'packet/gate.py').read_bytes()) and v['manifest_sha256']==sha((R/'packet/input-manifest.json').read_bytes())
 files={str(p.relative_to(R)):p for p in sorted((R/'packet').rglob('*')) if p.is_file()};assert len(files)==44
 for n in ['README.md','ACTIVATION_LAYOUT.md','authorization.template.json','native_claim.template.json','fresh_census.template.json','serialized_handoff.template.json','final_grant.template.json','controller_delta.patch','prepare_adapter.py','data_validation.json','PREPARATION_STATUS.json','prepare_publication.py']:files[n]=R/n
 for n in ['independent_control_review.json','dc00_scope_delta_review.json','review_remaining2_delta.py','review_actual_r88_adapter.py']:files['reviews/control/'+n]=M/'c4_two_consumer_control_review'/n
 sr=M/'c4_zero_phase_proof_repair_review_contradiction'
 for p in sorted(sr.rglob('*')):
  if p.is_file() and '__pycache__' not in p.parts:files['reviews/zero_source/'+str(p.relative_to(sr))]=p
 for n in ['gate.py','input-manifest.json']:files['history/dc00/'+n]=B/'packet'/n
 for n in ['before_return_anchor_correction.py','correction.json']:files['history/adapter_assembler/'+n]=R/'assembler_history'/n
 for n in ['render_remaining2_gate.py','prepare_remaining2_packet.py','controller_delta.patch','data_validation.json']:files['history/remaining2_scope/'+n]=B/n
 files['actual_r88_retry_handoff.json']=B/'actual_r88_retry_handoff.json'
 rows=[row(n,p) for n,p in sorted(files.items())]
 manifest=dict(schema='manager85-c4-remaining2-inactive-publication-v1',status='INACTIVE_REVIEWED_NEW_TARGETS_UNCOMPILED',parent=PARENT,parent_tree=TREE,prefix=PREFIX,controller_sha256=v['controller_sha256'],inactive_manifest_sha256=v['manifest_sha256'],control_review_sha256=sha(review.read_bytes()),activation_enabled=False,selected_modules=2,selected_endpoints=3,accepted_inputs=89,native_calls=0,p196_decided=False,original87_carrier_duplicated=False,source_credit='Original57 / original70/current authenticated125; root85 private tactic repair; exact full source/audit/handoff records preserved.',files=[{k:v for k,v in r.items() if k!='local_path'} for r in rows],self_hash_boundary='Manifest/build measured separately by final plan and readback.')
 put(O/'PUBLICATION_MANIFEST.json',enc(manifest))
 receipt=dict(schema='manager85-c4-remaining2-publication-build-v1',status='FROZEN_NAMED_BYTES_NO_EXTRA_ARCHIVE',manifest_sha256=sha(enc(manifest)),payload_files=len(rows),payload_bytes=sum(x['bytes'] for x in rows),packet_files=44,packet_bytes=sum(x['bytes'] for x in rows if x['path'].startswith('packet/')),native_calls=0,remote_writes=0)
 put(O/'BUILD_RECEIPT.json',enc(receipt))
 rows.extend([row('PUBLICATION_MANIFEST.json',O/'PUBLICATION_MANIFEST.json'),row('BUILD_RECEIPT.json',O/'BUILD_RECEIPT.json')])
 plan=dict(schema='manager85-immutable-publication-plan-v1',repository='taco-jpg/p196-algorithm',parent=PARENT,parent_tree=TREE,prefix=PREFIX,files=rows,file_count=len(rows),total_bytes=sum(x['bytes'] for x in rows),ref_write=False,native_calls=0)
 put(O/'publication_plan.json',enc(plan))
 print(json.dumps(dict(files=len(rows),bytes=plan['total_bytes'],plan_sha256=sha(enc(plan)),manifest_sha256=sha(enc(manifest)),build_receipt_sha256=sha(enc(receipt))),sort_keys=True))
if __name__=='__main__':main()
