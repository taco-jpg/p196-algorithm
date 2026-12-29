#!/usr/bin/env python3
"""Freeze the exact independent review and prepared new strong69 proof; no native action."""
from pathlib import Path
import ast,hashlib,json,re
W=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def exact(p,e):assert dig(p.read_bytes())=={k:e[k] for k in ('bytes','sha256','git_blob')},str(p)
def js(p,o):assert not p.exists(),str(p);p.write_text(json.dumps(o,indent=2)+'\n')
assert not (W/'manifest.json').exists() and not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
C=json.loads((W/'config.json').read_bytes()); P=W/'peer'; M=json.loads((P/'path_map.json').read_bytes())
assert pin(P/'path_map.json')['git_blob']=='f16b0d0d44275321b0d2d69828203b19d483555d'
for e in M['files']:exact(P/e['path'],e)
review=json.loads((P/'review.json').read_bytes())
assert review['status']=='PASS_SOURCE_REVIEW_PENDING_ROOT_NATIVE'
assert review['reviewer']=='/root/issue_frontier' and review['candidate_author']=='/root' and review['candidate_authorship'] is False
assert review['static_checks']=={'pass':86,'fail':0}
assert len(review['mathematical_api_assessments'])==21 and review['unresolved_findings']==[]
assert review['scope']==dict(full_theorem_assertions=3,predicate_definitions=0,axiom_endpoints=3,providers=127,total_p196_nodes=128,standard_roots=['Lean','Std'])
for kind in ('source','audit'):
 exact(Path(C[kind]['path']),review['candidate'][kind]);exact(Path(C[kind]['path']),M['candidate_'+kind])
assert len(C['providers'])==C['provider_count']==127 and C['full_theorems']==3 and C['predicates']==0
assert C['seconds_per_action']==1200 and C['address_space_bytes']==8589934592 and C['threads']==1
assert C['allowed_axioms']==['propext','Classical.choice','Quot.sound'] and C['toolchain']=='leanprover/lean4:v4.19.0'
for p in C['providers']:
 for kind in ('source','object'):exact(Path(p[kind]['path']),p[kind])
for kind in ('compiler','checker'):exact(Path(C[kind]['path']),C[kind])
assert pin(W/'reference_gate_utility.py')['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
for p in (W/'prepare.py',W/'run.py',W/'seal.py'):ast.parse(p.read_text())
old=(W/'config.json').read_bytes();(W/'config.pre-peer.json').write_bytes(old)
C['independent_source_peer']=dict(map=pin(P/'path_map.json'),review=pin(P/'review.json'),report=pin(P/'report.md'),static_pass=86,static_fail=0,mathematical_assessments=21,unresolved_findings=0,prior_participation_disclosed=True,native_actions=0)
(W/'config.json').write_text(json.dumps(C,indent=2)+'\n')
js(W/'peer_binding.json',dict(status='EXACT_INDEPENDENT_PEER_BOUND_NO_NATIVE',previous_config=pin(W/'config.pre-peer.json'),selected_config=pin(W/'config.json'),peer=C['independent_source_peer'],source=C['source'],audit=C['audit'],provider_count=127,original_preparation_preserved=pin(W/'preparation.json'),native_actions=0))
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not p.is_relative_to(W/'stage/lib'))
js(W/'manifest.json',dict(schema='p196.strong69.frozen-controls.v1',status='PREPARED_UNEXECUTED',peer_status='COMPLETE_INDEPENDENT_SOURCE_REVIEW_NO_FINDINGS',source=C['source'],audit=C['audit'],files=[pin(p) for p in files],provider_count=127,full_theorems=3,predicates=0,axiom_endpoints=3,independent_source_peer=C['independent_source_peer'],native_actions=0))
for p in files:assert p.is_file()
print(json.dumps(dict(status='SEALED_NO_NATIVE',manifest=pin(W/'manifest.json'),config=pin(W/'config.json'),frozen_files=len(files),peer_static_pass=86,peer_assessments=21,command='taskset -c 7 python3 '+str(W/'run.py')+' '+pin(W/'manifest.json')['sha256']),indent=2))
