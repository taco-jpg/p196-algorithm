#!/usr/bin/env python3
"""Freeze the full3 original peer plus exact modulo delta and unchanged four gates context."""
from pathlib import Path
import ast,hashlib,json
W=Path(__file__).resolve().parent;P=W/'peer'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def exact(p,e):assert dig(p.read_bytes())=={k:e[k] for k in ('bytes','sha256','git_blob')},str(p)
def js(p,o):assert not p.exists(),str(p);p.write_text(json.dumps(o,indent=2)+'\n')
assert not (W/'manifest.json').exists() and not (W/'stage/attempts').exists()
C=json.loads((W/'config.json').read_bytes());M=json.loads((P/'path_map.json').read_bytes());R=json.loads((P/'review.json').read_bytes())
assert pin(P/'path_map.json')['git_blob']=='8689b15334d2bbee99f380d9cfc2ef628a277ae2'
for e in M['payloads']+M['references']:exact(P/e['path'],e)
assert R['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_PENDING_ROOT_NATIVE' and R['reviewer']=='issue_frontier' and R['candidate_author']=='Root' and R['candidate_authorship_by_reviewer'] is False
assert R['executed_static_checks']=={'passed':104,'failed':0}
assert len(R['substantive_assessments'])==20 and all(a['status']=='PASS_SOURCE_ASSESSMENT' for a in R['substantive_assessments'])
assert R['counts']['full_theorems']==R['counts']['axiom_endpoints']==3 and R['counts']['predicates']==0
D=json.loads((W/'delta/review.json').read_bytes());DM=json.loads((W/'delta/path_map.json').read_bytes())
assert pin(W/'delta/path_map.json')['git_blob']=='d83002308d43dc26310728c6a236255a1a104725'
for e in DM['payloads']:exact(W/'delta'/e['path'],e)
assert D['status']=='PASS_DELTA_SOURCE_REVIEW_PENDING_ROOT_NATIVE' and D['reviewer']=='issue_frontier' and D['candidate_authorship_by_reviewer'] is False
assert D['executed_checks']=={'passed':32,'failed':0} and len(D['assessments'])==4 and all(a['result']=='PASS' for a in D['assessments']) and not D['remaining_findings']
exact(P/'reference/BSevenElevenTightening.lean',R['source'])
exact(Path(C['source']['path']),D['selected_source'])
exact(Path(C['audit']['path']),R['audit']);exact(Path(C['audit']['path']),D['audit'])
exact(Path(C['source_plan']['path']),D['selected_plan'])
oldplan=json.loads((P/'reference/dependency_plan.json').read_bytes());newplan=json.loads(Path(C['source_plan']['path']).read_bytes())
assert oldplan['providers']==newplan['providers'] and oldplan['topological_order']==newplan['topological_order'] and oldplan['imports']==newplan['imports']
exact(W/'original_failure/outcome.json',D['original_failure']['outcome']);exact(W/'original_failure/strict-build.log',D['original_failure']['log'])

assert len(C['providers'])==C['provider_count']==128 and C['full_theorems']==3 and C['predicates']==0
assert C['seconds_per_action']==1200 and C['address_space_bytes']==8589934592 and C['threads']==1
assert C['allowed_axioms']==['propext','Classical.choice','Quot.sound']
for r in C['providers']:
 for k in ('source','object'):exact(Path(r[k]['path']),r[k])
for k in ('compiler','checker'):exact(Path(C[k]['path']),C[k])
for p in [W/'prepare.py',W/'run.py',W/'seal.py']:ast.parse(p.read_text())
assert pin(W/'reference_gate_utility.py')['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
(W/'config.pre-peer.json').write_bytes((W/'config.json').read_bytes())
C['independent_source_peer']={'map':pin(P/'path_map.json'),'review':pin(P/'review.json'),'checks':pin(P/'checks.json'),'static_pass':104,'static_fail':0,'mathematical_assessments':20,'prior_participation_disclosed':True,'native_actions':0,'exact_delta':{'map':pin(W/'delta/path_map.json'),'review':pin(W/'delta/review.json'),'checks':32,'assessments':4},'original_failure':D['original_failure']}
(W/'config.json').write_text(json.dumps(C,indent=2)+'\n')
js(W/'peer_binding.json',{'status':'EXACT_INDEPENDENT_PEER_BOUND_NO_NATIVE','previous_config':pin(W/'config.pre-peer.json'),'selected_config':pin(W/'config.json'),'peer':C['independent_source_peer'],'source':C['source'],'audit':C['audit'],'native_actions':0})
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not p.is_relative_to(W/'stage/lib'))
js(W/'manifest.json',{'schema':'p196.seven-eleven-tightening.frozen-controls.v1','status':'PREPARED_UNEXECUTED','peer_status':'COMPLETE_INDEPENDENT_SOURCE_REVIEW_NO_FINDINGS','source':C['source'],'audit':C['audit'],'files':[pin(p) for p in files],'provider_count':128,'full_theorems':3,'predicates':0,'axiom_endpoints':3,'independent_source_peer':C['independent_source_peer'],'native_actions':0})
print(json.dumps({'status':'SEALED_NO_NATIVE','manifest':pin(W/'manifest.json'),'frozen_files':len(files),'peer_checks':104,'peer_assessments':20}))
