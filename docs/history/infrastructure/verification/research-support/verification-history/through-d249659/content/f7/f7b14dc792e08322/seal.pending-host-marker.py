#!/usr/bin/env python3
"""Root host relay: bind the completed independent peer and freeze the exact four-gate context."""
from pathlib import Path
import ast,json,sys
sys.dont_write_bytecode=True
from portable_common import capsule,dig,exact,gate_body,graph,imports,norm,pin,put_json
W=Path(__file__).resolve().parent;R=W/'stage'
assert len(sys.argv)==2,'Usage: seal.py REVIEWED_CAPSULE_SHA256'
M,K=capsule(W,sys.argv[1])
assert not (W/'manifest.json').exists() and not (R/'attempts').exists() and not (R/'accepted.json').exists()
C=json.loads((W/'config.json').read_bytes());plan=json.loads((W/'input/dependency_plan.json').read_bytes())
prep=json.loads((W/'preparation.json').read_bytes())
assert prep['status']=='PASS_PREPARED_NO_NATIVE' and prep['new_native_actions']==0
binding=json.loads((W/'peer_binding.json').read_bytes())
assert binding==K['independent_source_peer']
assert binding['status']=='COMPLETE_INDEPENDENT_SOURCE_REVIEW_NO_FINDINGS'
exact(W/'peer/path_map.json',binding['map'])
assert binding['map']['git_blob']=='1d3797f8075bbb9d476e30e78295d0e8d3777ff1'
PM=json.loads((W/'peer/path_map.json').read_bytes())
for row in PM['payloads']:exact(W/'peer'/Path(row['path']).name,row)
review=json.loads((W/'peer/review_selected.json').read_bytes())
original=json.loads((W/'peer/review_original.json').read_bytes())
exact(W/'peer/review_selected.json',binding['selected_report'])
assert review['status']=='SOURCE_API_PASS_NATIVE_PENDING' and review['reviewer']=='/root'
assert review['source_author']=='/root/issue_frontier'
assert review['role_disclosure']==binding['role_disclosure']
assert review['passed']==393 and review['failed']==0 and review['delta_passed']==57
assert len(review['delta_checks'])==57 and all(x['passed'] for x in review['delta_checks'])
assert original['passed']==336 and original['failed']==0
assert original['status']=='SOURCE_API_REVIEW_WITH_DEDUP_FINDING_NATIVE_UNCALLED'
assert len(review['mathematical_scope_assessments'])==18 and not review['open_findings']
assert any(x['id']=='DEDUP-1' and x['status']=='RESOLVED_BY_SELECTED_DIRECT_ACCEPTED_ALIASES' for x in review['resolved_findings'])
assert review['full_theorem_assertions']==review['definition_signatures']==review['definition_body_assertions']==3
assert review['axiom_endpoint_count']==6 and review['provider_count']==132 and review['p196_graph_nodes']==133
assert review['native_actions']==review['accepted_dependency_rebuilds']==review['accepted_dependency_replays']==0
exact(C['source']['path'],review['source']);exact(C['audit']['path'],review['audit'])
exact(W/'input/dependency_plan.json',review['dependency_plan'])
assert norm(C['source'])==norm(K['source']) and norm(C['audit'])==norm(K['audit'])
assert C['provider_count']==132 and len(C['providers'])==132 and C['full_theorems']==3 and C['predicates']==3
assert C['predicate_body_audits']==3 and C['axiom_endpoints']==6
assert C['seconds_per_action']==1200 and C['address_space_bytes']==8589934592 and C['threads']==1
assert C['allowed_axioms']==['propext','Classical.choice','Quot.sound']
assert C['standard_runtime_roots']==['Lean','Std']
graph(plan,imports(C['source']['path']))
for row in C['providers']:
 assert row['original_provider']==plan['providers'][row['module']]
 for kind in ('source','object'):
  exact(row[kind]['path'],row[kind])
  assert norm(row[kind])==norm(plan['providers'][row['module']][kind])
 assert imports(row['source']['path'])==row['imports']
for key in ('compiler','checker'):exact(C[key]['path'],C[key]);assert C[key]==K[key]
assert set((R/'lib').rglob('*.olean'))=={Path(p['object']['path']) for p in C['providers']}
assert set((R/'sources').rglob('*.lean'))=={Path(p['source']['path']) for p in C['providers']}|{Path(C['source']['path'])}
for path in (W/'prepare.py',W/'seal.py',W/'run.py',W/'portable_common.py'):ast.parse(path.read_text())
exact(W/'reference_gate_utility.py',K['utility'])
assert gate_body((W/'run.py').read_text())==gate_body((W/'reference/accepted_run.py').read_text())
assert C['independent_source_peer']=='PENDING_HOST_BINDING'
assert not (W/'config.pre-peer.json').exists()
(W/'config.pre-peer.json').write_bytes((W/'config.json').read_bytes())
C['independent_source_peer']=dict(binding,host_binding_file=pin(W/'peer_binding.json'),
 host_map=pin(W/'peer/path_map.json'),host_selected_report=pin(W/'peer/review_selected.json'))
(W/'config.json').write_text(json.dumps(C,indent=2)+'\n')
put_json(W/'host_peer_binding.json',dict(status='EXACT_COMPLETED_PEER_BOUND_NO_NATIVE',
 previous_config=pin(W/'config.pre-peer.json'),selected_config=pin(W/'config.json'),
 peer=C['independent_source_peer'],source=C['source'],audit=C['audit'],native_actions=0))
files=[]
for path in sorted(W.rglob('*')):
 if path.is_symlink():raise AssertionError('Symlink in frozen context: '+str(path))
 if path.is_file() and '__pycache__' not in path.parts and not path.is_relative_to(R/'lib'):files.append(path)
put_json(W/'manifest.json',dict(schema='p196.six-nine-edge.frozen-controls.v1',status='PREPARED_UNEXECUTED',
 peer_status='COMPLETE_INDEPENDENT_SOURCE_REVIEW_NO_FINDINGS',source=C['source'],audit=C['audit'],
 files=[pin(path) for path in files],provider_count=132,full_theorems=3,predicates=3,predicate_body_audits=3,
 axiom_endpoints=6,independent_source_peer=C['independent_source_peer'],
 original_supplier_qualifications_preserved=True,native_actions=0,accepted_dependency_replays=0,
 capsule_manifest=pin(W/'capsule_manifest.json'),host_preflight_executed=True))
print(json.dumps(dict(status='SEALED_HOST_NO_NATIVE',manifest=pin(W/'manifest.json'),frozen_files=len(files),
 peer_checks=393,peer_assessments=18,providers=132,p196_nodes=133)))
