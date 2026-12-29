#!/usr/bin/env python3
from pathlib import Path
import hashlib,json
H=Path(__file__).resolve().parent
S=Path('/workspace/library-files/p196-root109-two-fourteen-twelve-six-source-5c8c105226cc')
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(n,v):(H/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
checks=json.loads((H/'checks.json').read_text());assert checks['failed']==0 and all(x['passed'] for x in checks['checks'])
contracts=json.loads((H/'contracts.json').read_text());inputs=json.loads((H/'input_manifest.json').read_text());graph=json.loads((H/'source_graph.json').read_text())
assessments=json.loads((H/'assessments.json').read_text());assert len(assessments)==24 and all(x['verdict']=='PASS' for x in assessments)
report=dict(schema='p196.214126.independent-source-api-review.v1',status='PASS_SOURCE_ONLY_NATIVE_PENDING',reviewer='/root/lean_environment',author='/root',
 candidate_source=inputs['candidate_source'],candidate_audit=inputs['candidate_audit'],candidate_plan=inputs['candidate_plan'],
 passed=checks['passed'],failed=0,substantive_assessments=len(assessments),unresolved_findings=[],candidate_edits=0,
 full_theorem_assertions=2,predicate_signatures=2,predicate_body_assertions=2,axiom_endpoints=4,
 source_graph=dict(accepted_providers=124,pending_providers=0,nodes=125,provider_P196_edges=graph['P196_provider_edges'],external_runtime_roots=graph['external_runtime_roots']),
 exact_public_contracts=contracts,assessments=assessments,
 limitations=['Independent source/API/mathematical review, not Lean acceptance.','Finite scalar diagnostics do not certify actual orbit realizability.','Accepted provider proof checking is inherited, not repeated. No provider object bytes were read.'],
 roles=dict(candidate_authorship='Root',candidate_edits_by_reviewer=0,historical_participation='Reviewer previously authored accepted BThreeFourNineReturn and contributed historical controller/dependency work; immutable ancestors retain original authority and receive zero new mathematical credit.'),
 native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,provider_object_byte_reads=0,
 evidence={n:pin((H/n).read_bytes()) for n in ['review.py','review_math.py','checks.json','contracts.json','supplier_contracts.json','scalar_checks.json','source_graph.json','input_manifest.json','assessments.json']})
put('review.json',report)
(H/'README.md').write_text('# Independent 214126 source/API review\n\nPASS: '+str(checks['passed'])+' executed checks, zero failures, 和24 substantive assessments. Source7dd73de0, full2 auditbe15980f, 和 plan704170e1 remain unchanged.\n\nThe current214126 row retains its SAME nongrowing1763 predecessor 和 that row\'s complete growing source family. Both full theorem types, both predicate signatures/bodies, all maps/cuts, own-width/clock derivations, all local carry alternatives, 和 source-width7/8 corners were reviewed. Exact124 accepted providers/125 nodes; all actual source imports read.\n\nNo candidate edit, native invocation, provider replay, object-byte read, or theorem acceptance is claimed. Historical qualifications remain literal. See review.json for roles, complete public contracts, evidence pins, 和 assessments.\n')
names=['review.py','review_math.py','finalize_review.py','checks.json','contracts.json','supplier_contracts.json','scalar_checks.json','source_graph.json','input_manifest.json','assessments.json','review.json','README.md']
rows=[dict(relative_path=n,path=str(H/n),**pin((H/n).read_bytes()),custody='NEW_REVIEW_BODY') for n in names]
for r in json.loads((S/'publication_rows.json').read_text()):
 rows.append(dict(relative_path='input/source_packet/'+r['relative_path'],path=r['path'],**{k:r[k] for k in ['bytes','sha256','git_blob']},custody='LITERAL_EXISTING_SOURCE_PACKET',existing_map='29b298f3c8800902637450bfc4099121fff0f486'))
mapping=dict(schema='p196.independent-source-review.path-map.v1',status=report['status'],passed=checks['passed'],failed=0,substantive_assessments=24,unresolved_findings=0,source=inputs['candidate_source'],audit=inputs['candidate_audit'],plan=inputs['candidate_plan'],files=rows,native_actions=0,candidate_edits=0)
put('path_map.json',mapping)
put('publication_plan.json',dict(files=rows+[dict(relative_path='path_map.json',path=str(H/'path_map.json'),**pin((H/'path_map.json').read_bytes()),custody='NEW_REVIEW_MAP')],new_unique_bodies=len(names)+1,existing_source_packet_references=8))
print(json.dumps(dict(report=pin((H/'review.json').read_bytes()),map=pin((H/'path_map.json').read_bytes()),passed=checks['passed'],failed=0,assessments=24),indent=2))
