"""Seal an executed source review; no proof/native action."""
from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
def dig(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def write(n,v):
 p=W/n;p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return pin(p)
checks=json.loads((W/'checks.json').read_text())
types=json.loads((W/'public_types.json').read_text())
plan=json.loads((W/'input/author/dependency_plan.json').read_text())
ap=W/'mathematical_assessments.json'
ap.write_text(re.sub(r'\band\b','和',ap.read_text()))
assessments=json.loads(ap.read_text())
assert len(assessments['assessments'])==assessments['assessment_count']==24
assert checks['failed']==0 and checks['passed']==463
report=dict(
 schema='p196.335.independent-full-source-peer.v1',status='PASS_SOURCE_API_REVIEW_PENDING_PARENT_AND_TARGET_NATIVE',
 reviewer='/root/issue_frontier',author='/root',module=plan['target']['module'],
 source=plan['target']['source'],audit=plan['target']['audit'],source_plan=pin(W/'input/author/dependency_plan.json'),
 author_packet=pin(W/'input/author/remote_publication.json'),passed=checks['passed'],failed=0,
 assessment_count=24,unresolved_findings=0,findings=[],
 scope=dict(full_theorem_assertions=5,public_predicates=0,public_endpoints=5,private_new_proofs=6,
            direct_private_aliases=8,complete_used_declarations=26,complete_used_source_bodies=9,
            additional_selective_open_declarations_read=['prefix_two','prefix_four'],
            accepted_provider_count=124,pending_provider_count=1,node_count=126,standard_roots=['Lean','Std']),
 inherited_independent_peer=dict(map='96693022a141480f0c3f796cb0ec3381e37071a5',passed=961,failed=0,assessments=24,
                                source='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d',plan='a35906f385d6004e8398e47aa7fe4c0cf9e558f4',
                                full_peer_payloads_retained=13,old_checker_reexecuted=False),
 historical_boundaries=dict(original_gate_count=3,historical_wall_seconds=1210,gate_upgrade=False,canonical_adoption=False,
                           old349_original_raw_records='LOST_NOT_RECONSTRUCTED',old349_labeled_reproduction_preserved=True,
                           accepted1018_individual_target_acceptance_in_partial_batch=True,no_global_completion_imputed=True),
 pending_dependencies=[dict(module='P196.Direct196Overflow.BSixTwoOneObstruction',source='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d',status='SOURCE_ONLY_AT_REVIEW_FREEZE')],
 disclosure=dict(new_source_authorship=False,earlier_donor_authorship=['P196.Direct196Overflow.BTenEighteenZeroNineReturn'],
                 reviewed_new_use_and_composition_independently=True,reused_supplier_new_credit=0),
 observer_corrections=[dict(kind='reviewer_counter_literal_before_first_checker_execution',detail='Actual source has seven nongrowing relation applications 和 thirty typed getD projections; provisional checker literals six/twenty-two were corrected before execution. Candidate source/audit unchanged.')],
 no_actions=dict(native_lean=0,official_checker=0,transition_queries=0,accepted_object_reads=0,accepted_rebuilds=0,accepted_replays=0,candidate_edits=0),
 evidence=dict(checker='check_review.py',checks='checks.json',types='public_types.json',contracts='supplier_contracts.json',assessments='mathematical_assessments.json'),
 limitations=['No claim of Lean elaboration or kernel acceptance.', 'The sole fresh621 parent remains pending at this source-review freeze.', 'No future377/j=0 composition or global P196 exclusion is asserted.'])
write('review.json',report)
lines=['# Independent review: BThreeThreeFiveObstruction','',
       '**PASS — source/API review; parent 和 target native gates remain pending.**','',
       'Executed static checks: **463/0**. Mathematical/API assessments: **24**. Open findings: **0**.','',
       'The exact source excludes five actual three-column prefixes. Every public statement takes only the actual canonical witness 和 the listed head; the required width 和 clock facts are derived inside the proofs.','',
       '| Public endpoint | Exact head | Extra public width/clock/fourth premise |','|---|---|---|']
for t,h in zip(types['types'],['[3,2,8]','[6,4,17]','[3,3,5]','[6,6,11]','[12,13,3]']):
 lines.append('| `'+t['name'].split('.')[-1]+'` | `'+h+'` | None |')
lines += ['', '## Main source conclusions','',
 'The private301/303 和602/607 exclusions keep their own-width-five guards. Growing335 retains the full physical binary family [12,9a,5+9b], obtains a<=b from reverse carry, 和 discharges the source-width-four corner by reflection. Its three remaining cases reduce to602,607,6417. The source handles zero/nine cells with the dedicated accepted suppliers rather than applying non-nine uniqueness there.','',
 'The entire old124 provider table is literal to Env\'s reviewed621 plan. This review adds only the pending621 parent 和335 target, preserving 126 P196 nodes with Lean/Std roots. All eight official private-name aliases bind exact declarations. Seven reuse the accepted1018 module; the eighth reuses the selected pending621 helper.','',
 '## Review independence 和 authority','',
 'Root authored this candidate. This reviewer previously authored the accepted1018 donor, disclosed in review.json. Its helper reuse receives zero new credit. Env\'s complete independent old124/621 peer is retained; its checks were not replayed. Historical three-gate qualifications, the labeled349 reproduction, 和1018 partial-batch acceptance remain unchanged.','',
 'No Lean/compiler/checker execution, accepted object read, provider replay, transition query, or candidate edit occurred. This is a source review, not kernel acceptance.','',
 '## Exact selected identities','',
 '- Source: `92d5a2360e4a6c0c98270ff6ddb201256ad236eb` (20,989 bytes).',
 '- Full5 audit: `ec1aad24fd0a5b289bdf7d6818b16f4730008c1c` (2,389 bytes).',
 '- Plan: `65cbef96e2bfc8f02f646ce51d3e533e00531e3d` (191,381 bytes).',
 '- Author map: `2f51c28e04183a9a6b99094ed6eb720390755aec`.',
 '- Inherited independent peer: `96693022a141480f0c3f796cb0ec3381e37071a5` (961/0 +24).','',
 '## Detailed assessments','']
for a in assessments['assessments']:lines+=['### '+a['id']+' — '+a['title'],'',a['assessment'],'']
(W/'README.md').write_text('\n'.join(lines)+'\n')
files=[pin(p) for p in sorted(W.rglob('*')) if p.is_file() and p not in [W/'path_map.json',W/'remote_publication_receipt.json'] and '__pycache__' not in p.parts]
mp=dict(schema='p196.335.independent-source-peer-map.v1',status=report['status'],module=plan['target']['module'],
        source=plan['target']['source'],audit=plan['target']['audit'],passed=463,failed=0,assessment_count=24,unresolved_findings=0,
        file_count=len(files),files=files,native_actions=0,candidate_edits=0)
write('path_map.json',mp)
print(json.dumps(dict(map=pin(W/'path_map.json'),report=pin(W/'review.json'),files=len(files),passed=463,assessments=24),ensure_ascii=False))
