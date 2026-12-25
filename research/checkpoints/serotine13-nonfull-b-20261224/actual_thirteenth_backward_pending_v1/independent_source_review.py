"""Static source/API review record; no Lean or physical computation."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
R=Path(__file__).resolve().parent
S=R/'BThirteenthActualBackwardBoundary.lean.txt'
A=R/'BThirteenthActualBackwardBoundary.ImportedAudit.lean.txt'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(S)=='44e8ec0b3c94508540d4c16ad4ad5ebd9dd4b92bf51789fd06ac320e2cf37f96'
assert sha(A)=='ab25b5b18642c5361f05759f41cfed1e4db61e62d27dc7beac236f37de261769'
s=S.read_text();a=A.read_text()
names=['actual_typed_thirteen_boundary','actual_backward_boundary_membership']
assert re.findall(r'^theorem (\w+)',s,re.M)==names
assert re.findall(r'^#print axioms (\w+)',s,re.M)==names
assert re.findall(r'^#print axioms (\w+)',a,re.M)==names
assert len(re.findall(r'^example :',a,re.M))==2
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^(?:private\s+)?axiom\b',s,re.M)
for j in range(13):
    assert 'have hp'+str(j)+' :' in s and 'have hi'+str(j)+' :' in s
assert s.count('TypedFlush.cons hp')==25
assert 'refine ⟨?_,?_,h12⟩' in s
assert '(rowTypes13.take 12) ((ports13 k q k).take 12)' in s
assert a.count('(rowTypes13.take 12) ((ports13 k q k).take 12)')==1
dependencies={
 'foundation':R.parent/'p196_original_sharp_guard/review_sources/LychrelDigitSums.lean.txt',
 'physical_defs':R.parent/'p196_twelfth_recovery/original_5000/accepted_physical_sources/Agent107TransducerDefs.lean',
 'accepted_tail_api':R.parent/'nonfull_b_thirteenth_canonical_run51687877016/evidence/frozen_packet/accepted_research_sources/DeltaOneTripleOverflowActual.lean.txt',
 'accepted_relation_defs':R.parent/'nonfull_b_thirteenth_canonical_run51687877016/evidence/frozen_packet/accepted_research_sources/DeltaOneTripleOverflowDefs.lean.txt',
 'pending_width_api':R.parent/'p196_thirteenth_actual_search_adapter/BThirteenthActualSearch.lean.txt',
 'pending_boundary_api':R.parent/'p196_thirteenth_backward_boundary/BThirteenthBackwardBoundarySpec.lean.txt'}
review={
 'schema':'p196-r13-actual-backward-boundary-independent-source-review-v1',
 'status':'PASS_SOURCE_API_AND_FULL_INTENDED_TYPES_NATIVE_PENDING',
 'at_utc':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'full_audit_sha256':sha(A),
 'review_script_sha256':sha(Path(__file__)),'public_endpoints':names,
 'dependency_sources_read':{k:{'path':str(p),'sha256':sha(p)} for k,p in dependencies.items()},
 'review_findings':[
  'actual_port_domain uses the original actualState fields. Both carries are bounded through carry_bounded on the SAME q; the overflow delay is the bounded extended digit, and normalization changes only started.',
  'The odd centre is even by the original Admissible reflection-fixed index condition. Its original bound18 gives the digit quotient less than10; no arbitrary middle coefficient is declared canonical.',
  'The thirteen row types are exactly (0,0,odd),(1,0,odd),(0,1,even),(0,1,even),(1,1,even),(0,1,odd),(0,1,odd),(0,1,odd),(1,1,odd),(1,2,even),(0,2,odd),(0,2,odd),(0,2,odd).',
  'Every PhysicalTail is assembled from the supplied original q and complete nextColumns joins. The even/odd overflow terminal calls match the accepted exported tail APIs and the chronological widths.',
  'The13-row TypedFlush and12-row prefix use identical hp0..hp11, hi0..hi11, h0..h11 witnesses. The separate final h12 keeps the SAME q12 paired tail and centre; no independent coordinate projection is introduced.',
  'The public membership endpoint applies typed_flush_backward_complete only to the full SAME typed chain and rewrites precisely the supplied final11,11,0 coefficients.',
  'Both imported audit examples preserve all k/q, width, admissibility, clock, complete-join and final-tail hypotheses and outputs. The hk binder is needed for interior coefficient bounds; no new unused-binder problem was identified.'
 ],
 'scope_limits':['The imported BThirteenthActualSearch and new boundary specification remain pending native verification.',
  'This is a generic supplied-history adapter, not an actual196 existence or graph-closure assertion.',
  'The restricted final source tail15,5,0 still requires its SAME full-word hypothesis; the theorem preserves the necessary12+1 split.'],
 'candidate_mutated':False,'physical_queries':0,'orbit_evaluations':0,'native_processes':0
}
p=R/'independent_source_review.json';p.write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
print(json.dumps({'receipt':str(p),'sha256':sha(p),'status':review['status']}))
