#!/usr/bin/env python3
from pathlib import Path
import json,hashlib
D=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-windows157')
A=D/'author';A.mkdir(exist_ok=True)
P=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-nine-profiles155/author')
Q=Path('/workspace/scratch/p196-manager365-native-recovery/cap-growing-nine-profiles-peer156')
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(s):
 b=s.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
ix=json.loads((D/'native-index.json').read_text());raw={}
for n,p in ix['physical_artifacts'].items():
 s=(D/n).read_text();assert pin(s)==p;raw['native:'+n]=s
for n,p in ix['inline_literals'].items():
 s=p['literal'];assert pin(s)=={k:p[k] for k in ['blob','sha256','bytes']};raw['native:'+n]=s
raw['native:native-index.json']=(D/'native-index.json').read_text()
for n in ['complete_API.json','complete_contract.json','current_closure.json','complete_history.json','final-intake.json','final-index.json','reproduction.json']:raw['parent:'+n]=(P/n).read_text()
for role,path in [('actual_parent_peer',Q/'initial/review.json'),('actual_parent_peer_intake',Q/'intake.json'),('actual_parent_peer_index',Q/'index.json'),('actual_parent_peer_reproduction',Q/'reproduction.json'),('actual_parent_peer_publication',Q/'publication-completion.json')]:raw[role]=path.read_text()
assert pin(raw['actual_parent_peer'])=={'blob':'813ad6f6d8167884535ea7ee6645a8e42efbda9a','sha256':'8ad634e975cb7df8c105b99cb0b9b8d09557309d4a0e14714f092ae4fcef5771','bytes':207929}
math=[
('adjacentWeight','Names the exact sum of the two inherited decimal digit weights; no new carry choices occur.'),
('OrdinaryWindowConstraint','Retains the ordinary inequality and both oriented emitted-nine conditions on the two overlapping weights.'),
('ordinary_window_emissions','Uses the closed ordinary-emission theorem at i and i+1 with every three-column non-nine guard retained.'),
('growing_ordinary_window_constraint','The current complete target language bounds both non-nine emissions; its closed HighNineWord supplies the two nine-neighbor implications.'),
('growing_zero_flanked_source_cases','The two ordinary emissions agree with the middle digit weight. Weight9 retains source18; a source9 is separately retained. All other weights are at most4.'),
('growing_zero_flanked_source_forbidden','Only the two disjoint intervals5..8 and14..17 are excluded, by the exact same complete-source case theorem.'),
('preimage_width_three','The existing growing boundary has head9 and second at least10, so width2 contradicts the same source symmetry; its original width lower bound removes width1.'),
('growing_preimage_high_second_no_third_nine','A third9 makes both adjacent target coefficients at least5 and at most9. Target-nine high-neighbor bounds remove9; the ordinary target sum is then at least10, contradicting its word bound.'),
('growing_preimage_eighteen_third','The second18 fixes the first interior target at8 and the next at9 plus the third source weight. The target-nine exception is excluded; the ordinary bound fixes weight1, retaining source1 or10.'),
('IncomingWithOrdinaryWindows','Keeps the complete prior GrowingNineProfiles record. Every new property is conditional on the SAME actual GrowingEarlier arm and all zero-window alternatives remain explicit.'),
('incoming_with_ordinary_windows','Applies the four new restrictions to the original canonical p,K using the retained full pointwise map and exact K+1=W width.'),
('first_hit_k1_ordinary_windows','Uses the closed first-hit predecessor once and refines that same p,K without selecting new ancestors or dropping either mode.'),
('incoming_zero_flanked_forbidden_forces_nongrowing','Inspects the original disjunction in the preserved record; the given forbidden window contradicts only its growing arm and returns the same nongrowing predecessor.')]
scopes=[
'All13 current declarations and9 endpoints are returned completely; one private proof is local width reasoning, with no attributed proof-body copy.',
'All ordinary windows are quantified over the supplied finite source, rather than a prefix census.',
'The ordinary emission and complete word criterion are reused with their History100/History010 attribution.',
'LocalGrammar/History110 remains unbound after the prior bounded lookup; no repeated search or verification credit occurs.',
'All original FirstHitSegment premises, same canonical witnesses, full maps, widths and both modes remain.',
'Source nine and eighteen remain in the zero-flanked alternatives; no boundary alternative is silently discarded.',
'The second18 boundary retains both third1 and third10.',
'The source-zero-window obstruction excludes only5..8 and14..17 under the stated complete growing-word hypotheses.',
'No converse, whole k1 exclusion, universal two-growth obstruction, Fourteen entrance, or decimal196 proof is claimed.',
'The known non-196 two-growth examples are rejected-route evidence only and are not used as premises of this source.',
'All seven parent source/object pairs are reused without rebuilding or replaying their proofs.',
'The actual Cap1516 parent peer is additive; its original requested-Root labels remain unchanged.',
'The new candidate passed strict/replay/imported9 on its first native attempt; all original source-only labels remain historical.',
'The new object was encoded once. Metadata construction never invokes a native stage, decoder, encoder, network mutation, or parent reproduction.',
'Independent current peer and canonical adoption remain separate pending authorities.']
selected={
'P196.Actual196OneGrowthFirstHitNine':['FirstHitSegment','EntryRestrictions'],
'P196.Actual196OneGrowthFirstHitWord':['digitWeight','LowGrowthWord','CompleteWordEntry','ordinary_adjacent_emission'],
'P196.Actual196OneGrowthFirstHitPreimage':['NongrowingEarlier','GrowingEarlier','IncomingPredecessor','growing_preimage_second_high'],
'P196.Actual196OneGrowthFirstHitGrowingZero':['HighNineWord','growing_preimage_nines_high','IncomingWithGrowingNines'],
'P196.Actual196OneGrowthFirstHitGrowingNineProfiles':['GrowingSourceNineProfile','IncomingWithGrowingNineProfiles','first_hit_k1_growing_nine_profiles']}
cfg={'schema':'Orbit.GrowingWindows.AuthorConfiguration.v1','author':'/root/orbit_route','requested_independent_reviewer':'/root','module':'P196.Actual196OneGrowthFirstHitGrowingWindows','namespace':'Actual196OneGrowthFirstHitGrowingWindows','parent_module':'P196.Actual196OneGrowthFirstHitGrowingNineProfiles','input_pins':{k:pin(s) for k,s in raw.items()},'mathematics':[{'name':n,'assessment':'NATIVE_CLOSED_AUTHOR_DISPOSITION','disposition':d} for n,d in math],'selected_interfaces':selected,'scope':scopes}
(A/'inputs.json').write_text(enc({'schema':'Orbit.GrowingWindows.CompleteAuthorInputs.v1','inputs':raw}));(A/'configuration.json').write_text(enc(cfg))
print(enc({'inputs':len(raw),'bytes':sum(len(x.encode()) for x in raw.values()),'configuration':pin(enc(cfg)),'mathematics':len(math),'scope':len(scopes)}))
