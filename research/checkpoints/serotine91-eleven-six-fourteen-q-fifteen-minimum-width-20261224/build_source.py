from pathlib import Path
import hashlib
import json
import re

B = Path('/workspace/scratch/ab208c869d0b/research_cache')
P = B/'q_fifteen_incoming_coupling'/'ElevenSixFourteenQFifteenIncomingCoupling.lean.txt'
G = B/'q15_seventh'/'revisions'/'r1'/'Q1127161715SeventhRestriction.lean.txt'
O = B/'q_fifteen_minimum_width'
O.mkdir(exist_ok=True)
parent = P.read_text()
start = parent.index('theorem actual196_q15_incoming_coupling\n')
stop = parent.index(':= by',start)
declaration = parent[start:stop]
parameters, conclusion = declaration.split(' :\n',1)
parameters = parameters.split('\n',1)[1]
original = (B/'q_sixteen_tail_attachment'/'ElevenSixFourteenQSixteenTailAttachment.lean.txt').read_text()
future_parameters = original[original.index('    (hcQ :'):original.index(' :\n', original.index('    (hcQ :'))]
goal = '''    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 15 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    W 0 = 9 ∧ (∀ i, i < L+1 → W i ≤ 9) ∧
    15 ≤ L ∧
    (Q 6=0 ∨ Q 6=3 ∨ Q 6=4 ∨ Q 6=5 ∨ Q 6=8 ∨ Q 6=9 ∨
      Q 6=12 ∨ Q 6=13 ∨ Q 6=14 ∨ Q 6=17 ∨ Q 6=18) ∧
    (S 6=5 ∨ S 6=6 ∨ S 6=9 ∨ S 6=10 ∨ S 6=11 ∨ S 6=14 ∨ S 6=15) ∧
    (Z 6≤4 ∨ Z 6=9 ∨ (10≤Z 6 ∧ Z 6≤14))'''
name='actual196_q15_minimum_width'
module='P196.Direct196Nongrowth.ElevenSixFourteenQFifteenMinimumWidth'
header='''import P196.Direct196Nongrowth.ElevenSixFourteenQFifteenIncomingCoupling
import P196.Direct196Nongrowth.Q1127161715SeventhRestriction

/-! Whole-parent actual Q15 attachment, with the generic seventh-coefficient
profile and a derived width lower bound of fifteen. Source only until the
original strict compilation, same-object replay and full imported audit. -/
namespace '''+module+'''
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''
new_declaration = 'theorem '+name+'\n'+parameters+'\n'+future_parameters+' :\n    (\n'+conclusion.rstrip()+'\n    ) ∧ (\n'+goal+'\n    ) '
body=(B/'q_fifteen_minimum_width_body.lean.txt').read_text()
source=header+new_declaration+':= by\n'+body+'\n#print axioms '+name+'\nend '+module+'\n'
source_path=O/'ElevenSixFourteenQFifteenMinimumWidth.lean.txt'
source_path.write_text(source)
audit_header='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
example=new_declaration.replace('theorem '+name,'example',1)+':=\n  '+module+'.'+name+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit=audit_header+example+'\n#print axioms '+module+'.'+name+'\n'
(O/'ImportedAudit.lean.txt').write_text(audit)
metadata={'module':module,'endpoints':[module+'.'+name],'type_examples':[example],'audit_header':audit_header,'audit_layout':'batched'}
(O/'ENDPOINTS.json').write_text(json.dumps(metadata,indent=2,ensure_ascii=False)+'\n')
def pin(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()}
checks={
 'one_public_endpoint':len(re.findall(r'^theorem ',source,re.M))==1,
 'whole_parent_conclusion_retained':conclusion.rstrip() in new_declaration,
 'original_current_premises_retained':parameters in new_declaration,
 'only_existing_future_clock_and_palindrome_added':future_parameters in original,
 'same_supplied_row': 'let u := columnSum d L' in body,
 'same_three_ng_successors':all(x in body for x in ['let T := nextColumns u L','let R := nextColumns T L','let Q := nextColumns R L']),
 'six_step_canonical_representation':'iterPairs_representation (orbit 196 t) d u L 6 hd' in body,
 'typed_outer_nine_contradiction':'have hW0 : W 0 = 9 := hphysical.1' in body,
 'width13_uses_actual_center': 'hu.2.2.2.2 6' in body,
 'width14_uses_all_four_actual_cases':'rcases hUCases with h1 | h2 | h3 | h9' in body,
 'no_holes_or_new_axioms':not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b',source),
 'width_is_conclusion_not_premise':'(hL : 6 ≤ L)' in parameters and '(hL : 15' not in parameters,
 'full1_audit_exact':example in audit,
}
assert all(checks.values()), checks
(O/'STATIC_CHECKS.json').write_text(json.dumps({'status':'AUTHOR_STRUCTURE_ONLY_NOT_NATIVE_VERIFIED','checks':checks},indent=2)+'\n')
provenance={'status':'COMPLETE_SOURCE_PENDING_INDEPENDENT_REVIEW_AND_NATIVE','author':'root','source':pin(source.encode()),'audit':pin(audit.encode()),'full_types':1,'parents':[{'path':str(P),'pin':pin(P.read_bytes()),'status':'Source complete, independent root review underway'},{'path':str(G),'pin':pin(G.read_bytes()),'status':'Independent Support original review48+14; R1 delta review pending'}],'new_inverse_orbit_evaluations':0,'native_executions':0,'mathematical_scope':'SAME actual current6/14 row, six-step clock000100, palindrome at t+7; preserve complete incoming coupling, Q15 implies the whole generic coefficient profile and L>=15.'}
(O/'PROVENANCE.json').write_text(json.dumps(provenance,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'source':provenance['source'],'audit':provenance['audit'],'author_checks':len(checks)},indent=2))
