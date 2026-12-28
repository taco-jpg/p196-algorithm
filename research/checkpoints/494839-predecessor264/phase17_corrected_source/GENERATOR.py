from pathlib import Path
import json
import sys

R=Path('/workspace/scratch/494839441414')
D=R/'semantic_pending/phase17_three_future'
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse

original=(D/'source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean').read_text()
split=(D/'split/source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean').read_text()
corrected_original=original.replace(
    '((r=2 ∨ r=4 ∨ r=9) ∧ a=0) ∨ ((r=6 ∨ r=8) ∧ a=1)',
    '((r=2 ∨ r=4 ∨ r=6 ∨ r=9) ∧ a=0) ∨ ((r=1 ∨ r=6 ∨ r=8) ∧ a=1)')
corrected_original=corrected_original.replace(
    '(k=2 ∧ (((r=12 ∨ r=14) ∧ a=0) ∨\n    ((r=9 ∨ r=14 ∨ r=16 ∨ r=18) ∧ a=1)))',
    '(k=2 ∧ (((r=12 ∨ r=14 ∨ r=16) ∧ a=0) ∨\n    ((r=9 ∨ r=11 ∨ r=14 ∨ r=16 ∨ r=18) ∧ a=1)))')
assert corrected_original!=original
allowed={0:{(11,1),(16,0)},2:{(12,0),(14,0),(16,0),(9,1),(11,1),(14,1),(16,1),(18,1)},
         5:{(1,1),(6,0)},7:{(2,0),(4,0),(6,0),(9,0),(1,1),(6,1),(8,1)}}
# Reuse only the retained proof-text generator; it performs no Lean or
# mathematical predicate evaluation. The allowed literals above are explicit.
generator=(D/'split_finite_proofs.py').read_text()
emitter=generator[generator.index('new=old\n'):generator.index("assert old.count('#print axioms')")]
environment={'old':corrected_original,'allowed':allowed,'pin':pin}
exec(emitter,environment)
new=environment['new']
target=D/'corrected/source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean'
target.parent.mkdir(parents=True,exist_ok=True);target.write_text(new)
module='P196.W20ScalarT240.Terminal17ThreeFutureAlgebra'
_,oldrows=parse(split,module,'prior/SPLIT_ALGEBRA.lean.txt')
_,newrows=parse(new,module,'source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean.txt')
oldmap={r['name']:r for r in oldrows};newmap={r['name']:r for r in newrows}
regions=[]
for name,oldrow in oldmap.items():
    newrow=newmap[name]
    assert oldrow['type']==newrow['type']
    if oldrow['full']!=newrow['full']:
        regions.append({'name':name,'before':oldrow['full'],'after':newrow['full'],
                        'before_pin':pin(oldrow['full']),'after_pin':pin(newrow['full'])})
undo=new
for region in reversed(regions): undo=undo.replace(region['after'],region['before'])
assert undo==split
inverse={'schema':'P196_PHASE17_TRIPLE_PROFILE_CORRECTION_INVERSE_V1',
    'baseline':pin(split),'current':pin(new),'regions':regions,
    'definition_correction':{'SevenProfile_added_pairs':[[1,1],[6,0]],'TripleProfile_k2_added_pairs':[[11,1],[16,0]]},
    'public_declaration_types_unchanged':True,'profile_meaning_corrected':True,
    'imports_options_audits_unchanged':True,'actual_source_unchanged':'fe12d68fcf22442b0f2ab67a2b58607b9737a791',
    'source_native_invocations':0,'predecessor_native_invocations_known_to_author':0}
(D/'corrected/INVERSE.json').write_text(json.dumps(inverse,ensure_ascii=False,indent=2)+'\n')
diagnosis={'schema':'P196_PHASE17_TRIPLE_PROFILE_SOURCE_DIAGNOSIS_V1',
    'status':'SOURCE_INFERRED_CONTRACT_CORRECTION_NATIVE_PENDING',
    'rejected_predecessors':[pin(original),pin(split)],
    'finding':'The previous profile omitted cases satisfying its own relaxed FutureGate.',
    'explicit_hand_derived_counterexample':{'k':7,'r':1,'bits':[1,0,1,0,0,0,0,0],
        'rows17_through25':[[10,7,1],[1,15,3],[6,7,9],[12,15,9],[9,5],[18,10],[16,10],[14,1],[6]],
        'pair_profile':[7,0,1],'required_heads':[18,14,6],
        'qualification':'Exact equations checked by hand; no new predicate evaluation or caps witness claim.'},
    'corrected_allowed_pairs':{str(k):[list(p) for p in sorted(v)] for k,v in allowed.items()},
    'saved_data_correction':'The added k7 pair(6,0) retains16 additional old records per p11/p15; native acceptance remains pending.',
    'native_invocations':0,'physical_query_invocations':0,'finite_predicate_evaluations':0}
(D/'corrected/DIAGNOSIS.json').write_text(json.dumps(diagnosis,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'source':pin(new),'inverse':pin((D/'corrected/INVERSE.json').read_bytes()),'diagnosis':pin((D/'corrected/DIAGNOSIS.json').read_bytes()),'changed_declarations':[r['name'] for r in regions]},ensure_ascii=False))
