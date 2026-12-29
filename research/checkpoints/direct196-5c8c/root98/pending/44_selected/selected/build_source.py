from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent
parent=Path('/workspace/library-files/p196-root95-four-four-zero-two-source-5c8c105226cc/BFourFourZeroTwoReturn.lean').read_text()
old=parent.split('def FourFourEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\n/--',1)[0]
assert old.endswith(')))') and '/--' not in old
marker='∃ a b f l c : Nat,'
prefix,fields=old.split(marker,1)
new=prefix+marker+'('+fields[:-2]+') ∧ b=1 ∧ R≠5 ∧ (v=1 → 6≤R)))'
assert new.replace(marker+'(',marker,1).replace(') ∧ b=1 ∧ R≠5 ∧ (v=1 → 6≤R)))','))',1)==old
header='''import P196.Direct196Overflow.BFourFourZeroTwoReturn
import P196.Direct196Overflow.BThirteenZeroTwoExclusion

/-!
Research consumer of the complete accepted44 return and the new1302 exclusion.
The latter dependency is source-only until its own native acceptance is bound.
Preserve the entire old predicate, SAME selected row, both modes, every original
port, map, cut and width corner. Only the growing branch is strengthened: b=1,
R!=5, and v=1 implies R>=6. The v0/R4 corner remains. This removes1302 while
retaining13011 and13911. No earlier witness is selected a second time.
-/
namespace Direct196Overflow.BFourFourSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def FourFourSelectedEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  BFourFourZeroTwoReturn.FourFourEarlierAt t n v d ∧
'''
proof='''

/-- Strengthen the supplied complete history on its SAME selected row.
The nongrowing tuple and both original short-width conditions stay literal. -/
theorem strengthen_same_four_four_return
    (t n v : Nat) (d : Nat → Nat)
    (parent : BFourFourZeroTwoReturn.FourFourEarlierAt t n v d) :
    FourFourSelectedEarlierAt t n v d := by
  refine ⟨parent,?_⟩
  rcases parent with ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,clockR,
    next,mapR,mode⟩
  refine ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,clockR,next,mapR,?_⟩
  rcases mode with nongrowing | growing
  · exact Or.inl nongrowing
  · rcases growing with ⟨one,width,a,b,f,l,c,ports⟩
    have saved := ports
    rcases ports with ⟨abit,bbit,_fbit,_lbit,_cbit,source,
      _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
      _back1,_back2,fixed0,order1,_forward,_reverse,_emission,
      _cut1,_cut2,_cut3,_cut4,_tail,minimum,_corner4,corner5⟩
    have b1 : b=1 := by
      by_cases v0 : v=0
      · exact (fixed0 v0).2.1
      · have v1 : v=1 := by omega
        by_cases different : b=1
        · exact different
        apply False.elim
        have b0 : b=0 := by omega
        have a0 : a=0 := by have order:=order1 v1; omega
        have bad : wordPrefix (columnSum r R) 3=[13,0,2] := by
          simpa only [v1,a0,b0,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
            using source
        exact BThirteenZeroTwoExclusion.actual_thirteen_zero_two_impossible
          (t-1) R r roomR canR bad
    have notFive : R≠5 := by
      intro five
      have forced := corner5 five
      omega
    have six : v=1 → 6≤R := by
      intro v1
      have lower := minimum v1
      omega
    exact Or.inr ⟨one,width,a,b,f,l,c,saved,b1,notFive,six⟩

/-- Keep the accepted original entrance signature and call the old return
exactly once. The new exclusion applies only after its actual row is selected. -/
theorem previous_four_four_zero_or_two_selected
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[4,4,2*v]) :
    FourFourSelectedEarlierAt t n v d := by
  exact strengthen_same_four_four_return t n v d
    (BFourFourZeroTwoReturn.previous_four_four_zero_or_two t n v d vbit room can head)

#print axioms strengthen_same_four_four_return
#print axioms previous_four_four_zero_or_two_selected
#print axioms FourFourSelectedEarlierAt
end Direct196Overflow.BFourFourSelectedReturn
'''
source=header+new+proof
audit='''import P196.Direct196Overflow.BFourFourSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
set_option autoImplicit false

#check (_root_.Direct196Overflow.BFourFourSelectedReturn.strengthen_same_four_four_return :
  (t n v : Nat) → (d : Nat → Nat) →
  _root_.Direct196Overflow.BFourFourZeroTwoReturn.FourFourEarlierAt t n v d →
  _root_.Direct196Overflow.BFourFourSelectedReturn.FourFourSelectedEarlierAt t n v d)

#check (_root_.Direct196Overflow.BFourFourSelectedReturn.previous_four_four_zero_or_two_selected :
  (t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n →
  Canonical (orbit 196 t) d n →
  wordPrefix (columnSum d n) 3=[4,4,2*v] →
  _root_.Direct196Overflow.BFourFourSelectedReturn.FourFourSelectedEarlierAt t n v d)

#check (_root_.Direct196Overflow.BFourFourSelectedReturn.FourFourSelectedEarlierAt :
  Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n v : Nat) (d : Nat → Nat) :
    _root_.Direct196Overflow.BFourFourSelectedReturn.FourFourSelectedEarlierAt t n v d =
    (('''+old+''') ∧ ('''+new+''')) := rfl

#print axioms Direct196Overflow.BFourFourSelectedReturn.strengthen_same_four_four_return
#print axioms Direct196Overflow.BFourFourSelectedReturn.previous_four_four_zero_or_two_selected
#print axioms Direct196Overflow.BFourFourSelectedReturn.FourFourSelectedEarlierAt
'''
(W/'BFourFourSelectedReturn.lean').write_text(source)
(W/'BFourFourSelectedReturn.full2.audit.lean').write_text(audit)
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
record=dict(schema='p196.four-four-selected.literal-definition-inverse.v1',status='SOURCE_ONLY_NATIVE_UNCALLED',source=pin(W/'BFourFourSelectedReturn.lean'),audit=pin(W/'BFourFourSelectedReturn.full2.audit.lean'),old_predicate_body=old,new_predicate_body=new,whole_old_predicate_conjunct=True,old_body_recovered_by_exact_inverse=True,added_growing_conditions=['b=1','R≠5','v=1 → 6≤R'],public_theorems=2,predicate_signatures=1,predicate_body_audits=1,accepted_parent='49b50afac271c6ba30de9d81e6b5954ad21c3bde',pending_dependency='52f87078eb48ca445d4baea1eeec920805d8db90',pending_dependency_native_status='UNCOMPILED_AT_SOURCE_FREEZE',new_predecessor_selections=0,native_calls=0)
(W/'definition_inverse.json').write_text(json.dumps(record,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:record[k] for k in ['source','audit']},indent=2))
