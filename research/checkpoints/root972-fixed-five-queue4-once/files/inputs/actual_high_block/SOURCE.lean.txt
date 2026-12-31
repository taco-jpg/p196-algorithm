import Lean
import P196.Agent104P620Witness.FastInverse
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.BHighCarryShortBlock

/-!
SOURCE_ONLY_UNCOMPILED.
A narrow actual-history exclusion using the saved complete raw1/1/2 rows.
The three literal inverse equalities below are new Lean verification
obligations for those existing records, not newly evaluated research rows.
Every predecessor is obtained from the original canonical predecessor
factory, retaining its full physical map. Clock3 and own width10 are explicit.
No invariant filter or eighth-coordinate assumption is used.
-/
namespace Direct196Overflow.BActualFourEighteenFiveHighBlock
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.BSavedSevenPathEighthObstructions
open Direct196Overflow.BHighCarryShortBlock
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseHighActual[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
/-- Exact whole lists copied from the already saved raw cache records. -/
theorem cached_high_block_rows :
    fastPrefixPredecessors [4,18,5,12,5,12,7]=[[2,9,2,16,2,6,3]] ∧
    fastPrefixPredecessors [2,9,2,16,2,6,3]=[[1,4,11,7,11,2,11]] ∧
    fastPrefixPredecessors [1,4,11,7,11,2,11]=
      [[10,3,17,9,1,1,9],[10,12,17,9,1,1,9]] := by
  constructor
  · decide
  constructor <;> decide

private theorem previous_with_fast_head
    (t n : Nat) (d : Nat → Nat) (w : List Nat)
    (clock : 0<t) (room : 8≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=w) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      n≤K+1 ∧ 7≤K ∧ Admissible K (columnSum e K) ∧
      wordPrefix (columnSum e K) 7∈fastPrefixPredecessors w ∧
      PhysicalStep K n (columnSum e K) (columnSum d n) := by
  obtain ⟨e,K,canE,next,maps⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=n at next
  have upper : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomK : 7≤K := by omega
  have image : wordPrefix (nextColumns q K) 7=w :=
    (reuseHighActual[prefix_congr] (nextColumns q K) (columnSum d n)
      n 7 (by omega) maps).trans head
  have ordinary := actual_mem_prefixPredecessors q K 7 ad (by decide) roomK
  rw [image] at ordinary
  have member : wordPrefix q 7∈fastPrefixPredecessors w :=
    fastPrefixPredecessors_mem_iff.mpr ordinary
  exact ⟨e,K,canE,by omega,roomK,ad,member,⟨next,maps⟩⟩

/-- The saved high-side inverse block cannot occur at an actual canonical row
with three predecessor times and enough width to retain seven coefficients. -/
theorem actual_four_eighteen_five_high_block_impossible
    (t n : Nat) (d : Nat → Nat)
    (clock : 3≤t) (room : 10≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[4,18,5,12,5,12,7]) :
    False := by
  obtain ⟨a,nA,canA,widthA,sevenA,adA,memberA,stepA⟩ :=
    previous_with_fast_head t n d [4,18,5,12,5,12,7]
      (by omega) (by omega) can head
  rw [cached_high_block_rows.1] at memberA
  have headA : wordPrefix (columnSum a nA) 7=[2,9,2,16,2,6,3] :=
    List.mem_singleton.mp memberA
  have roomA : 9≤nA := by omega
  obtain ⟨b,nB,canB,widthB,sevenB,adB,memberB,stepB⟩ :=
    previous_with_fast_head (t-1) nA a [2,9,2,16,2,6,3]
      (by omega) (by omega) canA headA
  rw [cached_high_block_rows.2.1] at memberB
  have headB : wordPrefix (columnSum b nB) 7=[1,4,11,7,11,2,11] :=
    List.mem_singleton.mp memberB
  have roomB : 8≤nB := by omega
  obtain ⟨c,nC,canC,widthC,sevenC,adC,memberC,stepC⟩ :=
    previous_with_fast_head ((t-1)-1) nB b [1,4,11,7,11,2,11]
      (by omega) roomB canB headB
  rw [cached_high_block_rows.2.2] at memberC
  have rowD : SevenRow n (columnSum d n) [4,18,5,12,5,12,7] :=
    ⟨by omega,canonical_admissible _ _ _ can,head⟩
  have rowA : SevenRow nA (columnSum a nA) [2,9,2,16,2,6,3] :=
    ⟨sevenA,adA,headA⟩
  have rowB : SevenRow nB (columnSum b nB) [1,4,11,7,11,2,11] :=
    ⟨sevenB,adB,headB⟩
  rcases List.mem_cons.mp memberC with headC | lastC
  · have rowC : SevenRow nC (columnSum c nC) [10,3,17,9,1,1,9] :=
      ⟨sevenC,adC,headC⟩
    exact high_carry_three_edges_impossible ⟨0,by decide⟩
      (columnSum d n) (columnSum a nA) (columnSum b nB) (columnSum c nC)
      n nA nB nC rowD rowA rowB rowC stepA stepB stepC
  · have headC : wordPrefix (columnSum c nC) 7=[10,12,17,9,1,1,9] :=
      List.mem_singleton.mp lastC
    have rowC : SevenRow nC (columnSum c nC) [10,12,17,9,1,1,9] :=
      ⟨sevenC,adC,headC⟩
    exact high_carry_three_edges_impossible ⟨1,by decide⟩
      (columnSum d n) (columnSum a nA) (columnSum b nB) (columnSum c nC)
      n nA nB nC rowD rowA rowB rowC stepA stepB stepC

#print axioms cached_high_block_rows
#print axioms actual_four_eighteen_five_high_block_impossible
end Direct196Overflow.BActualFourEighteenFiveHighBlock
