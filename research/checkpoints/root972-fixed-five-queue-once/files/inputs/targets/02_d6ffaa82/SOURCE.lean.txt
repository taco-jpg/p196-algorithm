import Lean
import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock

/-! SOURCE_ONLY_UNCOMPILED. Immediate actual-D consumer. Complete saved raw singleton; no invariant filter, eighth-state assumption or inverse regeneration. SAME-row symmetry supplies width13 and clock19. -/
namespace Direct196Overflow.BNineSixteenTwelveFourCap
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseNinePrevious[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BActualFourEighteenFiveHighBlock
  let space := `Direct196Overflow.BActualFourEighteenFiveHighBlock
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

set_option maxHeartbeats 0 in
theorem cached_single_predecessor :
    fastPrefixPredecessors [9,16,12,4,12,4,16] = [[4,18,5,12,5,12,7]] := by
  decide +kernel

private theorem thirteen_columns_of_head
    (q : Nat → Nat) (n : Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[9,16,12,4,12,4,16]) : 13≤n := by
  have v0 : q 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have v1 : q 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have v2 : q 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have v3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have v4 : q 4=12 := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have v5 : q 5=4 := congrArg (fun xs : List Nat => xs.getD 5 0) head
  have v6 : q 6=16 := congrArg (fun xs : List Nat => xs.getD 6 0) head
  have widths : 13≤n ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
  rcases widths with large | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12
  · exact large
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,v0,v2] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,v0,v3] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,v0,v4] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,v0,v5] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,v0,v6] at mirror
    omega
  · have mirror := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=5 by omega,v2,v5] at mirror
    omega
  · have mirror := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,v2,v6] at mirror
    omega
  · have mirror := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=6 by omega,v3,v6] at mirror
    omega
  · have mirror := ad.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,v4,v6] at mirror
    omega
  · have mirror := ad.2.2.2.1 5 (by omega)
    rw [show n-1-5=6 by omega,v5,v6] at mirror
    omega

theorem actual_nine_sixteen_twelve_four_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[9,16,12,4,12,4,16]) : False := by
  obtain ⟨e,W,canE,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canE
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have room : 13≤n := thirteen_columns_of_head (columnSum d n) n (by omega) ad head
  have clock : 19≤t := by omega
  obtain ⟨a,nA,canA,widthA,sevenA,adA,memberA,stepA⟩ :=
    reuseNinePrevious[previous_with_fast_head] t n d [9,16,12,4,12,4,16]
      (by omega) (by omega) can head
  rw [cached_single_predecessor] at memberA
  have headA : wordPrefix (columnSum a nA) 7=[4,18,5,12,5,12,7] :=
    List.mem_singleton.mp memberA
  exact Direct196Overflow.BActualFourEighteenFiveHighBlock.actual_four_eighteen_five_high_block_impossible
    (t-1) nA a (by omega) (by omega) canA headA

#print axioms cached_single_predecessor
#print axioms actual_nine_sixteen_twelve_four_impossible
end Direct196Overflow.BNineSixteenTwelveFourCap
