import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
A fourth-column lower bound for the retained actual1510 residual family.
Existing head-one, source-balance and output-bound APIs are invoked directly.
The terminal15104 branch is removed; no full10459 exclusion is asserted.
-/
namespace Direct196Overflow.BOneFiveTenFourthLowerBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (OverflowTail)
open _root_.Actual196FourteenSourceNineReturnSlice
  (first_three_of_four image_four overflow_uncons growing_four_frame)
open _root_.Actual196FourteenSourceEighteenZeroReturn (actual_width_four_positive)
open _root_.Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted1510Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem growing_one_five_ten_fourth_lower
    (v : Nat) (s : List Nat) (tail : OverflowTail [5,10,v] s 10 1 1) :
    5≤v := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons tail
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,f,_s3,_hs3,_hc,hf,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨aform,alow⟩ := growing_source_balance 1 4 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [alow,aform] at hv2
  rw [aform] at hy2
  obtain ⟨bform,blow⟩ := growing_source_balance 4 6 z b w f
    (by decide) (by decide) hz hb hw hf hy2 hv2 hy3
  rw [alow,blow,bform] at hv3
  rw [bform] at hy3
  have bound := (growing_output_bounds 6 w v c f hw hf hy3 hv3).1
  omega

theorem actual_one_five_ten_fourth_ge_five
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[1,5,10]) :
    5≤columnSum d n 3 := by
  have room := accepted1510Ten[actual_room_five_of_three] t n 1 5 10 d can head
    (by decide) (by decide)
  have head4 := accepted1510Ten[prefix_three_four] (columnSum d n) 1 5 10 head
  have first : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t n d positive (by omega) can first
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  change carry q R=1 at one
  have width : R+1=n := by simpa [nextWidth,one] using next
  have image := (image_four q R n d (by omega) maps).trans head4
  obtain ⟨_outer,tail⟩ := growing_four_frame 1 5 10 (columnSum d n 3)
    (by decide) (by decide) q R ad (by omega) one image
  exact growing_one_five_ten_fourth_lower (columnSum d n 3) _ tail

theorem actual_one_five_ten_four_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,5,10,4]) : False := by
  have head3 := first_three_of_four (columnSum d n) 1 5 10 4 head
  have lower := actual_one_five_ten_fourth_ge_five t n d can head3
  have fourth : columnSum d n 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  omega

end Direct196Overflow.BOneFiveTenFourthLowerBound

#print axioms Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_fourth_ge_five
#print axioms Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_four_impossible
