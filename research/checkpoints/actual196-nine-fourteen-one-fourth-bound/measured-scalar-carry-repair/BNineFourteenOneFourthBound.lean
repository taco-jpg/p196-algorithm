import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandRZeroIncoming

/-! SOURCE_ONLY_UNCOMPILED.
Lower fourth-column bounds for the retained actual9141 residual.
The original CP162 actual1450 and actual28101 exclusions are reused directly.
Existing private mode exclusions are referenced through official private names.
No accepted proof is copied and no complete10459 exclusion is asserted.
-/
namespace Direct196Overflow.BNineFourteenOneFourthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (OverflowTail)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four first_three_of_four image_four overflow_uncons)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (short_forward_nongrowing actual_nongrowing_four_relation)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted9141Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted9141RZero[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandRZeroIncoming
  let space := `Actual196BandRZeroIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem growing_two_eight_ten_fourth_lower
    (v : Nat) (s : List Nat) (tail : OverflowTail [8,10,v] s 11 1 1) :
    3≤v := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons tail
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,f,_s3,_hs3,_hc,hf,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨aform,alow⟩ := growing_source_balance 2 6 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [alow,aform] at hv2
  rw [aform] at hy2
  obtain ⟨bform,blow⟩ := growing_source_balance 6 4 z b w f
    (by decide) (by decide) hz hb hw hf hy2 hv2 hy3
  rw [alow,blow,bform] at hv3
  rw [bform] at hy3
  have bound := (growing_output_bounds 4 w v c f hw hf hy3 hv3).1
  omega

theorem actual_two_eight_ten_fourth_ge_two
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[2,8,10]) :
    2≤columnSum d n 3 := by
  have room := accepted9141Ten[actual_room_five_of_three] t n 2 8 10 d can head
    (by decide) (by decide)
  have head4 := accepted9141Ten[prefix_three_four] (columnSum d n) 2 8 10 head
  by_cases one : columnSum d n 3=1
  · have target : wordPrefix (columnSum d n) 4=[2,8,10,1] := by
      simpa only [one] using head4
    exact False.elim
      (_root_.Actual196BandRZeroIncoming.actual_two_eight_ten_one_impossible
        t n d room can target)
  by_cases lower : 2≤columnSum d n 3
  · exact lower
  have fourth : columnSum d n 3=0 := by omega
  have target : wordPrefix (columnSum d n) 4=[2,8,10,0] := by
    simpa only [fourth] using head4
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 2 8 10 0 d room can target
      (fun q R ad roomR image =>
        short_forward_nongrowing 2 [8,10,0] (by decide) (by decide)
          (fun s tail => by
            have bound := growing_two_eight_ten_fourth_lower 0 s tail
            omega)
          q R ad (by change 4≤R; exact roomR) image)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) maps).trans target
  have y0 : nextColumns q R 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) image
  have y3 : nextColumns q R 3=0 := congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell0 := accepted9141Ten[ng_cell] q R 0 0 0 2 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have cell1 := accepted9141Ten[ng_cell] q R 1 0 0 8 ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=4 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=0 at far2
  have cell2 := accepted9141Ten[ng_cell] q R 2 0 0 10 ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=5 at source2
  change carry q 3=0 at low3
  change carry q (R-3)=0 at far3
  have cell3 := accepted9141Ten[ng_cell] q R 3 0 0 0 ad (by omega) zero low3 far3 y3
  obtain ⟨source3,_low4,_far4⟩ := accepted9141Ten[ng_zero_zero_zero] _ _ _ cell3
  have source : wordPrefix q 4=[1,4,5,0] := by
    rw [prefix_four,source0,source1,source2,source3]
  exact False.elim
    (_root_.Actual196BandRZeroIncoming.actual_one_four_five_zero_impossible
      (t-1) R r (by omega) canR source)

private theorem ng_lower_from_two_one
    (x y a b : Nat) (lower : 2≤x)
    (cell : accepted9141Ten[NgCell] x 1 0 y a b) : 5≤y := by
  obtain ⟨_bound,lowBit,_farBit,low,_reverse,balance⟩ := cell
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega

private theorem ng_lower_from_five_zero
    (x y a b : Nat) (lower : 5≤x)
    (cell : accepted9141Ten[NgCell] x 0 0 y a b) : 10≤y := by
  obtain ⟨_bound,lowBit,_farBit,low,_reverse,balance⟩ := cell
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> omega

theorem actual_four_seventeen_zero_fourth_ge_five
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[4,17,0]) :
    5≤columnSum d n 3 := by
  have room := accepted9141Ten[actual_room_five_of_three] t n 4 17 0 d can head
    (by decide) (by decide)
  have head4 := accepted9141Ten[prefix_three_four] (columnSum d n) 4 17 0 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 4 17 0 (columnSum d n 3) d room can head4
      (fun q R ad roomR image =>
        short_forward_nongrowing 4 [17,0,columnSum d n 3] (by decide) (by decide)
          (accepted9141RZero[four_seventeen_growing_impossible] 0 (columnSum d n 3))
          q R ad (by change 4≤R; exact roomR) image)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) maps).trans head4
  have y0 : nextColumns q R 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell0 := accepted9141Ten[ng_cell] q R 0 0 0 4 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have cell1 := accepted9141Ten[ng_cell] q R 1 0 0 17 ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=8 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=1 at far2
  have cell2 := accepted9141Ten[ng_cell] q R 2 0 1 0 ad (by omega) zero low2 far2 y2
  obtain ⟨source2,low3,far3⟩ := accepted9141Ten[ng_zero_one_zero] _ _ _ cell2
  change q 2=10 at source2
  change carry q 3=1 at low3
  change carry q (R-3)=0 at far3
  have source : wordPrefix q 3=[2,8,10] := by
    rw [prefix_three,source0,source1,source2]
  have sourceLower := actual_two_eight_ten_fourth_ge_two (t-1) R r canR source
  change 2≤q 3 at sourceLower
  have y3 := maps 3 (by omega)
  have cell3 := accepted9141Ten[ng_cell] q R 3 1 0 (columnSum d n 3)
    ad (by omega) zero low3 far3 y3
  exact ng_lower_from_two_one _ _ _ _ sourceLower cell3

theorem actual_nine_fourteen_one_fourth_ge_ten
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[9,14,1]) :
    10≤columnSum d n 3 := by
  have room := accepted9141Ten[actual_room_five_of_three] t n 9 14 1 d can head
    (by decide) (by decide)
  have head4 := accepted9141Ten[prefix_three_four] (columnSum d n) 9 14 1 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 9 14 1 (columnSum d n 3) d room can head4
      (fun q R ad roomR image =>
        short_forward_nongrowing 9 [14,1,columnSum d n 3] (by decide) (by decide)
          (accepted9141RZero[nine_fourteen_one_growing_impossible] (columnSum d n 3))
          q R ad (by change 4≤R; exact roomR) image)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) maps).trans head4
  have y0 : nextColumns q R 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q R 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q R 2=1 := congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell0 := accepted9141Ten[ng_cell] q R 0 0 0 9 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,low1,far1⟩ :=
    accepted9141Ten[ng_zero_zero_nine_bit] _ _ _ 1 (by decide) cell0
  change q 0=4 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=1 at far1
  have cell1 := accepted9141Ten[ng_cell] q R 1 0 1 14 ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=17 at source1
  change carry q 2=1 at low2
  change carry q (R-2)=0 at far2
  have cell2 := accepted9141Ten[ng_cell] q R 2 1 0 1 ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted9141Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=0 at source2
  change carry q 3=0 at low3
  change carry q (R-3)=0 at far3
  have source : wordPrefix q 3=[4,17,0] := by
    rw [prefix_three,source0,source1,source2]
  have sourceLower := actual_four_seventeen_zero_fourth_ge_five (t-1) R r canR source
  change 5≤q 3 at sourceLower
  have y3 := maps 3 (by omega)
  have cell3 := accepted9141Ten[ng_cell] q R 3 0 0 (columnSum d n 3)
    ad (by omega) zero low3 far3 y3
  exact ng_lower_from_five_zero _ _ _ _ sourceLower cell3

theorem actual_nine_fourteen_one_two_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[9,14,1,2]) : False := by
  have head3 := first_three_of_four (columnSum d n) 9 14 1 2 head
  have lower := actual_nine_fourteen_one_fourth_ge_ten t n d can head3
  have fourth : columnSum d n 3=2 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  omega

end Direct196Overflow.BNineFourteenOneFourthBound

#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_two_eight_ten_fourth_ge_two
#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_four_seventeen_zero_fourth_ge_five
#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_fourth_ge_ten
#print axioms Direct196Overflow.BNineFourteenOneFourthBound.actual_nine_fourteen_one_two_impossible
