import Lean
import P196.Direct196Overflow.BSixTwoOneObstruction

/-! SOURCE_ONLY_UNCOMPILED_PENDING_621.
The actual6263 branch reaches SAME3131 then SAME110110. The last row's
growing trace forces its fourth coefficient to be at least1, a contradiction.
All three actual exclusions retain their own width-five premises.
-/
namespace Direct196Overflow.BSixTwoSixThreeObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four actual_width_four_positive growing_four_frame)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_output_bounds growing_source_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "zeroFourthPlusNineBalance" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Actual196TwoFourteenOuterLastRows
  `Actual196TwoFourteenOuterAncestry.growing_plus_nine_balance))
open Lean in
macro "zeroFourthNgCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "zeroFourthNgInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "zeroFourthLowSecond" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BSixTwoOneObstruction
  `Direct196Overflow.BSixTwoOneObstruction.low_second_nongrowing))

private theorem one_ten_eleven_zero_growing_impossible
    (s : List Nat) (tail0 : OverflowTail [10,11,0] s 10 1 1) : False := by
  obtain ⟨A,p,_s1,_shape1,Abound,pbit,reverse0,emission1,tail1⟩ :=
    overflow_uncons tail0
  obtain ⟨B,z,_s2,_shape2,Bbound,zbit,reverse1,emission2,tail2⟩ :=
    overflow_uncons tail1
  obtain ⟨Aval,Alow,pzero⟩ := zeroFourthPlusNineBalance 1 1 A p z
    (by decide) Abound pbit zbit reverse0 emission1 reverse1
  have pone : p=1 := by
    by_cases zero : p=0
    · have impossible := (pzero zero).1
      omega
    · omega
  have A18 : A=18 := by omega
  have low1 : SevenColumn.carry A 1=1 := Alow.trans pone
  rw [low1,A18] at emission2
  rw [A18,pone] at reverse1
  obtain ⟨C,r,_s3,_shape3,_Cbound,rbit,reverse2,emission3,_tail3⟩ :=
    overflow_uncons tail2
  obtain ⟨Bval,Blow⟩ := growing_source_balance 9 2 1 B z r
    (by decide) (by decide) (by decide) Bbound zbit rbit reverse1 emission2 reverse2
  rw [low1,Blow,Bval] at emission3
  rw [Bval] at reverse2
  have bound := growing_output_bounds 2 z 0 C r zbit rbit reverse2 emission3
  omega

theorem actual_one_ten_eleven_zero_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,10,11,0]) : False := by
  have positive := actual_width_four_positive t n d (by omega) can
  have first : columnSum d n 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  obtain ⟨r,R,canR,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t n d positive (by omega) can first
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=1 at one
  change nextWidth q R=n at next
  have width : R+1=n := by simpa [nextWidth,one] using next
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨_first,tail⟩ := growing_four_frame 1 10 11 0
    (by decide) (by decide) q R ad (by omega) one image
  exact one_ten_eleven_zero_growing_impossible _ tail

theorem actual_three_one_three_one_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,1,3,1]) : False := by
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 1 3 1 d room can head
      (zeroFourthLowSecond 3 1 3 1 (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=1 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := zeroFourthNgCell q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := zeroFourthNgCell q R 1 0 1 1 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := zeroFourthNgCell q R 2 1 1 3 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := zeroFourthNgCell q R 3 1 0 1 ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨q3,_far4,_low4⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 4=[1,10,11,0] := by rw [prefix_four,q0,q1,q2,q3]
  exact actual_one_ten_eleven_zero_impossible (t-1) R r (by omega) canR source

theorem actual_six_two_six_three_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,2,6,3]) : False := by
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 2 6 3 d room can head
      (zeroFourthLowSecond 6 2 6 3 (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=3 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := zeroFourthNgCell q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := zeroFourthNgCell q R 1 0 0 2 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := zeroFourthNgCell q R 2 0 0 6 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := zeroFourthNgCell q R 3 0 0 3 ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨q3,_far4,_low4⟩ := zeroFourthNgInverse _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 4=[3,1,3,1] := by rw [prefix_four,q0,q1,q2,q3]
  exact actual_three_one_three_one_impossible (t-1) R r (by omega) canR source

#print axioms Direct196Overflow.BSixTwoSixThreeObstruction.actual_one_ten_eleven_zero_impossible
#print axioms Direct196Overflow.BSixTwoSixThreeObstruction.actual_three_one_three_one_impossible
#print axioms Direct196Overflow.BSixTwoSixThreeObstruction.actual_six_two_six_three_impossible
end Direct196Overflow.BSixTwoSixThreeObstruction
