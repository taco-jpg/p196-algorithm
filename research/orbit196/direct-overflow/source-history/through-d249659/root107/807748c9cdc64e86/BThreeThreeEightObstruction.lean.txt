import Lean
import P196.Direct196Overflow.BThreeThreeFiveObstruction

/-! SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_335.
Actual338 and6616 exclusions, with arbitrary fourth and no supplied width or age.
Root supplied the reduction outline; the retained-scope child authors this source.
All predecessor rows are actual canonical rows selected once per step.
The neutral-nine inverse keeps BOTH649 and6414. Existing scalar/inverse/mode
proofs are referenced by their exact original private names, never reproved.
-/
namespace Direct196Overflow.BThreeThreeEightObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three image_four actual_width_four_positive short_forward_nongrowing
   growing_four_frame growing_equal_balance actual_one_large_impossible)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation mode_small_zero_four mode_twelve_four overflow_three_view)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_output_bounds growing_source_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "cell338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))

open Lean in
macro "inverse338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))

open Lean in
macro "zeroZero338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_zero))

open Lean in
macro "zeroOne338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_one_zero))

open Lean in
macro "nineBit338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_nine_bit))

open Lean in
macro "nineOne338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_one_nine))

open Lean in
macro "eighteen338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_eighteen))

open Lean in
macro "prefixFour338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.prefix_three_four))

open Lean in
macro "roomFive338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))

open Lean in
macro "lowSecond338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BSixTwoOneObstruction
  `Direct196Overflow.BSixTwoOneObstruction.low_second_nongrowing))

open Lean in
macro "threeTwoScalar338" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BThreeThreeFiveObstruction
  `Direct196Overflow.BThreeThreeFiveObstruction.three_two_scalar))

private theorem nongrowing_three_two_or_three_impossible
    (t R B : Nat) (r : Nat → Nat) (room : 4≤R) (lower : 2≤B) (upper : B≤3)
    (can : Canonical (orbit 196 t) r R)
    (zero : carry (columnSum r R) R=0)
    (out0 : nextColumns (columnSum r R) R 0=3)
    (out1 : nextColumns (columnSum r R) R 1=B) : False := by
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ can
  have cell0 := cell338 q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) out0
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 1 B ad (by omega) zero low1 far1 out1
  obtain ⟨q1,_far2,_low2⟩ := inverse338 _ _ _ _ _ _ cell1
    (by omega) (by omega) (by omega) (by decide)
  have positive := actual_width_four_positive t R r room can
  exact actual_one_large_impossible t R r positive (by omega) can q0 (by omega)

private theorem mode_three_two_below_nine
    (v D : Nat) (small : v<9)
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[3,2,v,D]) : carry q K=0 := by
  have h0 : nextColumns q K 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : nextColumns q K 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : nextColumns q K 2=v := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head3 : wordPrefix (nextColumns q K) 3=[3,2,v] := by rw [prefix_three,h0,h1,h2]
  have dead : ∀ s, OverflowTail [2,v] s 12 1 1 → False := by
    intro s h
    obtain ⟨A,p,_s1,_shape1,bound,pbit,_reverse0,emission1,tail⟩ := overflow_uncons h
    obtain ⟨B,z,_s2,_shape2,_boundB,zbit,reverse1,emission2,_rest⟩ := overflow_uncons tail
    obtain ⟨rfl,rfl,rfl⟩ := threeTwoScalar338 A p z bound pbit zbit emission1 reverse1
    change v=SevenColumn.lowDigit B 1+9 at emission2
    omega
  exact short_forward_nongrowing 3 [2,v] (by decide) (by decide) dead q K ad
    (by change 3≤K; omega) head3

private theorem three_two_below_nine_impossible
    (t n v : Nat) (d : Nat → Nat) (room : 5≤n) (small : v<9)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,2,v]) : False := by
  have head4 := prefixFour338 (columnSum d n) 3 2 v head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 2 v (columnSum d n 3) d room can head4
      (mode_three_two_below_nine v (columnSum d n 3) small)
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  exact nongrowing_three_two_or_three_impossible (t-1) R 2 r (by omega)
    (by decide) (by decide) canR zero
    ((maps 0 (by omega)).trans d0) ((maps 1 (by omega)).trans d1)

private theorem six_four_nine_or_fourteen_impossible
    (t n b : Nat) (d : Nat → Nat) (room : 5≤n) (bit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,4,9+5*b]) : False := by
  have head4 := prefixFour338 (columnSum d n) 6 4 (9+5*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 4 (9+5*b) (columnSum d n 3) d room can head4
      (lowSecond338 6 4 (9+5*b) (columnSum d n 3) (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9+5*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 0 4 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := inverse338 _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := cell338 q R 2 0 0 (9+5*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · obtain ⟨q2,_low3,_far3⟩ := nineBit338 _ _ _ 1 (by decide) cell2
    have source : wordPrefix q 3=[3,2,4] := by rw [prefix_three,q0,q1,q2]
    exact three_two_below_nine_impossible (t-1) R 4 r (by omega) (by decide) canR source
  · obtain ⟨q2,_far3,_low3⟩ := inverse338 _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
    have source : wordPrefix q 3=[3,2,7] := by rw [prefix_three,q0,q1,q2]
    exact three_two_below_nine_impossible (t-1) R 7 r (by omega) (by decide) canR source

private theorem twelve_nine_nine_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,9,9]) : False := by
  have head4 := prefixFour338 (columnSum d n) 12 9 9 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 9 9 (columnSum d n 3) d room can head4
      (mode_twelve_four 9 9 (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 0 9 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := nineBit338 _ _ _ 1 (by decide) cell1
  have cell2 := cell338 q R 2 0 1 9 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨_far3,alternatives⟩ := nineOne338 _ _ _ cell2
  rcases alternatives with ⟨q2,_low3⟩ | ⟨q2,_low3⟩
  · have source : wordPrefix q 3=[6,4,9+5*0] := by rw [prefix_three,q0,q1,q2]
    exact six_four_nine_or_fourteen_impossible (t-1) R 0 r (by omega) (by decide) canR source
  · have source : wordPrefix q 3=[6,4,9+5*1] := by rw [prefix_three,q0,q1,q2]
    exact six_four_nine_or_fourteen_impossible (t-1) R 1 r (by omega) (by decide) canR source

private theorem three_two_nine_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,2,9]) : False := by
  have room5 := roomFive338 t n 3 2 9 d can head (by decide) (by decide)
  have currentAd : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have center := currentAd.2.2.2.2 2 (by omega) (by omega)
      rw [d2] at center
      omega
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ := ZeroGapASecondActual.previous_columns t n d positive can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR : 5≤R := by omega
  have one : carry q R=1 := by
    by_cases zero : carry q R=0
    · exact False.elim (nongrowing_three_two_or_three_impossible (t-1) R 2 r
        (by omega) (by decide) (by decide) canR zero
        ((maps 0 (by omega)).trans d0) ((maps 1 (by omega)).trans d1))
    · have bound := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
      omega
  have current4 := prefixFour338 (columnSum d n) 3 2 9 head
  have image4 := (image_four q R n d (by omega) maps).trans current4
  obtain ⟨q0,tail⟩ := growing_four_frame 3 2 9 (columnSum d n 3)
    (by decide) (by decide) q R ad (by omega) one image4
  obtain ⟨A,B,C,a,b,f,c,shape,Abound,Bbound,_Cbound,abit,bbit,_fbit,_cbit,
    _reverse0,emission1,reverse1,emission2,_reverse2,_emission3,_reverse3⟩ :=
    overflow_three_view 2 9 (columnSum d n 3) 12 _ tail
  obtain ⟨rfl,rfl,rfl⟩ := threeTwoScalar338 A a b Abound abit bbit emission1 reverse1
  change 9=(B+1)%10+9 at emission2
  have B9 : B=9 := by omega
  have q1 : q 1=9 := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) shape
    change q 1=9 at h
    exact h
  have q2 : q 2=9 := by
    have h := congrArg (fun xs : List Nat => xs.getD 1 0) shape
    change q 2=B at h
    exact h.trans B9
  have source : wordPrefix q 3=[12,9,9] := by rw [prefix_three,q0,q1,q2]
  exact twelve_nine_nine_impossible (t-1) R r roomR canR source

private theorem six_four_eighteen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,4,18]) : False := by
  have head4 := prefixFour338 (columnSum d n) 6 4 18 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 4 18 (columnSum d n 3) d room can head4
      (lowSecond338 6 4 18 (columnSum d n 3) (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 0 4 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := inverse338 _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := cell338 q R 2 0 0 18 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_low3,_far3⟩ := eighteen338 _ _ _ cell2
  have source : wordPrefix q 3=[3,2,9] := by rw [prefix_three,q0,q1,q2]
  exact three_two_nine_impossible (t-1) R r canR source

private theorem three_zero_even_small_impossible
    (t n b : Nat) (d : Nat → Nat) (room : 5≤n) (bit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,0,2+2*b]) : False := by
  have head4 := prefixFour338 (columnSum d n) 3 0 (2+2*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 0 (2+2*b) (columnSum d n 3) d room can head4
      (mode_small_zero_four 3 (2+2*b) (columnSum d n 3) (Or.inl rfl))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=2+2*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 1 0 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := zeroOne338 _ _ _ cell1
  have cell2 := cell338 q R 2 1 0 (2+2*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := inverse338 _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  have value : 10*0+(2+2*b-1)/2=b := by omega
  have source : wordPrefix q 3=[1,10,b] := by rw [prefix_three,q0,q1,q2,value]
  exact Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
    (t-1) R b r (by omega) (by omega) canR source

private theorem six_zero_even_small_impossible
    (t n b : Nat) (d : Nat → Nat) (room : 5≤n) (bit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,0,4+4*b]) : False := by
  have head4 := prefixFour338 (columnSum d n) 6 0 (4+4*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 0 (4+4*b) (columnSum d n 3) d room can head4
      (mode_small_zero_four 6 (4+4*b) (columnSum d n 3) (Or.inr rfl))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=4+4*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 0 0 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := zeroZero338 _ _ _ cell1
  have cell2 := cell338 q R 2 0 0 (4+4*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := inverse338 _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  have value : 10*0+(4+4*b-0)/2=2+2*b := by omega
  have source : wordPrefix q 3=[3,0,2+2*b] := by rw [prefix_three,q0,q1,q2,value]
  exact three_zero_even_small_impossible (t-1) R b r (by omega) bit canR source

private theorem twelve_eight_family_impossible
    (t n a b : Nat) (d : Nat → Nat) (room : 5≤n)
    (abit : a<2) (bbit : b<2) (order : a≤b)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,9*a,8+9*b]) : False := by
  have head4 := prefixFour338 (columnSum d n) 12 (9*a) (8+9*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 (9*a) (8+9*b) (columnSum d n 3) d room can head4
      (mode_twelve_four (9*a) (8+9*b) (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9*a := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=8+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 0 (9*a) ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := nineBit338 _ _ _ a abit cell1
  have cell2 := cell338 q R 2 0 a (8+9*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := inverse338 _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  rcases (show a=0 ∨ a=1 by omega) with a0 | a1
  · have value : 10*a+(8+9*b-0)/2=4+4*b := by omega
    have source : wordPrefix q 3=[6,0,4+4*b] := by
      rw [prefix_three,q0,q1,q2,value,a0]
    exact six_zero_even_small_impossible (t-1) R b r (by omega) bbit canR source
  · have b1 : b=1 := by omega
    have source : wordPrefix q 3=[6,4,18] := by rw [prefix_three,q0,q1,q2,a1,b1]
    exact six_four_eighteen_impossible (t-1) R r (by omega) canR source

theorem actual_three_three_eight_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,3,8]) : False := by
  have room := roomFive338 t n 3 3 8 d can head (by decide) (by decide)
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps⟩ := ZeroGapASecondActual.previous_columns t n d positive can
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change nextWidth q R=n at next
  have maxWidth : nextWidth q R≤R+1 := by unfold nextWidth; split <;> omega
  have roomR : 4≤R := by omega
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have one : carry q R=1 := by
    by_cases zero : carry q R=0
    · exact False.elim (nongrowing_three_two_or_three_impossible (t-1) R 3 r
        roomR (by decide) (by decide) canR zero
        ((maps 0 (by omega)).trans d0) ((maps 1 (by omega)).trans d1))
    · have bound := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
      omega
  have current4 := prefixFour338 (columnSum d n) 3 3 8 head
  have image4 := (image_four q R n d (by omega) maps).trans current4
  obtain ⟨q0,tail⟩ := growing_four_frame 3 3 8 (columnSum d n 3)
    (by decide) (by decide) q R ad roomR one image4
  obtain ⟨A,B,C,a,b,f,c,shape,Abound,Bbound,_Cbound,abit,bbit,fbit,_cbit,
    reverse0,emission1,reverse1,emission2,reverse2,_emission3,_reverse3⟩ :=
    overflow_three_view 3 8 (columnSum d n 3) 12 _ tail
  obtain ⟨Aeq,Alow,_aone⟩ := growing_equal_balance 3 1 A a b
    (by decide) Abound abit bbit reverse0 emission1 reverse1
  have sourceReverse : SevenColumn.carry (0+9*a) b=a := by
    simpa only [Aeq,Nat.zero_add] using reverse1
  have sourceEmission : 0+8=SevenColumn.lowDigit B a+SevenColumn.lowDigit (0+9*a) b := by
    simpa only [Alow,Aeq,Nat.zero_add] using emission2
  obtain ⟨Beq,_Blow⟩ := growing_source_balance 0 8 a B b f
    (by decide) (by decide) abit Bbound bbit fbit sourceReverse sourceEmission reverse2
  have order : a≤b := by
    change (0+9*a+b)/10=a at sourceReverse
    omega
  have q1 : q 1=9*a := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) shape
    change q 1=A at h
    exact h.trans Aeq
  have q2 : q 2=8+9*b := by
    have h := congrArg (fun xs : List Nat => xs.getD 1 0) shape
    change q 2=B at h
    exact h.trans Beq
  have source : wordPrefix q 3=[12,9*a,8+9*b] := by rw [prefix_three,q0,q1,q2]
  have wide : 5≤R := by
    by_cases enough : 5≤R
    · exact enough
    · have reflected := ad.2.2.2.1 1 (by omega)
      rw [show R-1-1=2 by omega,q1,q2] at reflected
      omega
  exact twelve_eight_family_impossible (t-1) R a b r wide abit bbit order canR source

private theorem mode_six_six_sixteen
    (D : Nat) (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[6,6,16,D]) : carry q K=0 := by
  have h0 : nextColumns q K 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : nextColumns q K 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : nextColumns q K 2=16 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head3 : wordPrefix (nextColumns q K) 3=[6,6,16] := by rw [prefix_three,h0,h1,h2]
  have dead : ∀ s, OverflowTail [6,16] s 15 1 1 → False := by
    intro s h
    obtain ⟨A,p,_s1,_shape1,Abound,pbit,reverse0,emission1,tail⟩ := overflow_uncons h
    obtain ⟨B,z,_s2,_shape2,_Bbound,zbit,reverse1,emission2,_rest⟩ := overflow_uncons tail
    obtain ⟨source,low,_order⟩ := growing_equal_balance 6 1 A p z
      (by decide) Abound pbit zbit reverse0 emission1 reverse1
    rw [low,source] at emission2
    rw [source] at reverse1
    have bound := growing_output_bounds 0 p 16 B z pbit zbit
      (by simpa only [Nat.zero_add] using reverse1)
      (by simpa only [Nat.zero_add] using emission2)
    omega
  exact short_forward_nongrowing 6 [6,16] (by decide) (by decide) dead q K ad
    (by change 3≤K; omega) head3

theorem actual_six_six_sixteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,6,16]) : False := by
  have room := roomFive338 t n 6 6 16 d can head (by decide) (by decide)
  have head4 := prefixFour338 (columnSum d n) 6 6 16 head
  obtain ⟨r,R,canR,_width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 6 16 (columnSum d n 3) d room can head4
      (mode_six_six_sixteen (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=16 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := cell338 q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := inverse338 _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := cell338 q R 1 0 0 6 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := inverse338 _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := cell338 q R 2 0 0 16 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := inverse338 _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[3,3,8] := by rw [prefix_three,q0,q1,q2]
  exact actual_three_three_eight_impossible (t-1) R r canR source

#print axioms Direct196Overflow.BThreeThreeEightObstruction.actual_three_three_eight_impossible
#print axioms Direct196Overflow.BThreeThreeEightObstruction.actual_six_six_sixteen_impossible
end Direct196Overflow.BThreeThreeEightObstruction
