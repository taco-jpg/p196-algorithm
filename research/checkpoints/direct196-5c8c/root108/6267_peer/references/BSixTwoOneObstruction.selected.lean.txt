import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. Actual621 exclusion through SAME predecessors.
The accepted arbitrary-fourth one-ten-nine incoming history is reused.
Its fourth bound forces actual310 fourth at most2, while the SAME310
predecessor of actual621 requires a fourth coefficient at least9.
The actual621 theorem has no added width premise: reflected width5 and
the physical width6 carry collision are handled explicitly.
Every private supplier is referenced through Lean's official name constructor.
-/
namespace Direct196Overflow.BSixTwoOneObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice (prefix_two prefix_three)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation mode_twelve_four)
open Actual196BSecondNongrowingRootOneGrowingRestriction (growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "oldGrowingBefore109" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BThreeFourNineReturn
    `Direct196Overflow.BThreeFourNineReturn.growing_before_one_ten_nine))
open Lean in
macro "oldGrowingEmission" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission))
open Lean in
macro "oldNgCell" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "oldNgInverse" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "oldOneOneZero" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.ng_one_one_zero))
open Lean in
macro "oldPrefixFour" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.prefix_three_four))
open Lean in
macro "oldRoomFive" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))

private theorem low_second_nongrowing
    (A B C D : Nat) (positive : 1≤A) (upper : A≤8) (gap : B+1<A)
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[A,B,C,D]) : carry q K=0 := by
  have h0 : nextColumns q K 0=A :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : nextColumns q K 1=B :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have head2 : wordPrefix (nextColumns q K) 2=[A,B] := by
    rw [prefix_two,h0,h1]
  have dead : ∀ s, OverflowTail [B] s (A+9) 1 1 → False := by
    intro s h
    obtain ⟨x,z,_tail,_shape,_xbit,zbit,reverse,emission,_rest⟩ := overflow_uncons h
    have bounds := growing_output_bounds A 1 B x z (by decide) zbit reverse emission
    omega
  exact Actual196FourteenSourceNineReturnSlice.short_forward_nongrowing
    A [B] positive (by omega) dead q K ad (by change 2≤K; omega) head2

theorem actual_one_ten_nine_fourth_le_ten
    (t n : Nat) (d : Nat → Nat) (room : 7≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[1,10,9]) :
    columnSum d n 3≤10 := by
  obtain ⟨r,R,z,f,canR,_width,roomR,_next,maps,one,zbit,fbit,_order,
    source,_low1,_low2,low3,_far1,far2,far3⟩ :=
    oldGrowingBefore109 t n d room can head
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have q2 : q 2=9*z := congrArg (fun xs : List Nat => xs.getD 2 0) source
  change carry q (R-2)=z at far2
  change carry q (R-3)=f at far3
  have emission := oldGrowingEmission q R 3 ad (by decide) (by omega) one
  change nextColumns q R 3=(q 3+carry q 3)%10+(q 2+carry q (R-3))%10 at emission
  rw [low3,q2,far3] at emission
  have current : columnSum d n 3=(q 3+z)%10+(9*z+f)%10 :=
    (maps 3 (by omega)).symm.trans emission
  have reverse : SevenColumn.carry (0+9*z) f=z := by
    have raw := (folded_carry_transition q R 2 (by omega) ad.2.2.2.1).2
    change carry q (R-2)=SevenColumn.carry (q 2) (carry q (R-1-2)) at raw
    simpa only [Nat.sub_sub,Nat.reduceAdd,far2,far3,q2,Nat.zero_add] using raw.symm
  exact (growing_output_bounds 0 z (columnSum d n 3) (q 3) f zbit fbit
    reverse (by simpa only [SevenColumn.lowDigit,Nat.zero_add] using current)).2

theorem actual_three_one_zero_fourth_le_two
    (t n : Nat) (d : Nat → Nat) (room : 7≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,1,0]) :
    columnSum d n 3≤2 := by
  have head4 := oldPrefixFour (columnSum d n) 3 1 0 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 1 0 (columnSum d n 3) d
      (by omega) can head4
      (low_second_nongrowing 3 1 0 (columnSum d n 3) (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := oldNgCell q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := oldNgInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := oldNgCell q R 1 0 1 1 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := oldNgInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := oldNgCell q R 2 1 1 0 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,low3,far3⟩ := oldOneOneZero _ _ _ cell2
  have source : wordPrefix q 3=[1,10,9] := by rw [prefix_three,q0,q1,q2]
  have upper := actual_one_ten_nine_fourth_le_ten (t-1) R r (by omega) canR source
  change q 3≤10 at upper
  have cell3 := oldNgCell q R 3 1 1 (columnSum d n 3) ad (by omega) zero low3 far3
    (maps 3 (by omega))
  obtain ⟨_bound,_lowbit,farbit,forward,reverse,balance⟩ := cell3
  omega

theorem actual_six_two_one_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,2,1]) : False := by
  have room5 := oldRoomFive t n 6 2 1 d can head (by decide) (by decide)
  have currentAd : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=1 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room6 : 6≤n := by
    by_cases wide : 6≤n
    · exact wide
    · have center := currentAd.2.2.2.2 2 (by omega) (by omega)
      rw [d2] at center
      omega
  have head4 := oldPrefixFour (columnSum d n) 6 2 1 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 2 1 (columnSum d n 3) d
      (by omega) can head4
      (low_second_nongrowing 6 2 1 (columnSum d n 3) (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have cell0 := oldNgCell q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := oldNgInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := oldNgCell q R 1 0 0 2 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := oldNgInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := oldNgCell q R 2 0 0 1 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := oldNgInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[3,1,0] := by rw [prefix_three,q0,q1,q2]
  have room7 : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · have R6 : R=6 := by omega
      have collision : carry q 3=1 := by simpa only [R6,Nat.reduceSub] using far3
      change carry q 3=0 at low3
      omega
  have upper := actual_three_one_zero_fourth_le_two (t-1) R r room7 canR source
  change q 3≤2 at upper
  have cell3 := oldNgCell q R 3 0 1 (columnSum d n 3) ad (by omega) zero low3 far3
    (maps 3 (by omega))
  obtain ⟨_bound,_lowbit,farbit,_forward,reverse,_balance⟩ := cell3
  omega

theorem actual_twelve_four_three_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,4,3]) : False := by
  have room := oldRoomFive t n 12 4 3 d can head (by decide) (by decide)
  have head4 := oldPrefixFour (columnSum d n) 12 4 3 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 4 3 (columnSum d n 3) d room can head4
      (mode_twelve_four 4 3 (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := oldNgCell q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := oldNgInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := oldNgCell q R 1 0 0 4 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := oldNgInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := oldNgCell q R 2 0 0 3 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := oldNgInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[6,2,1] := by rw [prefix_three,q0,q1,q2]
  exact actual_six_two_one_impossible (t-1) R r canR source

#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_one_ten_nine_fourth_le_ten
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_three_one_zero_fourth_le_two
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_six_two_one_impossible
#print axioms Direct196Overflow.BSixTwoOneObstruction.actual_twelve_four_three_impossible
end Direct196Overflow.BSixTwoOneObstruction
