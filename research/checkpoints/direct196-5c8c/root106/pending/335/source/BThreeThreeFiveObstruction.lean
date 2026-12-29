import Lean
import P196.Direct196Overflow.BSixTwoOneObstruction

/-! SOURCE_ONLY_UNCOMPILED. Candidate335,6611,12133 actual exclusions.
The private301/303 and602/607 helpers keep their own width-five premises.
Accepted arbitrary-row inverse, zero/nine cells and balance suppliers are reused.
-/
namespace Direct196Overflow.BThreeThreeFiveObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_four actual_width_four_positive
   short_forward_nongrowing growing_four_frame growing_equal_balance actual_one_large_impossible)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation mode_small_zero_four mode_twelve_four overflow_three_view)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_output_bounds growing_source_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "chainCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "chainInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "chainZeroZero" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_zero))
open Lean in
macro "chainZeroOne" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_one_zero))
open Lean in
macro "chainNineBit" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_zero_nine_bit))
open Lean in
macro "chainPrefixFour" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.prefix_three_four))
open Lean in
macro "chainRoomFive" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))
open Lean in
macro "chainLowSecondMode" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BSixTwoOneObstruction
  `Direct196Overflow.BSixTwoOneObstruction.low_second_nongrowing))

private theorem three_two_scalar
    (A p q : Nat) (bound : A<19) (pbit : p<2) (qbit : q<2)
    (emission : 2=(A+1)%10+(12+p)%10) (reverse : (A+q)/10=p) :
    A=9 ∧ p=0 ∧ q=0 := by
  have p0 : p=0 := by omega
  subst p
  have A9 : A=9 := by omega
  subst A
  exact ⟨rfl,rfl,by omega⟩

private theorem mode_three_two_eight
    (D : Nat) (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[3,2,8,D]) : carry q K=0 := by
  have h0 : nextColumns q K 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : nextColumns q K 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : nextColumns q K 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head3 : wordPrefix (nextColumns q K) 3=[3,2,8] := by rw [prefix_three,h0,h1,h2]
  have dead : ∀ s, OverflowTail [2,8] s 12 1 1 → False := by
    intro s h
    obtain ⟨A,p,_s1,_shape1,bound,pbit,_reverse0,emission1,tail⟩ := overflow_uncons h
    obtain ⟨B,z,_s2,_shape2,_boundB,zbit,reverse1,emission2,_rest⟩ := overflow_uncons tail
    obtain ⟨rfl,rfl,rfl⟩ := three_two_scalar A p z bound pbit zbit emission1 reverse1
    change 8=SevenColumn.lowDigit B 1+9 at emission2
    omega
  exact short_forward_nongrowing 3 [2,8] (by decide) (by decide) dead q K ad
    (by change 3≤K; omega) head3

private theorem mode_six_six_eleven
    (D : Nat) (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[6,6,11,D]) : carry q K=0 := by
  have h0 : nextColumns q K 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : nextColumns q K 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : nextColumns q K 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have head3 : wordPrefix (nextColumns q K) 3=[6,6,11] := by rw [prefix_three,h0,h1,h2]
  have dead : ∀ s, OverflowTail [6,11] s 15 1 1 → False := by
    intro s h
    obtain ⟨A,p,_s1,_shape1,Abound,pbit,reverse0,emission1,tail⟩ := overflow_uncons h
    obtain ⟨B,z,_s2,_shape2,_Bbound,zbit,reverse1,emission2,_rest⟩ := overflow_uncons tail
    obtain ⟨source,low,_order⟩ := growing_equal_balance 6 1 A p z
      (by decide) Abound pbit zbit reverse0 emission1 reverse1
    rw [low,source] at emission2
    rw [source] at reverse1
    have bound := growing_output_bounds 0 p 11 B z pbit zbit
      (by simpa only [Nat.zero_add] using reverse1)
      (by simpa only [Nat.zero_add] using emission2)
    omega
  exact short_forward_nongrowing 6 [6,11] (by decide) (by decide) dead q K ad
    (by change 3≤K; omega) head3

private theorem three_zero_small_impossible
    (t n b : Nat) (d : Nat → Nat) (room : 5≤n) (bit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,0,1+2*b]) : False := by
  have head4 := chainPrefixFour (columnSum d n) 3 0 (1+2*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 0 (1+2*b) (columnSum d n 3) d room can head4
      (mode_small_zero_four 3 (1+2*b) (columnSum d n 3) (Or.inl rfl))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=1+2*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := chainCell q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 1 0 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := chainZeroOne _ _ _ cell1
  have cell2 := chainCell q R 2 1 0 (1+2*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := chainInverse _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  have value : 10*0+(1+2*b-1)/2=b := by omega
  have source : wordPrefix q 3=[1,10,b] := by rw [prefix_three,q0,q1,q2,value]
  exact Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
    (t-1) R b r (by omega) (by omega) canR source

private theorem six_zero_small_impossible
    (t n b : Nat) (d : Nat → Nat) (room : 5≤n) (bit : b<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,0,2+5*b]) : False := by
  have head4 := chainPrefixFour (columnSum d n) 6 0 (2+5*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 0 (2+5*b) (columnSum d n 3) d room can head4
      (mode_small_zero_four 6 (2+5*b) (columnSum d n 3) (Or.inr rfl))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=0 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=2+5*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := chainCell q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 0 0 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := chainZeroZero _ _ _ cell1
  have cell2 := chainCell q R 2 0 0 (2+5*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := chainInverse _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  have value : 10*0+(2+5*b-0)/2=1+2*b := by omega
  have source : wordPrefix q 3=[3,0,1+2*b] := by rw [prefix_three,q0,q1,q2,value]
  exact three_zero_small_impossible (t-1) R b r (by omega) bit canR source

theorem actual_three_two_eight_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,2,8]) : False := by
  have room := chainRoomFive t n 3 2 8 d can head (by decide) (by decide)
  have head4 := chainPrefixFour (columnSum d n) 3 2 8 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 3 2 8 (columnSum d n 3) d room can head4
      (mode_three_two_eight (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell0 := chainCell q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 1 2 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,_far2,_low2⟩ := chainInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have positive := actual_width_four_positive (t-1) R r (by omega) canR
  exact actual_one_large_impossible (t-1) R r positive (by omega) canR q0 (by omega)

theorem actual_six_four_seventeen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,4,17]) : False := by
  have room := chainRoomFive t n 6 4 17 d can head (by decide) (by decide)
  have head4 := chainPrefixFour (columnSum d n) 6 4 17 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 4 17 (columnSum d n 3) d room can head4
      (chainLowSecondMode 6 4 17 (columnSum d n 3) (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=17 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := chainCell q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 0 4 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := chainInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := chainCell q R 2 0 0 17 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := chainInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[3,2,8] := by rw [prefix_three,q0,q1,q2]
  exact actual_three_two_eight_impossible (t-1) R r canR source

private theorem twelve_zero_nine_family_impossible
    (t n a b : Nat) (d : Nat → Nat) (room : 5≤n)
    (abit : a<2) (bbit : b<2) (order : a≤b)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,9*a,5+9*b]) : False := by
  have head4 := chainPrefixFour (columnSum d n) 12 (9*a) (5+9*b) head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 (9*a) (5+9*b) (columnSum d n 3) d room can head4
      (mode_twelve_four (9*a) (5+9*b) (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9*a := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=5+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := chainCell q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 0 (9*a) ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,low2,far2⟩ := chainNineBit _ _ _ a abit cell1
  have cell2 := chainCell q R 2 0 a (5+9*b) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := chainInverse _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  rcases (show a=0 ∨ a=1 by omega) with a0 | a1
  · have value : 10*a+(5+9*b-0)/2=2+5*b := by omega
    have source : wordPrefix q 3=[6,0,2+5*b] := by
      rw [prefix_three,q0,q1,q2,value,a0]
    exact six_zero_small_impossible (t-1) R b r (by omega) bbit canR source
  · have b1 : b=1 := by omega
    have source : wordPrefix q 3=[6,4,17] := by rw [prefix_three,q0,q1,q2,a1,b1]
    exact actual_six_four_seventeen_impossible (t-1) R r canR source

theorem actual_three_three_five_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,3,5]) : False := by
  have room := chainRoomFive t n 3 3 5 d can head (by decide) (by decide)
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
    · exfalso
      have cell0 := chainCell q R 0 0 0 3 ad (by omega) zero rfl
        (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
      obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
        (by decide) (by decide) (by decide) (by decide)
      have cell1 := chainCell q R 1 0 1 3 ad (by omega) zero low1 far1
        ((maps 1 (by omega)).trans d1)
      obtain ⟨q1,_far2,_low2⟩ := chainInverse _ _ _ _ _ _ cell1
        (by decide) (by decide) (by decide) (by decide)
      have olderPositive := actual_width_four_positive (t-1) R r roomR canR
      exact actual_one_large_impossible (t-1) R r olderPositive (by omega) canR q0 (by omega)
    · have bound := carry_bounded q R ad.2.2.1 R (Nat.le_refl R)
      omega
  have current4 := chainPrefixFour (columnSum d n) 3 3 5 head
  have image4 := (image_four q R n d (by omega) maps).trans current4
  obtain ⟨q0,tail⟩ := growing_four_frame 3 3 5 (columnSum d n 3)
    (by decide) (by decide) q R ad roomR one image4
  obtain ⟨A,B,C,a,b,f,c,shape,Abound,Bbound,_Cbound,abit,bbit,fbit,_cbit,
    reverse0,emission1,reverse1,emission2,reverse2,_emission3,_reverse3⟩ :=
    overflow_three_view 3 5 (columnSum d n 3) 12 _ tail
  obtain ⟨Aeq,Alow,_aone⟩ := growing_equal_balance 3 1 A a b
    (by decide) Abound abit bbit reverse0 emission1 reverse1
  have sourceReverse : SevenColumn.carry (0+9*a) b=a := by
    simpa only [Aeq,Nat.zero_add] using reverse1
  have sourceEmission : 0+5=SevenColumn.lowDigit B a+SevenColumn.lowDigit (0+9*a) b := by
    simpa only [Alow,Aeq,Nat.zero_add] using emission2
  obtain ⟨Beq,_Blow⟩ := growing_source_balance 0 5 a B b f
    (by decide) (by decide) abit Bbound bbit fbit sourceReverse sourceEmission reverse2
  have order : a≤b := by
    change (0+9*a+b)/10=a at sourceReverse
    omega
  have q1 : q 1=9*a := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) shape
    change q 1=A at h
    exact h.trans Aeq
  have q2 : q 2=5+9*b := by
    have h := congrArg (fun xs : List Nat => xs.getD 1 0) shape
    change q 2=B at h
    exact h.trans Beq
  have source : wordPrefix q 3=[12,9*a,5+9*b] := by rw [prefix_three,q0,q1,q2]
  have wide : 5≤R := by
    by_cases enough : 5≤R
    · exact enough
    · have reflected := ad.2.2.2.1 1 (by omega)
      rw [show R-1-1=2 by omega,q1,q2] at reflected
      omega
  exact twelve_zero_nine_family_impossible (t-1) R a b r wide abit bbit order canR source

theorem actual_six_six_eleven_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,6,11]) : False := by
  have room := chainRoomFive t n 6 6 11 d can head (by decide) (by decide)
  have head4 := chainPrefixFour (columnSum d n) 6 6 11 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 6 6 11 (columnSum d n 3) d room can head4
      (mode_six_six_eleven (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := chainCell q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 0 6 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := chainInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := chainCell q R 2 0 0 11 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := chainInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[3,3,5] := by rw [prefix_three,q0,q1,q2]
  exact actual_three_three_five_impossible (t-1) R r canR source

theorem actual_twelve_thirteen_three_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,13,3]) : False := by
  have room := chainRoomFive t n 12 13 3 d can head (by decide) (by decide)
  have head4 := chainPrefixFour (columnSum d n) 12 13 3 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 13 3 (columnSum d n 3) d room can head4
      (mode_twelve_four 13 3 (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := chainCell q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := chainInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := chainCell q R 1 0 0 13 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := chainInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := chainCell q R 2 0 1 3 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := chainInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[6,6,11] := by rw [prefix_three,q0,q1,q2]
  exact actual_six_six_eleven_impossible (t-1) R r canR source

#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_three_two_eight_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_six_four_seventeen_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_three_three_five_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_six_six_eleven_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_twelve_thirteen_three_impossible
end Direct196Overflow.BThreeThreeFiveObstruction
