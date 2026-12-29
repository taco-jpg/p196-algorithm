import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. The remaining110111 incoming source is selected
as SAME1018119, with all four physical lower/upper ports retained. Reflected
widths4/6, odd centers5/7 and the physical width8 carry collision force its
source width at least9 and the current width at least10.
-/
namespace Direct196Overflow.BOneTenElevenOneReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four image_four actual_width_four_positive
   actual_width_five_three growing_four_frame growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "oneElevenActualPlusNine" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Actual196TwoFourteenOuterLastRows
  `Actual196TwoFourteenOuterAncestry.growing_actual_plus_nine_balance))
open Lean in
macro "oneElevenGrowingEmission" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission))
open Lean in
macro "oneElevenGrowingCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.growing_next_cut))
open Lean in
macro "oneElevenRoomFive" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))

private theorem selected_one_scalar
    (E z f c : Nat) (bound : E≤18) (zbit : z<2) (fbit : f<2) (cbit : c<2)
    (out : 1=(E+z)%10+(2+9*z+f)%10) (reverse : (E+c)/10=f) :
    z=1 ∧ f=0 ∧ E=9 ∧ c=0 := by
  rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  · have small : (2+f)%10=2+f := Nat.mod_eq_of_lt (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,small] at out
    omega
  · rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · have E9 : E=9 := by omega
      have c0 : c=0 := by omega
      exact ⟨rfl,rfl,E9,c0⟩
    · omega

private theorem lift_three_pred_clock (t : Nat) (h : 3≤t-1) : 4≤t := by omega

def OneTenElevenOneEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[1,10,11,1] ∧
  10≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    9≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    wordPrefix (columnSum r R) 4=[10,18,11,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨1,1,1,1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,1,9,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,0,1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨1,1,0,9,true⟩ ∧
    OverflowTail [10,11,1] (segment (columnSum r R) 1 3) 10 1 1

theorem previous_one_ten_eleven_one
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,10,11,1]) :
    OneTenElevenOneEarlierAt t n d := by
  have d0 : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=10 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=11 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=1 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[1,10,11] := by
    rw [prefix_three,d0,d1,d2]
  have room := oneElevenRoomFive t n 1 10 11 d can head3 (by decide) (by decide)
  have positive := actual_width_four_positive t n d (by omega) can
  obtain ⟨r,R,canR,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t n d positive (by omega) can d0
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  change carry q R=1 at one
  change nextWidth q R=n at next
  have width : R+1=n := by simpa [nextWidth,one] using next
  have roomR : 4≤R := by omega
  have image := (image_four q R n d (by omega) maps).trans head
  obtain ⟨first,tail⟩ := growing_four_frame 1 10 11 1
    (by decide) (by decide) q R ad roomR one image
  change q 0=10 at first
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [first]
  obtain ⟨second,low2,pzero⟩ := oneElevenActualPlusNine q R 1 1 1 ad
    (by decide) (by omega) one (by decide) first low1
    (by simpa only [show R-1+1=R by omega] using one)
    ((maps 1 (by omega)).trans d1)
  have far1bit := carry_bounded q R ad.2.2.1 (R-1) (Nat.sub_le R 1)
  have far1 : carry q (R-1)=1 := by
    by_cases zero : carry q (R-1)=0
    · have bad := (pzero zero).1
      omega
    · omega
  have q1 : q 1=18 := by simpa only [far1,Nat.reduceMul,Nat.reduceAdd] using second
  rw [far1] at low2
  obtain ⟨third,low3⟩ := growing_actual_interior_balance q R 2 9 2 1 ad
    (by decide) (by omega) one (by decide) (by decide) (by decide) q1 low2
    (by simpa only [show R-2+1=R-1 by omega] using far1)
    ((maps 2 (by omega)).trans d2)
  let z := carry q (R-2)
  let f := carry q (R-3)
  let c := carry q (R-4)
  have zbit : z<2 := by have h:=carry_bounded q R ad.2.2.1 (R-2) (Nat.sub_le R 2); omega
  have fbit : f<2 := by have h:=carry_bounded q R ad.2.2.1 (R-3) (Nat.sub_le R 3); omega
  have cbit : c<2 := by have h:=carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4); omega
  change q 2=2+9*z at third
  change carry q 3=z at low3
  have emission := oneElevenGrowingEmission q R 3 ad (by decide) (by omega) one
  change nextColumns q R 3=(q 3+carry q 3)%10+(q 2+f)%10 at emission
  rw [third,low3,(maps 3 (by omega)).trans d3] at emission
  have reverse : (q 3+c)/10=f := by
    have raw := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
    change carry q (R-3)=(q 3+carry q (R-1-3))/10 at raw
    simpa only [Nat.sub_sub,Nat.reduceAdd] using raw.symm
  obtain ⟨z1,f0,q3,c0⟩ := selected_one_scalar (q 3) z f c
    (ad.2.2.1 3 (by omega)) zbit fbit cbit emission reverse
  have q2 : q 2=11 := by simpa only [z1,Nat.reduceMul,Nat.reduceAdd] using third
  have far2 : carry q (R-2)=1 := z1
  have far3 : carry q (R-3)=0 := f0
  have far4 : carry q (R-4)=0 := c0
  rw [z1] at low3
  have low4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [q3,low3]
  have source : wordPrefix q 4=[10,18,11,9] := by rw [prefix_four,first,q1,q2,q3]
  have wideR : 9≤R := by
    by_cases wide : 9≤R
    · exact wide
    · rcases (show R=4 ∨ R=5 ∨ R=6 ∨ R=7 ∨ R=8 by omega) with h4 | h5 | h6 | h7 | h8
      · have reflected := ad.2.2.2.1 0 (by omega)
        rw [show R-1-0=3 by omega,first,q3] at reflected
        omega
      · have center := ad.2.2.2.2 2 (by omega) (by omega)
        rw [q2] at center
        omega
      · have reflected := ad.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,q2,q3] at reflected
        omega
      · have center := ad.2.2.2.2 3 (by omega) (by omega)
        rw [q3] at center
        omega
      · have collision := far4
        rw [show R-4=4 by omega,low4] at collision
        omega
  have clockR := actual_width_five_three (t-1) R r (by omega) canR
  have cut1 := oneElevenGrowingCut q R 0 1 1 1 ad (by omega) one low1 far1 (by rw [first])
  have cut2 := oneElevenGrowingCut q R 1 1 1 9 ad (by omega) one low2 far2 (by rw [q1])
  have cut3 := oneElevenGrowingCut q R 2 1 0 1 ad (by omega) one low3 far3 (by rw [q2])
  have cut4 := oneElevenGrowingCut q R 3 1 0 9 ad (by omega) one low4 far4 (by rw [q3])
  exact ⟨can,head,by omega,lift_three_pred_clock t clockR,r,R,canR,ad,
    wideR,clockR,width,next,maps,one,source,low1,far1,low2,far2,low3,far3,
    low4,far4,cut1,cut2,cut3,cut4,tail⟩

theorem actual_one_ten_eleven_one_width
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,10,11,1]) : 10≤n := by
  exact (previous_one_ten_eleven_one t n d can head).2.2.1

#print axioms Direct196Overflow.BOneTenElevenOneReturn.previous_one_ten_eleven_one
#print axioms Direct196Overflow.BOneTenElevenOneReturn.actual_one_ten_eleven_one_width
#print axioms Direct196Overflow.BOneTenElevenOneReturn.OneTenElevenOneEarlierAt
end Direct196Overflow.BOneTenElevenOneReturn
