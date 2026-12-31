import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED. Actual59514 cannot have a growing predecessor:
its growing source begins14,(4+9a),(1+9b), so its fourth output is at most11.
Both neutral-nine nongrowing sources are retained on the SAME actual row:
291216 with lower0011/far1111, or214126 with lower0110/far1101.
There is no public width/time premise. Current widths3..6 are excluded by
central parity and reflection before the nongrowing actual API is applied.
-/
namespace Direct196Overflow.BFiveNineFiveFourteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
  (prefix_four actual_width_five_three short_forward_nongrowing)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "fiveNineFiveCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "fiveNineFiveInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "fiveNineFiveNeutralNine" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_zero_one_nine))
open Lean in
macro "fiveNineFiveWidthThree" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_width_at_least_three))
open Lean in
macro "fiveNineFiveCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.nongrowing_next_cut))

private theorem growing_five_nine_five_fourteen_impossible
    (s : List Nat) (tail0 : OverflowTail [9,5,14] s 14 1 1) : False := by
  obtain ⟨A,a,_s1,_shape1,Abound,abit,reverse0,emission1,tail1⟩ := overflow_uncons tail0
  obtain ⟨B,b,_s2,_shape2,Bbound,bbit,reverse1,emission2,tail2⟩ := overflow_uncons tail1
  obtain ⟨Avalue,Alow⟩ := growing_source_balance 5 4 1 A a b
    (by decide) (by decide) (by decide) Abound abit bbit reverse0 emission1 reverse1
  rw [Alow,Avalue] at emission2
  rw [Avalue] at reverse1
  obtain ⟨C,f,_s3,_shape3,_Cbound,fbit,reverse2,emission3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨Bvalue,Blow⟩ := growing_source_balance 4 1 a B b f
    (by decide) (by decide) abit Bbound bbit fbit reverse1 emission2 reverse2
  rw [Alow,Blow,Bvalue] at emission3
  rw [Bvalue] at reverse2
  have upper := (growing_output_bounds 1 b 14 C f bbit fbit reverse2 emission3).2
  omega

private theorem mode_five_nine_five_fourteen
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (head : wordPrefix (nextColumns q K) 4=[5,9,5,14]) : carry q K=0 := by
  exact short_forward_nongrowing 5 [9,5,14] (by decide) (by decide)
    growing_five_nine_five_fourteen_impossible q K ad (by change 4≤K; exact room) head

private theorem lift_three_pred_clock (t : Nat) (h : 3≤t-1) : 4≤t := by omega

def FiveNineFiveFourteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,14] ∧
  7≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ a<2 ∧
    wordPrefix (columnSum r R) 4=[2,9+5*a,12,16-10*a] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-a ∧
    carry (columnSum r R) 4=1-a ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,a,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,1-a,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,1-a,1,-1,true⟩ ∧
    NoOverflow [5,9,5,14] (wordPrefix (columnSum r R) 4) 0 0

theorem previous_five_nine_five_fourteen
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) :
    FiveNineFiveFourteenEarlierAt t n d := by
  have room3 := fiveNineFiveWidthThree t n d can
  have currentAd : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d0 : columnSum d n 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=14 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have room : 7≤n := by
    by_cases wide : 7≤n
    · exact wide
    · rcases (show n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega) with n3 | n4 | n5 | n6
      · have center := currentAd.2.2.2.2 1 (by omega) (by omega)
        rw [d1] at center
        omega
      · have reflected := currentAd.2.2.2.1 1 (by omega)
        rw [show n-1-1=2 by omega,d1,d2] at reflected
        omega
      · have reflected := currentAd.2.2.2.1 1 (by omega)
        rw [show n-1-1=3 by omega,d1,d3] at reflected
        omega
      · have reflected := currentAd.2.2.2.1 2 (by omega)
        rw [show n-1-2=3 by omega,d2,d3] at reflected
        omega
  obtain ⟨r,R,canR,width,next,maps,zero,relation⟩ :=
    actual_nongrowing_four_relation t n 5 9 5 14 d (by omega) can head
      mode_five_nine_five_fourteen
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have roomR : 7≤R := by omega
  have clockR := actual_width_five_three (t-1) R r (by omega) canR
  have cell0 := fiveNineFiveCell q R 0 0 0 5 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := fiveNineFiveInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := fiveNineFiveCell q R 1 0 1 9 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨far2,branches⟩ := fiveNineFiveNeutralNine _ _ _ cell1
  have finish : ∀ a : Nat, a<2 → wordPrefix q 4=[2,9+5*a,12,16-10*a] →
      carry q 2=a → carry q 3=1 → carry q (R-3)=1-a →
      carry q 4=1-a → carry q (R-4)=1 → FiveNineFiveFourteenEarlierAt t n d := by
    intro a abit source low2 low3 far3 low4 far4
    have cut1 := fiveNineFiveCut q R 0 0 1 zero low1 far1
    have cut2 := fiveNineFiveCut q R 1 a 1 zero low2 far2
    have cut3 := fiveNineFiveCut q R 2 1 (1-a) zero low3 far3
    have cut4 := fiveNineFiveCut q R 3 (1-a) 1 zero low4 far4
    exact ⟨can,head,room,lift_three_pred_clock t clockR,r,R,a,canR,ad,
      roomR,clockR,width,next,maps,zero,abit,source,low1,far1,low2,far2,
      low3,far3,low4,far4,cut1,cut2,cut3,cut4,relation⟩
  rcases branches with ⟨q1,low2⟩ | ⟨q1,low2⟩
  · have cell2 := fiveNineFiveCell q R 2 0 1 5 ad (by omega) zero low2 far2
      ((maps 2 (by omega)).trans d2)
    obtain ⟨q2,far3,low3⟩ := fiveNineFiveInverse _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
    have cell3 := fiveNineFiveCell q R 3 1 1 14 ad (by omega) zero low3 far3
      ((maps 3 (by omega)).trans d3)
    obtain ⟨q3,far4,low4⟩ := fiveNineFiveInverse _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
    exact finish 0 (by decide) (by rw [prefix_four,q0,q1,q2,q3])
      low2 low3 far3 low4 far4
  · have cell2 := fiveNineFiveCell q R 2 1 1 5 ad (by omega) zero low2 far2
      ((maps 2 (by omega)).trans d2)
    obtain ⟨q2,far3,low3⟩ := fiveNineFiveInverse _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
    have cell3 := fiveNineFiveCell q R 3 1 0 14 ad (by omega) zero low3 far3
      ((maps 3 (by omega)).trans d3)
    obtain ⟨q3,far4,low4⟩ := fiveNineFiveInverse _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
    exact finish 1 (by decide) (by rw [prefix_four,q0,q1,q2,q3])
      low2 low3 far3 low4 far4

theorem actual_five_nine_five_fourteen_width
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) : 7≤n := by
  exact (previous_five_nine_five_fourteen t n d can head).2.2.1

#print axioms Direct196Overflow.BFiveNineFiveFourteenReturn.previous_five_nine_five_fourteen
#print axioms Direct196Overflow.BFiveNineFiveFourteenReturn.actual_five_nine_five_fourteen_width
#print axioms Direct196Overflow.BFiveNineFiveFourteenReturn.FiveNineFiveFourteenEarlierAt
end Direct196Overflow.BFiveNineFiveFourteenReturn
