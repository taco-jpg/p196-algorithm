import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandP1EscapeRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Existing nongrowing mode suppliers and the accepted upper-one eighteen-cell
obstruction eliminate [10,13,13,18]. The SAME oldest witness in the pending
51514 return therefore has a+b<=1. The parent source is unchanged.
-/
namespace Direct196Overflow.BTenThirteenThirteenEighteenImpossible
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four nongrowing_eighteen_upper_one_impossible)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted51514SelectedTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted51514SelectedBand[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let space := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted51514SelectedEighteen[" n:ident "]" : term => do
  let supplier := `P196.Actual196FourteenSourceEighteenBranch
  let space := `Actual196FourteenSourceEighteenBranch
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem nongrowing_five_six_sixteen_eighteen_impossible
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[5,6,16,18]) : False := by
  have y0 : nextColumns q R 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=6 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=16 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted51514SelectedTen[ng_cell] q R 0 0 0 5
    ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨_source0,far1,low1⟩ :=
    accepted51514SelectedTen[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change carry q 1=0 at low1
  change carry q (R-1)=1 at far1
  have cell1 := accepted51514SelectedTen[ng_cell] q R 1 0 1 6
    ad (by omega) zero low1
    far1 y1
  obtain ⟨_source1,far2,low2⟩ :=
    accepted51514SelectedTen[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change carry q 2=1 at low2
  change carry q (R-2)=0 at far2
  have cell2 := accepted51514SelectedTen[ng_cell] q R 2 1 0 16
    ad (by omega) zero low2
    far2 y2
  obtain ⟨_source2,far3,low3⟩ :=
    accepted51514SelectedTen[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change carry q 3=0 at low3
  change carry q (R-3)=1 at far3
  have high := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
  rw [far3,show R-1-3=R-4 by omega] at high
  have emission := folded_emission_no_overflow q R 3 (by omega) ad.2.2.2.1 zero
  rw [y3,low3,show R-1-3=R-4 by omega] at emission
  exact nongrowing_eighteen_upper_one_impossible (q 3) (carry q (R-4))
    (by have h := ad.2.2.1 3 (by omega); omega)
    (by have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4); omega)
    high.symm emission

theorem actual_five_six_sixteen_eighteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,6,16,18]) : False := by
  have room5 := accepted51514SelectedTen[actual_room_five_of_three]
    t n 5 6 16 d can
    (first_three_of_four (columnSum d n) 5 6 16 18 head)
    (by decide) (by decide)
  obtain ⟨r,R,canR,width,_next,map,zero,_whole⟩ :=
    actual_nongrowing_four_relation t n 5 6 16 18 d room5 can head
      (accepted51514SelectedBand[five_six_high_forward_nongrowing] 16 18 (by decide))
  have ad : Admissible R (columnSum r R) := canonical_admissible _ _ _ canR
  have image := (image_four (columnSum r R) R n d (by omega) map).trans head
  exact nongrowing_five_six_sixteen_eighteen_impossible
    (columnSum r R) R ad (by omega) zero image

private theorem nongrowing_ten_thirteen_thirteen_eighteen_source
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[10,13,13,18]) :
    wordPrefix q 4=[5,6,16,18] := by
  have y0 : nextColumns q R 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=13 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted51514SelectedTen[ng_cell] q R 0 0 0 10
    ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ :=
    accepted51514SelectedTen[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at source0
  change carry q 1=0 at low1
  change carry q (R-1)=0 at far1
  have cell1 := accepted51514SelectedTen[ng_cell] q R 1 0 0 13
    ad (by omega) zero low1
    far1 y1
  obtain ⟨source1,far2,low2⟩ :=
    accepted51514SelectedTen[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=6 at source1
  change carry q 2=0 at low2
  change carry q (R-2)=1 at far2
  have cell2 := accepted51514SelectedTen[ng_cell] q R 2 0 1 13
    ad (by omega) zero low2
    far2 y2
  obtain ⟨source2,far3,low3⟩ :=
    accepted51514SelectedTen[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change q 2=16 at source2
  change carry q 3=1 at low3
  change carry q (R-3)=1 at far3
  have high := (folded_carry_transition q R 3 (by omega) ad.2.2.2.1).2
  rw [far3,show R-1-3=R-4 by omega] at high
  have emission := folded_emission_no_overflow q R 3 (by omega) ad.2.2.2.1 zero
  rw [y3,low3,show R-1-3=R-4 by omega] at emission
  obtain ⟨source3,_lastFar,_lastLow⟩ :=
    accepted51514SelectedEighteen[nongrowing_eighteen_source]
      (q 3) 1 1 (carry q (R-4))
      (by have h := ad.2.2.1 3 (by omega); omega) (by decide)
      (by have h := carry_bounded q R ad.2.2.1 (R-4) (Nat.sub_le R 4); omega)
      high.symm emission
  change q 3=18 at source3
  rw [prefix_four,source0,source1,source2,source3]

theorem actual_ten_thirteen_thirteen_eighteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,13,13,18]) : False := by
  have room3 := accepted51514SelectedTen[actual_width_at_least_three] t n d can
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d0 : columnSum d n 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d2 : columnSum d n 2=13 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have room5 : 5≤n := by
    by_cases wide : 5≤n
    · exact wide
    · have corners : n=3 ∨ n=4 := by omega
      rcases corners with three | four
      · have reflected := ad.2.2.2.1 0 (by omega)
        rw [show n-1-0=2 by omega,d0,d2] at reflected
        omega
      · have reflected := ad.2.2.2.1 0 (by omega)
        rw [show n-1-0=3 by omega,d0,d3] at reflected
        omega
  obtain ⟨r,R,canR,width,_next,map,zero,_whole⟩ :=
    actual_nongrowing_four_relation t n 10 13 13 18 d room5 can head
      (accepted51514SelectedBand[ten_thirteen_forward_nongrowing] 13 18)
  have adR : Admissible R (columnSum r R) := canonical_admissible _ _ _ canR
  have image := (image_four (columnSum r R) R n d (by omega) map).trans head
  have sourceR := nongrowing_ten_thirteen_thirteen_eighteen_source
    (columnSum r R) R adR (by omega) zero image
  exact actual_five_six_sixteen_eighteen_impossible (t-1) R r canR sourceR

end Direct196Overflow.BTenThirteenThirteenEighteenImpossible

#print axioms Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_five_six_sixteen_eighteen_impossible
#print axioms Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_ten_thirteen_thirteen_eighteen_impossible
