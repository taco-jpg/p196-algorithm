import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandP1EscapeRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Two head5 exclusions close the a1/c0 oldest-source case of the supplied
51514 history. Both incoming modes and both neutral-nine choices are
retained until exact existing mode and physical zero-output APIs apply.
No entrance width or age premise is added.
-/
namespace Direct196Overflow.BTenThirteenFourNineZeroImpossible
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted1013490Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted1013490Three[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BThreeFourNineReturn
  let space := `Direct196Overflow.BThreeFourNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted1013490Band[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let space := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted1013490Low[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowFourStepMode
  let space := `Actual196BSecondNongrowingRootOneLowFourStepMode
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem physical_zero_opposite_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 5≤R)
    (zero : carry q R=0) (low4 : carry q 4=1)
    (far4 : carry q (R-4)=0) (emission : nextColumns q R 4=0) : False := by
  obtain ⟨frontZero,backZero⟩ := next_zero_no_overflow q R 4 zero emission
  have swapped := simultaneous_zero_carries q R 4 ad (by omega) frontZero backZero
  have nextFar := swapped.2
  change carry q 4=carry q (R-5) at nextFar
  have far5 : carry q (R-5)=1 := by omega
  have balance := back_column_equation q R 4 ad.2.2.2.1 (by omega)
  change backOutput q R 4+10*carry q (R-4)=q 4+carry q (R-5) at balance
  rw [backZero,far4,far5] at balance
  omega

private theorem five_six_twelve_four_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[5,6,12,4]) :
    carry q 4=1 ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=6 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=12 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted1013490Ten[ng_cell] q R 0 0 0 5 ad (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨_source0,far1,low1⟩ := accepted1013490Ten[ng_old_inverse]
    (q 0) 0 0 5 (carry q 1) (carry q (R-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change carry q (R-1)=1 at far1
  change carry q 1=0 at low1
  have cell1 := accepted1013490Ten[ng_cell] q R 1 0 1 6 ad (by omega) zero
    low1 far1 y1
  obtain ⟨_source1,far2,low2⟩ := accepted1013490Ten[ng_old_inverse]
    (q 1) 0 1 6 (carry q 2) (carry q (R-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  change carry q (R-2)=0 at far2
  change carry q 2=1 at low2
  have cell2 := accepted1013490Ten[ng_cell] q R 2 1 0 12 ad (by omega) zero
    low2 far2 y2
  obtain ⟨_source2,far3,low3⟩ := accepted1013490Ten[ng_old_inverse]
    (q 2) 1 0 12 (carry q 3) (carry q (R-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change carry q (R-3)=1 at far3
  change carry q 3=0 at low3
  have cell3 := accepted1013490Ten[ng_cell] q R 3 0 1 4 ad (by omega) zero
    low3 far3 y3
  obtain ⟨_source3,far4,low4⟩ := accepted1013490Ten[ng_old_inverse]
    (q 3) 0 1 4 (carry q 4) (carry q (R-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨by simpa using low4,by simpa using far4⟩

private theorem ten_thirteen_four_nine_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q) (room : 4≤R)
    (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[10,13,4,9]) :
    q 0=5 ∧ q 1=6 ∧ q 2=12 ∧ carry q (R-4)=0 ∧
    ((q 3=4 ∧ carry q 4=0) ∨ (q 3=9 ∧ carry q 4=1)) := by
  have y0 : nextColumns q R 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted1013490Ten[ng_cell] q R 0 0 0 10 ad (by omega) zero
    rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ := accepted1013490Ten[ng_old_inverse]
    (q 0) 0 0 10 (carry q 1) (carry q (R-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at source0
  change carry q (R-1)=0 at far1
  change carry q 1=0 at low1
  have cell1 := accepted1013490Ten[ng_cell] q R 1 0 0 13 ad (by omega) zero
    low1 far1 y1
  obtain ⟨source1,far2,low2⟩ := accepted1013490Ten[ng_old_inverse]
    (q 1) 0 0 13 (carry q 2) (carry q (R-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=6 at source1
  change carry q (R-2)=1 at far2
  change carry q 2=0 at low2
  have cell2 := accepted1013490Ten[ng_cell] q R 2 0 1 4 ad (by omega) zero
    low2 far2 y2
  obtain ⟨source2,far3,low3⟩ := accepted1013490Ten[ng_old_inverse]
    (q 2) 0 1 4 (carry q 3) (carry q (R-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=12 at source2
  change carry q (R-3)=0 at far3
  change carry q 3=1 at low3
  have cell3 := accepted1013490Three[ng_cell] q R 3 1 0 9 ad (by omega) zero
    low3 far3 y3
  rcases accepted1013490Three[ng_one_zero_nine]
      (q 3) (carry q 4) (carry q (R-4)) cell3 with
    ⟨four,low4,far4⟩ | ⟨nine,low4,far4⟩
  · exact ⟨source0,source1,source2,far4,Or.inl ⟨four,low4⟩⟩
  · exact ⟨source0,source1,source2,far4,Or.inr ⟨nine,low4⟩⟩

theorem actual_five_six_twelve_four_zero_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[5,6,12,4,0]) : False := by
  have h0 : columnSum d n 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have h3 : columnSum d n 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have h4 : columnSum d n 4=0 := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have head4 : wordPrefix (columnSum d n) 4=[5,6,12,4] := by
    rw [prefix_four,h0,h1,h2,h3]
  have head3 := first_three_of_four (columnSum d n) 5 6 12 4 head4
  have room := accepted1013490Ten[actual_room_five_of_three]
    t n 5 6 12 d can head3 (by decide) (by decide)
  obtain ⟨r,R,canR,_width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 5 6 12 4 d room can head4
      (fun q K ad wide image =>
        accepted1013490Band[five_six_high_forward_nongrowing] 12 4
          (by decide) q K ad wide image)
  subst R
  have ad : Admissible n (columnSum r n) := canonical_admissible _ _ _ canR
  have image := (image_four (columnSum r n) n n d (by omega) maps).trans head4
  obtain ⟨low4,far4⟩ := five_six_twelve_four_ports (columnSum r n) n ad
    (by omega) zero image
  have fifth : nextColumns (columnSum r n) n 4=0 := (maps 4 (by omega)).trans h4
  exact physical_zero_opposite_ports (columnSum r n) n ad room zero low4 far4 fifth

theorem actual_ten_thirteen_four_nine_zero_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[10,13,4,9,0]) : False := by
  have h0 : columnSum d n 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have h3 : columnSum d n 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have h4 : columnSum d n 4=0 := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have head4 : wordPrefix (columnSum d n) 4=[10,13,4,9] := by
    rw [prefix_four,h0,h1,h2,h3]
  have head3 := first_three_of_four (columnSum d n) 10 13 4 9 head4
  have room := accepted1013490Ten[actual_room_five_of_three]
    t n 10 13 4 d can head3 (by decide) (by decide)
  obtain ⟨r,R,canR,_width,_next,maps,zero,_no⟩ :=
    actual_nongrowing_four_relation t n 10 13 4 9 d room can head4
      (fun q K ad wide image =>
        accepted1013490Band[ten_thirteen_forward_nongrowing] 4 9 q K ad wide image)
  subst R
  have ad : Admissible n (columnSum r n) := canonical_admissible _ _ _ canR
  have image := (image_four (columnSum r n) n n d (by omega) maps).trans head4
  obtain ⟨r0,r1,r2,far4,cases4⟩ := ten_thirteen_four_nine_ports
    (columnSum r n) n ad (by omega) zero image
  have fifth : nextColumns (columnSum r n) n 4=0 := (maps 4 (by omega)).trans h4
  rcases cases4 with ⟨four,low4⟩ | ⟨_nine,low4⟩
  · have cell4 := accepted1013490Ten[ng_cell]
      (columnSum r n) n 4 0 0 0 ad (by omega) zero low4 far4 fifth
    obtain ⟨r4,_low5,_far5⟩ := accepted1013490Ten[ng_zero_zero_zero]
      (columnSum r n 4) (carry (columnSum r n) 5) (carry (columnSum r n) (n-5)) cell4
    have earlier : wordPrefix (columnSum r n) 5=[5,6,12,4,0] := by
      rw [accepted1013490Low[prefix_five],r0,r1,r2,four,r4]
    exact actual_five_six_twelve_four_zero_impossible (t-1) n r canR earlier
  · exact physical_zero_opposite_ports (columnSum r n) n ad room zero low4 far4 fifth

end Direct196Overflow.BTenThirteenFourNineZeroImpossible

#print axioms Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_five_six_twelve_four_zero_impossible
#print axioms Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_ten_thirteen_four_nine_zero_impossible
