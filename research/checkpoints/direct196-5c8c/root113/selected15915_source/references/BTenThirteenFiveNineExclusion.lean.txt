import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BandP1EscapeRestriction

/-! SOURCE_ONLY_UNCOMPILED.
The accepted CP162 band entrance has third6/7/15/16 and does not cover
the current third5. Only its applicable mode and actual-head-one utilities
are reused. The new SAME nongrowing chain is
[10,13,5,9] -> [5,6,12,14] -> [2,13,5,17] -> [1,6,12,18].
The final growing fourth is at most17. No public room or clock guard.
No accepted proof copies, numerical orbit query, replay or native action.
-/
namespace Direct196Overflow.BTenThirteenFiveNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (OverflowTail)
open _root_.Actual196FourteenSourceNineReturnSlice
  (prefix_four first_three_of_four image_four overflow_uncons)
open _root_.Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation)
open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

macro "accepted101359Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted101359Escape[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let space := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

/-- This nine boundary has equal incoming ports. All four outgoing-bit
possibilities are kept before the original scalar equations eliminate them. -/
private theorem one_one_nine_source
    (x a b : Nat) (cell : accepted101359Ten[NgCell] x 1 1 9 a b) :
    x=14 ∧ a=1 ∧ b=0 := by
  obtain ⟨_hx,ha,hb,_low,_high,_balance⟩ := cell
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem one_six_twelve_eighteen_growing_impossible
    (s : List Nat) (tail : OverflowTail [6,12,18] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons tail
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,f,_s3,_hs3,_hd,hf,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨aform,alow⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [alow,aform] at hv2
  rw [aform] at hy2
  obtain ⟨bform,blow⟩ := growing_source_balance 5 7 z b w f
    (by decide) (by decide) hz hb hw hf hy2 hv2 hy3
  rw [blow,bform] at hv3
  rw [bform] at hy3
  have upper := (growing_output_bounds 7 w 18 d f hw hf hy3 hv3).2
  omega

private theorem nongrowing_ten_thirteen_five_nine_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q)
    (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[10,13,5,9]) :
    wordPrefix q 4=[5,6,12,14] ∧
    carry q 1=0 ∧ carry q (R-1)=0 ∧
    carry q 2=0 ∧ carry q (R-2)=1 ∧
    carry q 3=1 ∧ carry q (R-3)=1 ∧
    carry q 4=1 ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted101359Ten[ng_cell] q R 0 0 0 10 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at q0
  change carry q (R-1)=0 at far1
  change carry q 1=0 at low1
  have cell1 := accepted101359Ten[ng_cell] q R 1 0 0 13 ad (by omega) zero low1 far1 y1
  obtain ⟨q1,far2,low2⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=6 at q1
  change carry q (R-2)=1 at far2
  change carry q 2=0 at low2
  have cell2 := accepted101359Ten[ng_cell] q R 2 0 1 5 ad (by omega) zero low2 far2 y2
  obtain ⟨q2,far3,low3⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=12 at q2
  change carry q (R-3)=1 at far3
  change carry q 3=1 at low3
  have cell3 := accepted101359Ten[ng_cell] q R 3 1 1 9 ad (by omega) zero low3 far3 y3
  obtain ⟨q3,low4,far4⟩ := one_one_nine_source _ _ _ cell3
  have source : wordPrefix q 4=[5,6,12,14] := by
    rw [prefix_four,q0,q1,q2,q3]
  exact ⟨source,low1,far1,low2,far2,low3,far3,low4,far4⟩

private theorem nongrowing_five_six_twelve_fourteen_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q)
    (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[5,6,12,14]) :
    wordPrefix q 4=[2,13,5,17] ∧
    carry q 1=0 ∧ carry q (R-1)=1 ∧
    carry q 2=1 ∧ carry q (R-2)=0 ∧
    carry q 3=0 ∧ carry q (R-3)=1 ∧
    carry q 4=1 ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=14 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted101359Ten[ng_cell] q R 0 0 0 5 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at q0
  change carry q (R-1)=1 at far1
  change carry q 1=0 at low1
  have cell1 := accepted101359Ten[ng_cell] q R 1 0 1 6 ad (by omega) zero low1 far1 y1
  obtain ⟨q1,far2,low2⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=13 at q1
  change carry q (R-2)=0 at far2
  change carry q 2=1 at low2
  have cell2 := accepted101359Ten[ng_cell] q R 2 1 0 12 ad (by omega) zero low2 far2 y2
  obtain ⟨q2,far3,low3⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=5 at q2
  change carry q (R-3)=1 at far3
  change carry q 3=0 at low3
  have cell3 := accepted101359Ten[ng_cell] q R 3 0 1 14 ad (by omega) zero low3 far3 y3
  obtain ⟨q3,far4,low4⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=17 at q3
  change carry q (R-4)=0 at far4
  change carry q 4=1 at low4
  have source : wordPrefix q 4=[2,13,5,17] := by
    rw [prefix_four,q0,q1,q2,q3]
  exact ⟨source,low1,far1,low2,far2,low3,far3,low4,far4⟩

private theorem nongrowing_two_thirteen_five_seventeen_ports
    (q : Nat → Nat) (R : Nat) (ad : Admissible R q)
    (room : 4≤R) (zero : carry q R=0)
    (head : wordPrefix (nextColumns q R) 4=[2,13,5,17]) :
    wordPrefix q 4=[1,6,12,18] ∧
    carry q 1=0 ∧ carry q (R-1)=0 ∧
    carry q 2=0 ∧ carry q (R-2)=1 ∧
    carry q 3=1 ∧ carry q (R-3)=1 ∧
    carry q 4=1 ∧ carry q (R-4)=0 := by
  have y0 : nextColumns q R 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have y1 : nextColumns q R 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have y2 : nextColumns q R 2=5 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have y3 : nextColumns q R 3=17 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := accepted101359Ten[ng_cell] q R 0 0 0 2 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨q0,far1,low1⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at q0
  change carry q (R-1)=0 at far1
  change carry q 1=0 at low1
  have cell1 := accepted101359Ten[ng_cell] q R 1 0 0 13 ad (by omega) zero low1 far1 y1
  obtain ⟨q1,far2,low2⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=6 at q1
  change carry q (R-2)=1 at far2
  change carry q 2=0 at low2
  have cell2 := accepted101359Ten[ng_cell] q R 2 0 1 5 ad (by omega) zero low2 far2 y2
  obtain ⟨q2,far3,low3⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=12 at q2
  change carry q (R-3)=1 at far3
  change carry q 3=1 at low3
  have cell3 := accepted101359Ten[ng_cell] q R 3 1 1 17 ad (by omega) zero low3 far3 y3
  obtain ⟨q3,far4,low4⟩ := accepted101359Ten[ng_old_inverse] _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=18 at q3
  change carry q (R-4)=0 at far4
  change carry q 4=1 at low4
  have source : wordPrefix q 4=[1,6,12,18] := by
    rw [prefix_four,q0,q1,q2,q3]
  exact ⟨source,low1,far1,low2,far2,low3,far3,low4,far4⟩

theorem actual_one_six_twelve_eighteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,6,12,18]) : False := by
  have room := accepted101359Ten[actual_room_five_of_three] t n 1 6 12 d can
    (first_three_of_four _ 1 6 12 18 head) (by decide) (by decide)
  exact accepted101359Escape[actual_one_six_dead_four]
    t n 12 18 d room can head one_six_twelve_eighteen_growing_impossible

theorem actual_two_thirteen_five_seventeen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,13,5,17]) : False := by
  have room := accepted101359Ten[actual_room_five_of_three] t n 2 13 5 d can
    (first_three_of_four _ 2 13 5 17 head) (by decide) (by decide)
  obtain ⟨r,R,canR,widthR,_nextR,mapsR,zeroR,_rawR⟩ :=
    actual_nongrowing_four_relation t n 2 13 5 17 d room can head
      (accepted101359Escape[two_thirteen_forward_nongrowing] 5 17)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) mapsR).trans head
  obtain ⟨source,_ports⟩ :=
    nongrowing_two_thirteen_five_seventeen_ports q R ad (by omega) zeroR image
  exact actual_one_six_twelve_eighteen_impossible (t-1) R r canR source

theorem actual_five_six_twelve_fourteen_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,6,12,14]) : False := by
  have room := accepted101359Ten[actual_room_five_of_three] t n 5 6 12 d can
    (first_three_of_four _ 5 6 12 14 head) (by decide) (by decide)
  obtain ⟨r,R,canR,widthR,_nextR,mapsR,zeroR,_rawR⟩ :=
    actual_nongrowing_four_relation t n 5 6 12 14 d room can head
      (accepted101359Escape[five_six_high_forward_nongrowing] 12 14 (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) mapsR).trans head
  obtain ⟨source,_ports⟩ :=
    nongrowing_five_six_twelve_fourteen_ports q R ad (by omega) zeroR image
  exact actual_two_thirteen_five_seventeen_impossible (t-1) R r canR source

theorem actual_ten_thirteen_five_nine_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,13,5,9]) : False := by
  have room := accepted101359Ten[actual_room_five_of_three] t n 10 13 5 d can
    (first_three_of_four _ 10 13 5 9 head) (by decide) (by decide)
  obtain ⟨r,R,canR,widthR,_nextR,mapsR,zeroR,_rawR⟩ :=
    actual_nongrowing_four_relation t n 10 13 5 9 d room can head
      (accepted101359Escape[ten_thirteen_forward_nongrowing] 5 9)
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have image := (image_four q R n d (by omega) mapsR).trans head
  obtain ⟨source,_ports⟩ :=
    nongrowing_ten_thirteen_five_nine_ports q R ad (by omega) zeroR image
  exact actual_five_six_twelve_fourteen_impossible (t-1) R r canR source

end Direct196Overflow.BTenThirteenFiveNineExclusion

#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_one_six_twelve_eighteen_impossible
#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_two_thirteen_five_seventeen_impossible
#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_five_six_twelve_fourteen_impossible
#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_ten_thirteen_five_nine_impossible
