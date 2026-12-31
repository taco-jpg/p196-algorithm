import Lean
import P196.Direct196Overflow.BSixTwoSixThreeObstruction
import P196.Direct196Overflow.BSixTwoSixSevenReturn

/-! SOURCE_ONLY_UNCOMPILED_PENDING_621_6263_110111_6267.
The SAME actual12412(6+9f) source retained in the3779 history forces f=1:
its nongrowing predecessor is626(3+4f), and6263 is impossible. The surviving
6267 row retains its complete existing source history. The current row has
width at least10, with all physical carry ports, four cuts and full trace.
-/
namespace Direct196Overflow.BTwelveFourTwelveSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_four)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation mode_twelve_four)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "twelveFourTwelveCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "twelveFourTwelveInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "twelveFourTwelveCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.nongrowing_next_cut))

private theorem lift_six_pred_clock (t : Nat) (h : 6≤t-1) : 7≤t := by omega

def TwelveFourTwelveFifteenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[12,4,12,15] ∧
  10≤n ∧ 7≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    10≤R ∧ 6≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[6,2,6,7] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧
    NoOverflow [12,4,12,15] (wordPrefix (columnSum r R) 4) 0 0 ∧
    _root_.Direct196Overflow.BSixTwoSixSevenReturn.SixTwoSixSevenEarlierAt (t-1) R r

theorem previous_twelve_four_twelve_six_family
    (t n f : Nat) (d : Nat → Nat) (room : 5≤n) (fbit : f<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[12,4,12,6+9*f]) :
    f=1 ∧ TwelveFourTwelveFifteenEarlierAt t n d := by
  obtain ⟨r,R,canR,width,next,maps,zero,relation⟩ :=
    actual_nongrowing_four_relation t n 12 4 12 (6+9*f) d room can head
      (mode_twelve_four 4 12 (6+9*f))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have roomR : 5≤R := by omega
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=12 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=6+9*f := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := twelveFourTwelveCell q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := twelveFourTwelveInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := twelveFourTwelveCell q R 1 0 0 4 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := twelveFourTwelveInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := twelveFourTwelveCell q R 2 0 0 12 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := twelveFourTwelveInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := twelveFourTwelveCell q R 3 0 0 (6+9*f) ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨q3,far4,low4⟩ := twelveFourTwelveInverse _ _ _ _ _ _ cell3
    (by omega) (by omega) (by omega) (by decide)
  rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
  · have source : wordPrefix q 4=[6,2,6,3] := by rw [prefix_four,q0,q1,q2,q3]
    exact False.elim (BSixTwoSixThreeObstruction.actual_six_two_six_three_impossible
      (t-1) R r roomR canR source)
  · have source : wordPrefix q 4=[6,2,6,7] := by rw [prefix_four,q0,q1,q2,q3]
    have older := _root_.Direct196Overflow.BSixTwoSixSevenReturn.previous_six_two_six_seven (t-1) R r roomR canR source
    have wideR : 10≤R := older.2.2.1
    have clockR : 6≤t-1 := older.2.2.2.1
    have cut1 := twelveFourTwelveCut q R 0 0 0 zero low1 far1
    have cut2 := twelveFourTwelveCut q R 1 0 0 zero low2 far2
    have cut3 := twelveFourTwelveCut q R 2 0 0 zero low3 far3
    have cut4 := twelveFourTwelveCut q R 3 0 1 zero low4 far4
    exact ⟨rfl,can,head,by omega,lift_six_pred_clock t clockR,r,R,canR,ad,
      wideR,clockR,width,next,maps,zero,source,low1,far1,low2,far2,low3,far3,
      low4,far4,cut1,cut2,cut3,cut4,relation,older⟩

theorem actual_twelve_four_twelve_six_family_selected
    (t n f : Nat) (d : Nat → Nat) (room : 5≤n) (fbit : f<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[12,4,12,6+9*f]) : f=1 ∧ 10≤n := by
  have history := previous_twelve_four_twelve_six_family t n f d room fbit can head
  exact ⟨history.1,history.2.2.2.1⟩

#print axioms Direct196Overflow.BTwelveFourTwelveSelectedReturn.previous_twelve_four_twelve_six_family
#print axioms Direct196Overflow.BTwelveFourTwelveSelectedReturn.actual_twelve_four_twelve_six_family_selected
#print axioms Direct196Overflow.BTwelveFourTwelveSelectedReturn.TwelveFourTwelveFifteenEarlierAt
end Direct196Overflow.BTwelveFourTwelveSelectedReturn
