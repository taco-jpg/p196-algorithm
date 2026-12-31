import Lean
import P196.Direct196Overflow.BSixTwoOneObstruction
import P196.Direct196Overflow.BOneTenElevenOneReturn

/-! SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_110111.
The surviving6267 row has the SAME nongrowing3133 source and then the SAME
nongrowing110111 source. The complete existing110111 incoming history is
retained, including its growing1018119 source. No independently chosen row
is substituted for either selected predecessor. Both own-width-five entrances
yield own width at least10, with every physical port, cut and NoOverflow trace.
-/
namespace Direct196Overflow.BSixTwoSixSevenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_four)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "sixTwoSevenCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "sixTwoSevenInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "sixTwoSevenCut" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.nongrowing_next_cut))
open Lean in
macro "sixTwoSevenLowSecond" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BSixTwoOneObstruction
  `Direct196Overflow.BSixTwoOneObstruction.low_second_nongrowing))

private theorem lift_four_pred_clock (t : Nat) (h : 4≤t-1) : 5≤t := by omega
private theorem lift_five_pred_clock (t : Nat) (h : 5≤t-1) : 6≤t := by omega

def ThreeOneThreeThreeEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[3,1,3,3] ∧
  10≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    10≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[1,10,11,1] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,0,-1,true⟩ ∧
    NoOverflow [3,1,3,3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    _root_.Direct196Overflow.BOneTenElevenOneReturn.OneTenElevenOneEarlierAt (t-1) R r

def SixTwoSixSevenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[6,2,6,7] ∧
  10≤n ∧ 6≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    10≤R ∧ 5≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[3,1,3,3] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧
    NoOverflow [6,2,6,7] (wordPrefix (columnSum r R) 4) 0 0 ∧
    ThreeOneThreeThreeEarlierAt (t-1) R r

theorem previous_three_one_three_three
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,1,3,3]) :
    ThreeOneThreeThreeEarlierAt t n d := by
  obtain ⟨r,R,canR,width,next,maps,zero,relation⟩ :=
    actual_nongrowing_four_relation t n 3 1 3 3 d room can head
      (sixTwoSevenLowSecond 3 1 3 3 (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=3 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=1 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=3 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=3 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := sixTwoSevenCell q R 0 0 0 3 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := sixTwoSevenCell q R 1 0 1 1 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := sixTwoSevenCell q R 2 1 1 3 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := sixTwoSevenCell q R 3 1 0 3 ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨q3,far4,low4⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 4=[1,10,11,1] := by rw [prefix_four,q0,q1,q2,q3]
  have older := _root_.Direct196Overflow.BOneTenElevenOneReturn.previous_one_ten_eleven_one (t-1) R r canR source
  have wideR : 10≤R := older.2.2.1
  have clockR : 4≤t-1 := older.2.2.2.1
  have cut1 := sixTwoSevenCut q R 0 0 1 zero low1 far1
  have cut2 := sixTwoSevenCut q R 1 1 1 zero low2 far2
  have cut3 := sixTwoSevenCut q R 2 1 0 zero low3 far3
  have cut4 := sixTwoSevenCut q R 3 0 0 zero low4 far4
  exact ⟨can,head,by omega,lift_four_pred_clock t clockR,r,R,canR,ad,
    wideR,clockR,width,next,maps,zero,source,low1,far1,low2,far2,low3,far3,
    low4,far4,cut1,cut2,cut3,cut4,relation,older⟩

theorem previous_six_two_six_seven
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,2,6,7]) :
    SixTwoSixSevenEarlierAt t n d := by
  obtain ⟨r,R,canR,width,next,maps,zero,relation⟩ :=
    actual_nongrowing_four_relation t n 6 2 6 7 d room can head
      (sixTwoSevenLowSecond 6 2 6 7 (by decide) (by decide) (by decide))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=7 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell0 := sixTwoSevenCell q R 0 0 0 6 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := sixTwoSevenCell q R 1 0 0 2 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := sixTwoSevenCell q R 2 0 0 6 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,far3,low3⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have cell3 := sixTwoSevenCell q R 3 0 0 7 ad (by omega) zero low3 far3
    ((maps 3 (by omega)).trans d3)
  obtain ⟨q3,far4,low4⟩ := sixTwoSevenInverse _ _ _ _ _ _ cell3
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 4=[3,1,3,3] := by rw [prefix_four,q0,q1,q2,q3]
  have older := previous_three_one_three_three (t-1) R r (by omega) canR source
  have wideR : 10≤R := older.2.2.1
  have clockR : 5≤t-1 := older.2.2.2.1
  have cut1 := sixTwoSevenCut q R 0 0 0 zero low1 far1
  have cut2 := sixTwoSevenCut q R 1 0 0 zero low2 far2
  have cut3 := sixTwoSevenCut q R 2 0 0 zero low3 far3
  have cut4 := sixTwoSevenCut q R 3 0 1 zero low4 far4
  exact ⟨can,head,by omega,lift_five_pred_clock t clockR,r,R,canR,ad,
    wideR,clockR,width,next,maps,zero,source,low1,far1,low2,far2,low3,far3,
    low4,far4,cut1,cut2,cut3,cut4,relation,older⟩

theorem actual_six_two_six_seven_width
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,2,6,7]) : 10≤n := by
  exact (previous_six_two_six_seven t n d room can head).2.2.1

#print axioms Direct196Overflow.BSixTwoSixSevenReturn.previous_three_one_three_three
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.previous_six_two_six_seven
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.actual_six_two_six_seven_width
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.ThreeOneThreeThreeEarlierAt
#print axioms Direct196Overflow.BSixTwoSixSevenReturn.SixTwoSixSevenEarlierAt
end Direct196Overflow.BSixTwoSixSevenReturn
