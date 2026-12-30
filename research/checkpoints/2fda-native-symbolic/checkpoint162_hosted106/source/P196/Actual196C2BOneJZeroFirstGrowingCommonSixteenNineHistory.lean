import P196.Actual196C2BOneJZeroFirstGrowingNinePortHistory
import P196.Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier

/-!
The complete existing actual first-growing history and its SAME four earlier
witnesses remain. Only the original v=0, I6=16, I7=9 alternative gains the
derived common growing ancestors. The actual entrance, time and width bounds
come from the original retained history. All other alternatives remain.
This file adds only the supplied-history composition; no new inverse or
scalar certificate is introduced.
-/
namespace Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroFirstGrowingNinePortHistory
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingActualCommonSixteenNineHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualNinePortHistory t L N M V v e a p c ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    ((v=0 ∧ columnSum i L 6=15 ∧
        9≤columnSum i L 7 ∧ columnSum i L 7≤14) ∨
     (v=0 ∧ columnSum i L 6=16 ∧ columnSum i L 7=9) ∨
     (v=1 ∧ columnSum i L 6=16 ∧ 9≤columnSum i L 7) ∨
     (v=1 ∧ columnSum i L 6=17 ∧
       (columnSum i L 7=8 ∨ columnSum i L 7=9 ∨ 14≤columnSum i L 7)))
    ∧ (v=0 → columnSum i L 6=16 → columnSum i L 7=9 →
      DecimalDigits.carry (columnSum g L) (L-7)=1)
    ∧ (v=0 → columnSum i L 6=16 → columnSum i L 7=9 →
      SelectedCommonActualHistory (t-4) L i)

theorem refine_first_growing_actual_common_sixteen_nine_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualNinePortHistory t L N M V v e a p c) :
    FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hport⟩ := history
  have hselected : v=0 → columnSum i L 6=16 → columnSum i L 7=9 →
      SelectedCommonActualHistory (t-4) L i := by
    intro _hv hiSix hiSeven
    have hi := hI.1
    rw [show t-3-1=t-4 by omega] at hi
    have hip6 : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17] :=
      hI.2.2.2.2.2
    have hi0 : columnSum i L 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hip6
    have hi1 : columnSum i L 1=3 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hip6
    have hi2 : columnSum i L 2=6 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hip6
    have hi3 : columnSum i L 3=8 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hip6
    have hi4 : columnSum i L 4=13 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) hip6
    have hi5 : columnSum i L 5=17 :=
      congrArg (fun xs : List Nat => xs.getD 5 0) hip6
    have hip8 : wordPrefix (columnSum i L) 8=[1,3,6,8,13,17,16,9] := by
      change [columnSum i L 0,columnSum i L 1,columnSum i L 2,columnSum i L 3,
        columnSum i L 4,columnSum i L 5,columnSum i L 6,columnSum i L 7]=_
      rw [hi0,hi1,hi2,hi3,hi4,hi5,hiSix,hiSeven]
    exact actual_selected_sixteen_nine_earlier_history
      (t-4) L i restriction.1.width hi hip8
  exact ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hport,hselected⟩

theorem first_growing_common_sixteen_nine_preserves_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c) :
    FirstGrowingActualNinePortHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_actual_common_sixteen_nine_history
#print axioms first_growing_common_sixteen_nine_preserves_history

end Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory
