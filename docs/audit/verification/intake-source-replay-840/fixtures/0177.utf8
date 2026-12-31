import P196.Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory
import P196.Actual196CommonSixteenNineHeadEighteenPositiveNinthHistory

/-!
The original actual history is the only input. Its complete f/g/h/i tuple,
four actual nongrowing steps, full eight-word restriction and four original
alternatives are retained. Only the v=0/I6=16/I7=9 alternative gains the
positive actual head18 ninth-column refinement for the SAME i and downstream
words. The positive frame is derived here; no new original premise is assumed.
-/
namespace Actual196C2BOneJZeroFirstGrowingHeadEighteenPositiveNinthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroFirstGrowingNinePortHistory
open Actual196C2BOneJZeroFirstGrowingCommonSixteenNineHistory
open Actual196OneThreeSixEightThirteenSeventeenSixteenNineEarlier
open Actual196CommonSixteenNineHeadEighteenHistory
open Actual196CommonSixteenNineHeadEighteenSecondRootHistory
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196CommonSixteenNineHeadEighteenPositiveNinthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingActualHeadEighteenPositiveNinthHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c ∧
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
      SelectedCommonActualHistory (t-4) L i) ∧
    (v=0 → columnSum i L 6=16 → columnSum i L 7=9 →
      SelectedHeadEighteenPositiveNinthHistory (t-4) L N M V v i
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V))

theorem refine_first_growing_actual_head_eighteen_positive_ninth_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c) :
    FirstGrowingActualHeadEighteenPositiveNinthHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hport,hselected⟩ := history
  have hnew : v=0 → columnSum i L 6=16 → columnSum i L 7=9 →
      SelectedHeadEighteenPositiveNinthHistory (t-4) L N M V v i
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V) := by
    intro hv hi6 hi7
    have hhead0 := refine_selected_sixteen_nine_head_eighteen_history
      (t-4) L i (hselected hv hi6 hi7)
    have hhead := refine_selected_head_eighteen_second_root_history
      (t-4) L i hhead0
    have hpositive := first_growing_sixteen_nine_positive_ports
      L N M V v (columnSum i L) (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N) (columnSum p M)
      (columnSum c V) restriction.1 hv hi6 hi7
    exact refine_selected_head_eighteen_positive_ninth_history
      (t-4) L N M V v i (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N) (columnSum p M)
      (columnSum c V) hhead hpositive
  exact ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hport,hselected,hnew⟩

theorem first_growing_positive_ninth_preserves_common_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualHeadEighteenPositiveNinthHistory t L N M V v e a p c) :
    FirstGrowingActualCommonSixteenNineHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_actual_head_eighteen_positive_ninth_history
#print axioms first_growing_positive_ninth_preserves_common_history

end Actual196C2BOneJZeroFirstGrowingHeadEighteenPositiveNinthHistory
