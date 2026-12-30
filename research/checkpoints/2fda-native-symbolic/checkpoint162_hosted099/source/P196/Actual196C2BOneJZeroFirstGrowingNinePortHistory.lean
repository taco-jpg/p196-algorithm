import P196.Actual196C2BOneJZeroFirstGrowingEighthReduced
import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
The complete reduced actual history and its SAME four earlier witnesses
are retained. Only I 6=16, I 7=9, v=0 gains the derived G reverse port.
Every other original branch and the original age/width data remain explicit.
-/
namespace Actual196C2BOneJZeroFirstGrowingNinePortHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroFirstGrowingNinePort

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingActualNinePortHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualEighthReducedHistory t L N M V v e a p c ∧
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

theorem refine_first_growing_actual_nine_port_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualEighthReducedHistory t L N M V v e a p c) :
    FirstGrowingActualNinePortHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases⟩ := history
  have hport : v=0 → columnSum i L 6=16 → columnSum i L 7=9 →
      DecimalDigits.carry (columnSum g L) (L-7)=1 := by
    intro hv hiSix hiSeven
    exact first_growing_sixteen_nine_reverse_seven_one
      L N M V v (columnSum i L) (columnSum h L) (columnSum g L)
      (columnSum f L) (columnSum e L) (columnSum a N)
      (columnSum p M) (columnSum c V) restriction.1 hv hiSix hiSeven
  exact ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hport⟩

theorem first_growing_actual_nine_port_preserves_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualNinePortHistory t L N M V v e a p c) :
    FirstGrowingActualEighthReducedHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_actual_nine_port_history
#print axioms first_growing_actual_nine_port_preserves_history

end Actual196C2BOneJZeroFirstGrowingNinePortHistory
