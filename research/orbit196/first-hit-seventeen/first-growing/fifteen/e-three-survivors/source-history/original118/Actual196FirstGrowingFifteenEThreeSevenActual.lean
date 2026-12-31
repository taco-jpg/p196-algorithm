import P196.Actual196FirstGrowingFifteenEThreeSevenCoupling
import P196.Actual196FirstGrowingFifteenEThreeNinthActual

/-! Retain the complete SAME actual ninth-column history and exclude
only its I7=11, I8=7 alternative. No witness or original premise is added. -/
namespace Actual196FirstGrowingFifteenEThreeSevenActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenEThreeSevenActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 7=11 → columnSum i L 8≠7)

theorem refine_fifteen_e_three_seven_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  refine ⟨history,?_⟩
  intro hi11
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,_head⟩ := history.2
  exact fifteen_e_three_eleven_ninth_not_seven K S L N M V v
    (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh ports hi11

theorem fifteen_e_three_seven_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  history.1

#print axioms refine_fifteen_e_three_seven_actual
#print axioms fifteen_e_three_seven_actual_preserves
end Actual196FirstGrowingFifteenEThreeSevenActual
