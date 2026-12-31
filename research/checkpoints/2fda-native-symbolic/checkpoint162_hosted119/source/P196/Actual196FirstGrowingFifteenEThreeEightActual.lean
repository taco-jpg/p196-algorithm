import P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
import P196.Actual196FirstGrowingFifteenEThreeSevenActual
import P196.Actual196C2BOneSameCOriginalSuccessor

/-!
Retain the complete SAME actual history and attach the original successor frame.
Canonical column identification is supplied by the explicit SAME-C bridge.
Only the selected I7=11, I8=8 alternative gains the two terminal cases.
-/
namespace Actual196FirstGrowingFifteenEThreeEightActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeEightSuccessor
open Actual196FirstGrowingFifteenEThreeSevenActual
open Actual196C2BOneSameCOriginalSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenEThreeEightActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  K0=V ∧ SameCOriginalSuccessorFrame t V W0 c s ∧
  (columnSum i L 7=11 → columnSum i L 8=8 →
    (columnSum c V 8=9 ∨
      (columnSum c V 8=12 ∧ columnSum s W0 5=7)))

theorem refine_fifteen_e_three_eight_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  have actual := history.1.1.1
  have original := history.1.1.2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,_head⟩ := history.1.2
  have hv : v=0 := ports.previous_remaining.previous.sixth.original_v_zero
  have bridge := original_fifth_same_c_successor_frame
    t L N M V K0 W0 v e a p c s actual original hv
  refine ⟨history,bridge.1,bridge.2,?_⟩
  intro hi7 hi8
  have fields := fifteen_e_three_eight_fields K S L N M V v
    (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh ports hi7 hi8
  obtain ⟨_hs,terminal,b,d,r,_hc,_hb,_hd,_hr,hcolumns,successors⟩ := bridge.2
  have h6 : 6<V := Nat.lt_trans (by decide : 6<8) fields.width_eighth
  have h7 : 7<V := Nat.lt_trans (by decide : 7<8) fields.width_eighth
  have hc6 : columnSum terminal V 6=9 :=
    (hcolumns 6 h6).trans fields.c_six
  have hc7 : columnSum terminal V 7=9 :=
    (hcolumns 7 h7).trans fields.c_seven
  have hc8lo : 9≤columnSum terminal V 8 := by
    rw [hcolumns 8 fields.width_eighth]
    exact fields.c_eight_lower
  have hc8hi : columnSum terminal V 8≤12 := by
    rw [hcolumns 8 fields.width_eighth]
    exact fields.c_eight_upper
  have hcases := original_nine_nine_eighth_cases V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) successors
    fields.width_eighth hc6 hc7 hc8lo hc8hi
  rcases hcases with hc9 | ⟨hc12,hs7⟩
  · exact Or.inl ((hcolumns 8 fields.width_eighth).symm.trans hc9)
  · exact Or.inr ⟨(hcolumns 8 fields.width_eighth).symm.trans hc12,hs7⟩

theorem fifteen_e_three_eight_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeSevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  history.1

end Actual196FirstGrowingFifteenEThreeEightActual

#print axioms Actual196FirstGrowingFifteenEThreeEightActual.refine_fifteen_e_three_eight_actual
#print axioms Actual196FirstGrowingFifteenEThreeEightActual.fifteen_e_three_eight_actual_preserves
