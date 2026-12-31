import P196.Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling
import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual

/-!
Preserve the complete incoming actual record and restrict the ninth
coefficient of its SAME selected target. Both five and seven remain.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenEThreeTwelveFourExcludedActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
    i h g f e a p c s ∧
  (columnSum i L 7=11 → columnSum i L 8=8 →
    columnSum i L 9=5 ∨ columnSum i L 9=7)

theorem refine_fifteen_e_three_twelve_four_excluded_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFourExcludedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  refine ⟨history,?_⟩
  intro hi7 hi8
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_hguard,_ninth,_following,_hnext,incoming⟩ := history.2
  exact fifteen_e_three_twelve_five_or_seven R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (incoming hi7 hi8)

theorem fifteen_e_three_twelve_four_excluded_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFourExcludedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  history.1

#print axioms refine_fifteen_e_three_twelve_four_excluded_actual
#print axioms fifteen_e_three_twelve_four_excluded_actual_preserves

end Actual196FirstGrowingFifteenEThreeTwelveFourExclusionActual
