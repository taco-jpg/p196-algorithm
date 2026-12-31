import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling
import P196.Actual196FirstGrowingFifteenEThreeEightFollowingActual

/-!
The complete actual following history remains the first field. Its SAME
incoming maps exclude the selected C8=9 state. The C8=12, S5=7 survivor
and its original I9 interval remain, with no new entrance or width premise.
-/
namespace Actual196FirstGrowingFifteenEThreeEightNineExclusionActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenEThreeEightTwelveActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  (columnSum i L 7=11 → columnSum i L 8=8 →
    columnSum c V 8=12 ∧ columnSum s W0 5=7 ∧
    4≤columnSum i L 9 ∧ columnSum i L 9≤7)

theorem fifteen_e_three_eight_nine_actual_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hc8 : columnSum c V 8=9) : False := by
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,following,hnext⟩ := history.2
  obtain ⟨_hi9,_hh9,_hg9,hf9,he9,ha9,hp9,hc9,hgb10,hfb10⟩ := hnext hi7 hi8 hc8
  exact fifteen_e_three_eight_nine_impossible R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (following hi7 hi8) hc8
    ⟨hf9,he9,ha9,hp9,hc9,hgb10,hfb10⟩

theorem refine_fifteen_e_three_eight_twelve_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  refine ⟨history,?_⟩
  intro hi7 hi8
  have hnotnine : columnSum c V 8≠9 := by
    intro hc8
    exact fifteen_e_three_eight_nine_actual_impossible
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hi8 hc8
  have htwelve : columnSum c V 8=12 ∧ columnSum s W0 5=7 := by
    rcases history.1.2.2.2 hi7 hi8 with hnine | htwelve
    · exact False.elim (hnotnine hnine)
    · exact htwelve
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,following,_hnext⟩ := history.2
  rcases (following hi7 hi8).following_cases with hnine | hcase
  · exact False.elim (hnotnine hnine.1)
  · obtain ⟨_hc8,_hp8,_ha8,_he8,_hf8,_hib9,_hhb9,_hgb9,_hfb9,_hpb9,
      hilo,hihi⟩ := hcase
    exact ⟨htwelve.1,htwelve.2,hilo,hihi⟩

theorem fifteen_e_three_eight_twelve_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  history.1

#print axioms fifteen_e_three_eight_nine_actual_impossible
#print axioms refine_fifteen_e_three_eight_twelve_actual
#print axioms fifteen_e_three_eight_twelve_actual_preserves

end Actual196FirstGrowingFifteenEThreeEightNineExclusionActual
