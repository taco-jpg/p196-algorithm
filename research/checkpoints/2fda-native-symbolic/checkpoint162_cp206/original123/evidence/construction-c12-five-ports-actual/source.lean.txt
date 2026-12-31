import P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
import P196.Actual196FirstGrowingFifteenEThreeTwelvePositiveActual

/-!
Retain the full positive actual history. Only the selected ninth value five
receives the new relation between its original I/H reverse ports.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenEThreeTwelveFivePortsActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
    i h g f e a p c s ∧
  (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
    DecimalDigits.carry (columnSum i L) (L-10)=1 →
    DecimalDigits.carry (columnSum h L) (L-10)=0)

theorem refine_fifteen_e_three_twelve_five_ports_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFivePortsActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  refine ⟨history,?_⟩
  intro hi7 hi8 hi5 hir1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_hguard,_ninth,_following,_hnext,incoming⟩ := history.1.2
  have fields := incoming hi7 hi8
  have hcpos := (history.2 hi7 hi8).1
  exact (fifteen_e_three_twelve_five_reverse_restriction
    R K S L N M V v (columnSum r R) (columnSum q K) (columnSum j S)
    (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n fields hcpos).2 hi5 hir1

theorem fifteen_e_three_twelve_five_ports_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFivePortsActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  history.1

#print axioms refine_fifteen_e_three_twelve_five_ports_actual
#print axioms fifteen_e_three_twelve_five_ports_actual_preserves
end Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
