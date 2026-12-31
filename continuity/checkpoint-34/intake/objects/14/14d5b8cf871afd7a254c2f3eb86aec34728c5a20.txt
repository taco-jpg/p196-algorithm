import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveNextPositive
import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual

/-!
Preserve the complete actual incoming history and its SAME canonical-C bridge.
The next terminal coefficient is positive; target7 keeps only its nonzero
terminal alternative. No new actual entrance is supplied.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeTwelveNextPositive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem positive_ne_zero
    (c : Nat) (hc : 1≤c) : c≠0 := by omega

def FifteenEThreeTwelvePositiveActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
    i h g f e a p c s ∧
  (columnSum i L 7=11 → columnSum i L 8=8 →
    1≤columnSum c V 9 ∧
    (columnSum i L 9=7 →
      DecimalDigits.carry (columnSum e L) (L-10)=0 ∧
      DecimalDigits.carry (columnSum p M) (M-10)=1 ∧ columnSum c V 9=9))

theorem refine_fifteen_e_three_twelve_positive_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  refine ⟨history,?_⟩
  intro hi7 hi8
  have eight : FifteenEThreeEightActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := history.1.1.1
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_hguard,_ninth,_following,_hnext,incoming⟩ := history.2
  have fields := incoming hi7 hi8
  obtain ⟨_h9K,_h9S,_h9L,_h9N,_h9M,h9V⟩ := fields.previous.following_widths
  have h6V := Nat.lt_trans (by decide : 6<9) h9V
  have h7V := Nat.lt_trans (by decide : 7<9) h9V
  have h8V := Nat.lt_trans (by decide : 8<9) h9V
  obtain ⟨_hs,terminal,b0,d0,r0,_ht,_hb,_hd,_hr0,hcolumns,successors⟩ :=
    eight.2.2.1
  have hc6 : columnSum terminal V 6=9 :=
    (hcolumns 6 h6V).trans fields.previous.previous_eighth.c_six
  have hc7 : columnSum terminal V 7=9 :=
    (hcolumns 7 h7V).trans fields.previous.previous_eighth.c_seven
  have hc8 : columnSum terminal V 8=12 :=
    (hcolumns 8 h8V).trans fields.selected_terminal
  have hpositive := original_nine_nine_twelve_next_positive V W0
    (columnSum terminal V) (columnSum b0 V) (columnSum d0 V)
    (columnSum r0 V) (columnSum s W0) successors h9V hc6 hc7 hc8
  rw [hcolumns 9 h9V] at hpositive
  refine ⟨hpositive,?_⟩
  intro hi9
  obtain ⟨_hir,_hh,_hhr,_hg,_hgr,_hf,_hfr,_he,_ha,_hp,hterminal⟩ :=
    fields.seven_ninth hi9
  rcases hterminal with ⟨her0,hpr1,hc9⟩ | ⟨_her1,hc0⟩
  · exact ⟨her0,hpr1,hc9⟩
  · exact False.elim ((positive_ne_zero (columnSum c V 9) hpositive) hc0)

theorem fifteen_e_three_twelve_positive_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightTwelveIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  history.1

#print axioms refine_fifteen_e_three_twelve_positive_actual
#print axioms fifteen_e_three_twelve_positive_actual_preserves

end Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
