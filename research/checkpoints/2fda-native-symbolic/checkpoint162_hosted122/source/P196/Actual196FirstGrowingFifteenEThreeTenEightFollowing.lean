import Lean
import P196.Actual196C2BOneHighSeventhTerminalEight

/-!
Same actual high-terminal history, next I/H/G column. All surviving
reverse-port alternatives remain; the needed width is derived.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEightFollowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196C2BOneHighSeventhTerminalEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_eight_following_scalar
    (i h g ri rh rg : Nat)
    (hi : i≤18) (hri : ri≤1) (hrh : rh≤1) (hrg : rg≤1)
    (hIr : SevenColumn.carry i ri=1)
    (hIH : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i ri)
    (hHr : SevenColumn.carry h rh=1)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h rh)
    (hGr : SevenColumn.carry g rg=1) :
    (i=14 ∧ ri=0 ∧ h=9 ∧ rh=1 ∧ g=9 ∧ rg=1) ∨
    (i=16 ∧ ri=1 ∧ h=14 ∧ rh=1 ∧ g=9 ∧ rg=1) ∨
    (i=17 ∧ ((ri=0 ∧ h=15) ∨ (ri=1 ∧ h=16))) ∨
    (i=18 ∧ ((ri=0 ∧ h=17) ∨ (ri=1 ∧ h=18))) := by
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at hIr
    omega
  rcases (show i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨
      i=15 ∨ i=16 ∨ i=17 ∨ i=18 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  <;> rcases (show ri=0 ∨ ri=1 by omega) with rfl | rfl
  <;> rcases (show rh=0 ∨ rh=1 by omega) with rfl | rfl
  <;> rcases (show rg=0 ∨ rg=1 by omega) with rfl | rfl
  <;> simp_all [SevenColumn.carry,SevenColumn.lowDigit]
  <;> omega

theorem actual_ten_terminal_eight_following_cases
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    ((columnSum i L 9=14 ∧ DecimalDigits.carry (columnSum i L) (L-10)=0 ∧
      columnSum h L 9=9 ∧ DecimalDigits.carry (columnSum h L) (L-10)=1 ∧
      columnSum g L 9=9 ∧ DecimalDigits.carry (columnSum g L) (L-10)=1) ∨
     (columnSum i L 9=16 ∧ DecimalDigits.carry (columnSum i L) (L-10)=1 ∧
      columnSum h L 9=14 ∧ DecimalDigits.carry (columnSum h L) (L-10)=1 ∧
      columnSum g L 9=9 ∧ DecimalDigits.carry (columnSum g L) (L-10)=1) ∨
     (columnSum i L 9=17 ∧
      ((DecimalDigits.carry (columnSum i L) (L-10)=0 ∧ columnSum h L 9=15) ∨
       (DecimalDigits.carry (columnSum i L) (L-10)=1 ∧ columnSum h L 9=16))) ∨
     (columnSum i L 9=18 ∧
      ((DecimalDigits.carry (columnSum i L) (L-10)=0 ∧ columnSum h L 9=17) ∨
       (DecimalDigits.carry (columnSum i L) (L-10)=1 ∧ columnSum h L 9=18)))) := by
  have saved := history
  obtain ⟨_saved,hi8,hir9,hh8,hhr9,_hg8,hgr9,_hs6,_hr⟩ :=
    actual_ten_terminal_eight_next
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr0,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have h9L : 9<L := by
    have hR := ninth.ancestor_width
    have hRK := ninth.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  have hlI9 : DecimalDigits.carry (columnSum i L) 9=1 := by
    have hbit := DecimalDigits.carry_bounded (columnSum i L) L
      base.admissible_I.2.2.1 8 (by omega)
    change (columnSum i L 8+DecimalDigits.carry (columnSum i L) 8)/10=1
    rw [hi8]
    omega
  have hlH9 : DecimalDigits.carry (columnSum h L) 9=0 := by
    have hbit := DecimalDigits.carry_bounded (columnSum h L) L
      base.admissible_H.2.2.1 8 (by omega)
    change (columnSum h L 8+DecimalDigits.carry (columnSum h L) 8)/10=0
    rw [hh8]
    omega
  have hIH := (positiveBoundaryAccepted% nongrowing_emission)
    (columnSum i L) L 9 base.admissible_I h9L base.mode_I
  have hHG := (positiveBoundaryAccepted% nongrowing_emission)
    (columnSum h L) L 9 base.admissible_H h9L base.mode_H
  have hIr := (positiveBoundaryAccepted% reverse_frame)
    (columnSum i L) L 9 base.admissible_I h9L
  have hHr := (positiveBoundaryAccepted% reverse_frame)
    (columnSum h L) L 9 base.admissible_H h9L
  have hGr := (positiveBoundaryAccepted% reverse_frame)
    (columnSum g L) L 9 base.admissible_G h9L
  simp only [Nat.reduceAdd] at hIH hHG hIr hHr hGr
  rw [base.map_IH 9 h9L,hlI9] at hIH
  rw [base.map_HG 9 h9L,hlH9] at hHG
  rw [hir9] at hIr
  rw [hhr9] at hHr
  rw [hgr9] at hGr
  have result := ten_eight_following_scalar
    (columnSum i L 9) (columnSum h L 9) (columnSum g L 9)
    (DecimalDigits.carry (columnSum i L) (L-10))
    (DecimalDigits.carry (columnSum h L) (L-10))
    (DecimalDigits.carry (columnSum g L) (L-10))
    (base.admissible_I.2.2.1 9 h9L)
    (DecimalDigits.carry_bounded (columnSum i L) L base.admissible_I.2.2.1 _ (Nat.sub_le L 10))
    (DecimalDigits.carry_bounded (columnSum h L) L base.admissible_H.2.2.1 _ (Nat.sub_le L 10))
    (DecimalDigits.carry_bounded (columnSum g L) L base.admissible_G.2.2.1 _ (Nat.sub_le L 10))
    hIr hIH hHr hHG hGr
  exact ⟨saved,result⟩

#print axioms ten_eight_following_scalar
#print axioms actual_ten_terminal_eight_following_cases

end Actual196FirstGrowingFifteenEThreeTenEightFollowing
