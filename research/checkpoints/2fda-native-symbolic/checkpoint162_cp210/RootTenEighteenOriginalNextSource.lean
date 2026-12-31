import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenDownstream
import P196.Actual196C2BOneHighSeventhTerminalEight

/-!
Continue the same original C-to-B-to-D-to-R-to-S history in the I9=18 branch.
The two surviving C branches force distinct seventh successor columns.
All original actual history is retained; no whole-branch exclusion is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEighteenDownstream

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fixed_sixth_lower_fields
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) :
    DecimalDigits.carry C 7=0 ∧ B 6=9 ∧
    DecimalDigits.carry B 6=1 ∧ DecimalDigits.carry B 7=1 := by
  have hV := history.width
  obtain ⟨hc5,hcl5,hcl6,hbl5,_hdl5,_hrl5,_hr4⟩ :=
    (highSeventhEightPending% fixed_prefix_lower_carries) V W C B D R S history
  have hcbit7 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-7) (Nat.sub_le V 7)
  have hCr6 := (positiveBoundaryAccepted% reverse_frame) C V 6
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr6
  rw [hc6,history.back_C_six] at hCr6
  have hcr7 : DecimalDigits.carry C (V-7)=1 := by
    unfold SevenColumn.carry at hCr6
    omega
  have hcl7 : DecimalDigits.carry C 7=0 := by
    change (C 6+DecimalDigits.carry C 6)/10=0
    rw [hc6,hcl6]
  have hB5 := (positiveBoundaryAccepted% nongrowing_emission) C V 5
    history.admissible_C (by omega) history.mode_C
  have hB6 := (positiveBoundaryAccepted% nongrowing_emission) C V 6
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB5 hB6
  rw [history.map_CB 5 (by omega),hc5,hcl5,history.back_C_six] at hB5
  rw [history.map_CB 6 (by omega),hc6,hcl6,hcr7] at hB6
  have hb5 : B 5=15 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB5
  have hb6 : B 6=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB6
  have hbl6 : DecimalDigits.carry B 6=1 := by
    change (B 5+DecimalDigits.carry B 5)/10=1
    rw [hb5,hbl5]
  have hbl7 : DecimalDigits.carry B 7=1 := by
    change (B 6+DecimalDigits.carry B 6)/10=1
    rw [hb6,hbl6]
  exact ⟨hcl7,hb6,hbl6,hbl7⟩

theorem original_fifteen_ten_next
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 8<V) (hc6 : C 6=9) (hc7 : C 7=15)
    (hc8 : C 8=10) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 7=6 ∧ S 6=5 ∧ S 7=7 := by
  have hVW := history.width_RS
  obtain ⟨_hr5,hr6,hs6⟩ := original_high_seventh_terminal_eight
    V W C B D R S history hc6 (Or.inr hc7) hs5
  obtain ⟨hcl7,hb6,hbl6,hbl7⟩ :=
    fixed_sixth_lower_fields V W C B D R S history hc6
  have hcbit9 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hbbit9 := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hdbit9 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hrbit8 := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-8) (Nat.sub_le V 8)
  have hCr8 := (positiveBoundaryAccepted% reverse_frame) C V 8
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr8
  have hBr8 := (positiveBoundaryAccepted% reverse_frame) B V 8
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr8
  have hBr7 := (positiveBoundaryAccepted% reverse_frame) B V 7
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr7
  have hDr8 := (positiveBoundaryAccepted% reverse_frame) D V 8
    history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr8
  have hRr7 := (positiveBoundaryAccepted% reverse_frame) R V 7
    history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr7
  have hB7 := (positiveBoundaryAccepted% nongrowing_emission) C V 7
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB7
  rw [history.map_CB 7 (by omega)] at hB7
  have hB8 := (positiveBoundaryAccepted% nongrowing_emission) C V 8
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB8
  rw [history.map_CB 8 (by omega)] at hB8
  have hD6 := (positiveBoundaryAccepted% nongrowing_emission) B V 6
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD6
  rw [history.map_BD 6 (by omega)] at hD6
  have hD7 := (positiveBoundaryAccepted% nongrowing_emission) B V 7
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD7
  rw [history.map_BD 7 (by omega)] at hD7
  have hD8 := (positiveBoundaryAccepted% nongrowing_emission) B V 8
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD8
  rw [history.map_BD 8 (by omega)] at hD8
  have hR7 := (positiveBoundaryAccepted% nongrowing_emission) D V 7
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR7
  rw [history.map_DR 7 (by omega)] at hR7
  have hS7 := (positiveBoundaryAccepted% growing_emission) R V 7
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS7
  rw [history.map_RS 7 (by omega)] at hS7
  have hcl8 : DecimalDigits.carry C 8=1 := by
    change (C 7+DecimalDigits.carry C 7)/10=1
    rw [hc7,hcl7]
  have hcr8 : DecimalDigits.carry C (V-8)=1 := by
    rw [hc8] at hCr8
    unfold SevenColumn.carry at hCr8
    omega
  have hb7 : B 7=11 := by
    simpa only [hc7,hcl7,hcr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB7
  have hb8 : B 8=1+DecimalDigits.carry C (V-9) := by
    rw [hc8,hcl8] at hB8
    unfold SevenColumn.lowDigit at hB8
    omega
  have hbr8 : DecimalDigits.carry B (V-8)=0 := by
    rw [hb8] at hBr8
    unfold SevenColumn.carry at hBr8
    omega
  have hbr7 : DecimalDigits.carry B (V-7)=1 := by
    rw [hb7,hbr8] at hBr7
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hBr7.symm
  have hd6 : D 6=0 := by
    simpa only [hb6,hbl6,hbr7,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD6
  have hd7 : D 7=3 := by
    simpa only [hb7,hbl7,hbr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD7
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hd8 : D 8≤6 := by
    rw [hb8,hbl8] at hD8
    unfold SevenColumn.lowDigit at hD8
    omega
  have hdr8 : DecimalDigits.carry D (V-8)=0 := by
    unfold SevenColumn.carry at hDr8
    omega
  have hdl6bit := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 6 (by omega)
  have hdl7 : DecimalDigits.carry D 7=0 := by
    change (D 6+DecimalDigits.carry D 6)/10=0
    rw [hd6]
    omega
  have hr7 : R 7=6 := by
    simpa only [hd7,hdl7,hdr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hR7
  have hrr7 : DecimalDigits.carry R (V-7)=0 := by
    rw [hr7] at hRr7
    unfold SevenColumn.carry at hRr7
    omega
  have hrl6bit := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 6 (by omega)
  have hrl7 : DecimalDigits.carry R 7=0 := by
    change (R 6+DecimalDigits.carry R 6)/10=0
    rw [hr6]
    omega
  have hs7 : S 7=7 := by
    simpa only [hr7,hrl7,hr6,hrr7,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hS7
  exact ⟨history,hr7,hs6,hs7⟩

theorem original_fourteen_seventeen_two_next
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=14)
    (hc8 : C 8=17) (hc9 : C 9=2) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 7=1 ∧ R 8=3 ∧ S 6=5 ∧ S 7=2 ∧ S 8=4 := by
  have hVW := history.width_RS
  obtain ⟨_hr5,hr6,hs6⟩ := original_high_seventh_terminal_eight
    V W C B D R S history hc6 (Or.inl hc7) hs5
  obtain ⟨hcl7,hb6,hbl6,hbl7⟩ :=
    fixed_sixth_lower_fields V W C B D R S history hc6
  have hcbit10 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hbbit10 := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hdbit10 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hrbit8 := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-8) (Nat.sub_le V 8)
  have hrbit9 := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hCr9 := (positiveBoundaryAccepted% reverse_frame) C V 9
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr9
  have hCr8 := (positiveBoundaryAccepted% reverse_frame) C V 8
    history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr8
  have hBr9 := (positiveBoundaryAccepted% reverse_frame) B V 9
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr9
  have hBr8 := (positiveBoundaryAccepted% reverse_frame) B V 8
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr8
  have hBr7 := (positiveBoundaryAccepted% reverse_frame) B V 7
    history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr7
  have hDr9 := (positiveBoundaryAccepted% reverse_frame) D V 9
    history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr9
  have hDr8 := (positiveBoundaryAccepted% reverse_frame) D V 8
    history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr8
  have hRr7 := (positiveBoundaryAccepted% reverse_frame) R V 7
    history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr7
  have hRr8 := (positiveBoundaryAccepted% reverse_frame) R V 8
    history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr8
  have hB7 := (positiveBoundaryAccepted% nongrowing_emission) C V 7
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB7
  rw [history.map_CB 7 (by omega)] at hB7
  have hB8 := (positiveBoundaryAccepted% nongrowing_emission) C V 8
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB8
  rw [history.map_CB 8 (by omega)] at hB8
  have hB9 := (positiveBoundaryAccepted% nongrowing_emission) C V 9
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB9
  rw [history.map_CB 9 (by omega)] at hB9
  have hD6 := (positiveBoundaryAccepted% nongrowing_emission) B V 6
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD6
  rw [history.map_BD 6 (by omega)] at hD6
  have hD7 := (positiveBoundaryAccepted% nongrowing_emission) B V 7
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD7
  rw [history.map_BD 7 (by omega)] at hD7
  have hD8 := (positiveBoundaryAccepted% nongrowing_emission) B V 8
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD8
  rw [history.map_BD 8 (by omega)] at hD8
  have hD9 := (positiveBoundaryAccepted% nongrowing_emission) B V 9
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD9
  rw [history.map_BD 9 (by omega)] at hD9
  have hR7 := (positiveBoundaryAccepted% nongrowing_emission) D V 7
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR7
  rw [history.map_DR 7 (by omega)] at hR7
  have hR8 := (positiveBoundaryAccepted% nongrowing_emission) D V 8
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR8
  rw [history.map_DR 8 (by omega)] at hR8
  have hS7 := (positiveBoundaryAccepted% growing_emission) R V 7
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS7
  rw [history.map_RS 7 (by omega)] at hS7
  have hS8 := (positiveBoundaryAccepted% growing_emission) R V 8
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS8
  rw [history.map_RS 8 (by omega)] at hS8
  have hcl8 : DecimalDigits.carry C 8=1 := by
    change (C 7+DecimalDigits.carry C 7)/10=1
    rw [hc7,hcl7]
  have hcl9 : DecimalDigits.carry C 9=1 := by
    change (C 8+DecimalDigits.carry C 8)/10=1
    rw [hc8,hcl8]
  have hcr9 : DecimalDigits.carry C (V-9)=0 := by
    rw [hc9] at hCr9
    unfold SevenColumn.carry at hCr9
    omega
  have hcr8 : DecimalDigits.carry C (V-8)=1 := by
    rw [hc8,hcr9] at hCr8
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hCr8.symm
  have hb7 : B 7=9 := by
    simpa only [hc7,hcl7,hcr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB7
  have hb8 : B 8=15 := by
    simpa only [hc8,hcl8,hcr9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB8
  have hb9 : B 9=5+DecimalDigits.carry C (V-10) := by
    rw [hc9,hcl9] at hB9
    unfold SevenColumn.lowDigit at hB9
    omega
  have hbr9 : DecimalDigits.carry B (V-9)=0 := by
    rw [hb9] at hBr9
    unfold SevenColumn.carry at hBr9
    omega
  have hbr8 : DecimalDigits.carry B (V-8)=1 := by
    rw [hb8,hbr9] at hBr8
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hBr8.symm
  have hbr7 : DecimalDigits.carry B (V-7)=1 := by
    rw [hb7,hbr8] at hBr7
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hBr7.symm
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hbl9 : DecimalDigits.carry B 9=1 := by
    change (B 8+DecimalDigits.carry B 8)/10=1
    rw [hb8,hbl8]
  have hd6 : D 6=0 := by
    simpa only [hb6,hbl6,hbr7,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD6
  have hd7 : D 7=0 := by
    simpa only [hb7,hbl7,hbr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD7
  have hd8 : D 8=11 := by
    simpa only [hb8,hbl8,hbr9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hD8
  have hd9 : D 9=11+2*DecimalDigits.carry C (V-10)+DecimalDigits.carry B (V-10) := by
    rw [hb9,hbl9] at hD9
    unfold SevenColumn.lowDigit at hD9
    omega
  have hdr9 : DecimalDigits.carry D (V-9)=1 := by
    rw [hd9] at hDr9
    unfold SevenColumn.carry at hDr9
    omega
  have hdr8 : DecimalDigits.carry D (V-8)=1 := by
    rw [hd8,hdr9] at hDr8
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hDr8.symm
  have hdl6bit := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 6 (by omega)
  have hdl7 : DecimalDigits.carry D 7=0 := by
    change (D 6+DecimalDigits.carry D 6)/10=0
    rw [hd6]
    omega
  have hdl8 : DecimalDigits.carry D 8=0 := by
    change (D 7+DecimalDigits.carry D 7)/10=0
    rw [hd7,hdl7]
  have hr7 : R 7=1 := by
    simpa only [hd7,hdl7,hdr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hR7
  have hr8 : R 8=3 := by
    simpa only [hd8,hdl8,hdr9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hR8
  have hrr7 : DecimalDigits.carry R (V-7)=0 := by
    rw [hr7] at hRr7
    unfold SevenColumn.carry at hRr7
    omega
  have hrr8 : DecimalDigits.carry R (V-8)=0 := by
    rw [hr8] at hRr8
    unfold SevenColumn.carry at hRr8
    omega
  have hrl6bit := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 6 (by omega)
  have hrl7 : DecimalDigits.carry R 7=0 := by
    change (R 6+DecimalDigits.carry R 6)/10=0
    rw [hr6]
    omega
  have hrl8 : DecimalDigits.carry R 8=0 := by
    change (R 7+DecimalDigits.carry R 7)/10=0
    rw [hr7,hrl7]
  have hs7 : S 7=2 := by
    simpa only [hr7,hrl7,hr6,hrr7,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hS7
  have hs8 : S 8=4 := by
    simpa only [hr8,hrl8,hr7,hrr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hS8
  exact ⟨history,hr7,hr8,hs6,hs7,hs8⟩

theorem actual_ten_eighteen_original_next
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum s W0 6=5 ∧
    ((columnSum c V 7=15 ∧ columnSum c V 8=10 ∧
      6≤columnSum c V 9 ∧ columnSum c V 9≤10 ∧ columnSum s W0 7=7) ∨
     (columnSum c V 7=14 ∧ columnSum c V 8=17 ∧ columnSum c V 9=2 ∧
      columnSum s W0 7=2 ∧ columnSum s W0 8=4)) := by
  have saved := history
  have states := (actual_ten_terminal_eight_eighteen_downstream
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9).2
  obtain ⟨_j,_S,_q,_K,_ba,_bb,_bc,_bd,_be,_bf,_bg,_bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have h9L : 9<L := by
    have hR := ninth.ancestor_width
    have hRK := ninth.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  have h9V : 9<V := by
    have hLN := base.width_EA
    have hNM := base.width_AP
    have hMV := base.width_PC
    omega
  have hc6 : columnSum c V 6=9 := by
    simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
  obtain ⟨_hKV,_hSactual,terminal,bb,dd,rr,_hCactual,_hBactual,_hDactual,
    _hRactual,hcolumns,successors⟩ :=
    original_fifth_same_c_successor_frame t L N M V K0 W0 v e a p c s
      saved.1.1 saved.1.2.1 ports.previous_remaining.previous.sixth.original_v_zero
  have hc6' : columnSum terminal V 6=9 := by
    rw [hcolumns 6 (by omega)]
    exact hc6
  rcases states with high | low
  · have hc7' : columnSum terminal V 7=15 := by
      rw [hcolumns 7 (by omega)]
      exact high.1
    have hc8' : columnSum terminal V 8=10 := by
      rw [hcolumns 8 (by omega)]
      exact high.2.1
    obtain ⟨_same,_hr7,hs6,hs7⟩ := original_fifteen_ten_next V W0
      (columnSum terminal V) (columnSum bb V) (columnSum dd V)
      (columnSum rr V) (columnSum s W0) successors (by omega) hc6' hc7' hc8' hs5
    exact ⟨saved,hs6,Or.inl ⟨high.1,high.2.1,high.2.2.1,high.2.2.2,hs7⟩⟩
  · have hc7' : columnSum terminal V 7=14 := by
      rw [hcolumns 7 (by omega)]
      exact low.1
    have hc8' : columnSum terminal V 8=17 := by
      rw [hcolumns 8 (by omega)]
      exact low.2.1
    have hc9' : columnSum terminal V 9=2 := by
      rw [hcolumns 9 h9V]
      exact low.2.2
    obtain ⟨_same,_hr7,_hr8,hs6,hs7,hs8⟩ := original_fourteen_seventeen_two_next V W0
      (columnSum terminal V) (columnSum bb V) (columnSum dd V)
      (columnSum rr V) (columnSum s W0) successors h9V hc6' hc7' hc8' hc9' hs5
    exact ⟨saved,hs6,Or.inr ⟨low.1,low.2.1,low.2.2,hs7,hs8⟩⟩

#print axioms original_fifteen_ten_next
#print axioms original_fourteen_seventeen_two_next
#print axioms actual_ten_eighteen_original_next

end Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
