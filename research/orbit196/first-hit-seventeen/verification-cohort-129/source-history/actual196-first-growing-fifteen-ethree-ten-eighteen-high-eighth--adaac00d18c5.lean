import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext

/-!
Continue only the same C7=15,C8=10 original-successor arm.
The eighth successor column is restricted without dropping the old history.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "i18OriginalNext%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
    (`Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext ++ n.getId)))

def HighEighthCases (u r8 s8 : Nat) : Prop :=
  (u=0 ∧ ((r8=7 ∧ s8=13) ∨ (r8=8 ∧ s8=14) ∨
    (r8=9 ∧ (s8=15 ∨ s8=16)))) ∨
  (u=1 ∧ r8=10 ∧ s8=7)

theorem high_eighth_scalar
    (x a b c e u b9 v d8 d9 w r8 z s8 : Nat)
    (hxlo : 6≤x) (hxhi : x≤10)
    (ha : a<2) (hb : b<2) (hc : c<2) (he : e<2)
    (hu : u=SevenColumn.carry x a)
    (hb9 : b9=SevenColumn.lowDigit x 1+SevenColumn.lowDigit x a)
    (hv : v=SevenColumn.carry b9 b)
    (hd8 : d8=3+2*u+v)
    (hd9 : d9=SevenColumn.lowDigit b9 0+SevenColumn.lowDigit b9 b)
    (hw : w=SevenColumn.carry d9 c)
    (hr8 : r8=2*d8+w)
    (hz : z=SevenColumn.carry r8 e)
    (hs8 : s8=SevenColumn.lowDigit r8 0+SevenColumn.lowDigit 6 z) :
    HighEighthCases u r8 s8 := by
  have hxCases : x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 := by omega
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  have heCases : e=0 ∨ e=1 := by omega
  subst u
  subst b9
  subst v
  subst d8
  subst d9
  subst w
  subst r8
  subst z
  subst s8
  rcases hxCases with rfl | rfl | rfl | rfl | rfl <;>
    rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    rcases heCases with rfl | rfl
  all_goals
    unfold HighEighthCases
    decide +kernel

theorem original_fifteen_ten_eighth
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=15)
    (hc8 : C 8=10) (hc9lo : 6≤C 9) (hc9hi : C 9≤10)
    (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    S 6=5 ∧ S 7=7 ∧
    HighEighthCases (DecimalDigits.carry C (V-9)) (R 8) (S 8) := by
  obtain ⟨_same,hr7,hs6,hs7⟩ := original_fifteen_ten_next
    V W C B D R S history (by omega) hc6 hc7 hc8 hs5
  obtain ⟨hcl7,_hb6,_hbl6,hbl7⟩ :=
    (i18OriginalNext% fixed_sixth_lower_fields) V W C B D R S history hc6
  have hVW := history.width_RS
  have hcbit9 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hcbit10 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hbbit9 := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hbbit10 := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hdbit9 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hdbit10 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-10) (Nat.sub_le V 10)
  have hrbit9 := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-9) (Nat.sub_le V 9)
  have hdlo7 := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    7 (by omega)
  have hrlo7 := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    7 (by omega)
  have hCr8 := (positiveBoundaryAccepted% reverse_frame) C V 8
    history.admissible_C (by omega)
  have hCr9 := (positiveBoundaryAccepted% reverse_frame) C V 9
    history.admissible_C hwidth
  have hBr8 := (positiveBoundaryAccepted% reverse_frame) B V 8
    history.admissible_B (by omega)
  have hBr9 := (positiveBoundaryAccepted% reverse_frame) B V 9
    history.admissible_B hwidth
  have hDr9 := (positiveBoundaryAccepted% reverse_frame) D V 9
    history.admissible_D hwidth
  have hRr8 := (positiveBoundaryAccepted% reverse_frame) R V 8
    history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hCr8 hCr9 hBr8 hBr9 hDr9 hRr8
  have hB7 := (positiveBoundaryAccepted% nongrowing_emission) C V 7
    history.admissible_C (by omega) history.mode_C
  have hB8 := (positiveBoundaryAccepted% nongrowing_emission) C V 8
    history.admissible_C (by omega) history.mode_C
  have hB9 := (positiveBoundaryAccepted% nongrowing_emission) C V 9
    history.admissible_C hwidth history.mode_C
  have hD7 := (positiveBoundaryAccepted% nongrowing_emission) B V 7
    history.admissible_B (by omega) history.mode_B
  have hD8 := (positiveBoundaryAccepted% nongrowing_emission) B V 8
    history.admissible_B (by omega) history.mode_B
  have hD9 := (positiveBoundaryAccepted% nongrowing_emission) B V 9
    history.admissible_B hwidth history.mode_B
  have hR8 := (positiveBoundaryAccepted% nongrowing_emission) D V 8
    history.admissible_D (by omega) history.mode_D
  have hS8 := (positiveBoundaryAccepted% growing_emission) R V 8
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceAdd,Nat.reduceSub] at hB7 hB8 hB9 hD7 hD8 hD9 hR8 hS8
  rw [history.map_CB 7 (by omega)] at hB7
  rw [history.map_CB 8 (by omega)] at hB8
  rw [history.map_CB 9 hwidth] at hB9
  rw [history.map_BD 7 (by omega)] at hD7
  rw [history.map_BD 8 (by omega)] at hD8
  rw [history.map_BD 9 hwidth] at hD9
  rw [history.map_DR 8 (by omega)] at hR8
  rw [history.map_RS 8 (by omega)] at hS8
  have hcl8 : DecimalDigits.carry C 8=1 := by
    change (C 7+DecimalDigits.carry C 7)/10=1
    rw [hc7,hcl7]
  have hcl9 : DecimalDigits.carry C 9=1 := by
    change (C 8+DecimalDigits.carry C 8)/10=1
    rw [hc8,hcl8]
  have hcr8 : DecimalDigits.carry C (V-8)=1 := by
    rw [hc8] at hCr8
    unfold SevenColumn.carry at hCr8
    omega
  have hb7 : B 7=11 := by
    simpa only [hc7,hcl7,hcr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod]
      using hB7
  have hb8 : B 8=1+DecimalDigits.carry C (V-9) := by
    rw [hc8,hcl8] at hB8
    unfold SevenColumn.lowDigit at hB8
    omega
  have hbr8 : DecimalDigits.carry B (V-8)=0 := by
    rw [hb8] at hBr8
    unfold SevenColumn.carry at hBr8
    omega
  have hbl8 : DecimalDigits.carry B 8=1 := by
    change (B 7+DecimalDigits.carry B 7)/10=1
    rw [hb7,hbl7]
  have hbl9 : DecimalDigits.carry B 9=0 := by
    change (B 8+DecimalDigits.carry B 8)/10=0
    rw [hb8,hbl8]
    omega
  have hd7 : D 7=3 := by
    simpa only [hb7,hbl7,hbr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod]
      using hD7
  have hdl8 : DecimalDigits.carry D 8=0 := by
    change (D 7+DecimalDigits.carry D 7)/10=0
    rw [hd7]
    omega
  have hd8 : D 8=3+2*DecimalDigits.carry C (V-9)+
      DecimalDigits.carry B (V-9) := by
    rw [hb8,hbl8] at hD8
    unfold SevenColumn.lowDigit at hD8
    omega
  have hd8hi : D 8≤6 := by omega
  have hr8 : R 8=2*D 8+DecimalDigits.carry D (V-9) := by
    rw [hdl8] at hR8
    unfold SevenColumn.lowDigit at hR8
    omega
  have hrl8 : DecimalDigits.carry R 8=0 := by
    change (R 7+DecimalDigits.carry R 7)/10=0
    rw [hr7]
    omega
  have hcases := high_eighth_scalar
    (C 9) (DecimalDigits.carry C (V-10)) (DecimalDigits.carry B (V-10))
    (DecimalDigits.carry D (V-10)) (DecimalDigits.carry R (V-9))
    (DecimalDigits.carry C (V-9)) (B 9) (DecimalDigits.carry B (V-9))
    (D 8) (D 9) (DecimalDigits.carry D (V-9)) (R 8)
    (DecimalDigits.carry R (V-8)) (S 8) hc9lo hc9hi
    (by omega) (by omega) (by omega) (by omega) hCr9.symm
    (by simpa only [hcl9] using hB9) hBr9.symm hd8
    (by simpa only [hbl9] using hD9) hDr9.symm hr8 hRr8.symm
    (by simpa only [hrl8,hr7] using hS8)
  exact ⟨history,hs6,hs7,hcases⟩

theorem actual_ten_eighteen_high_eighth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=15) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum s W0 6=5 ∧ columnSum s W0 7=7 ∧
    (columnSum s W0 8=7 ∨ columnSum s W0 8=13 ∨
      columnSum s W0 8=14 ∨ columnSum s W0 8=15 ∨ columnSum s W0 8=16) := by
  have saved := history
  have prior := actual_ten_eighteen_original_next
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9
  have high : columnSum c V 8=10 ∧
      6≤columnSum c V 9 ∧ columnSum c V 9≤10 := by
    rcases prior.2.2 with hh | hl
    · exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
    · have hbad := hl.1
      omega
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
  have hc7' : columnSum terminal V 7=15 := by
    rw [hcolumns 7 (by omega)]
    exact hc7
  have hc8' : columnSum terminal V 8=10 := by
    rw [hcolumns 8 (by omega)]
    exact high.1
  have hc9lo : 6≤columnSum terminal V 9 := by
    rw [hcolumns 9 h9V]
    exact high.2.1
  have hc9hi : columnSum terminal V 9≤10 := by
    rw [hcolumns 9 h9V]
    exact high.2.2
  obtain ⟨_same,hs6,hs7,hcases⟩ := original_fifteen_ten_eighth V W0
    (columnSum terminal V) (columnSum bb V) (columnSum dd V)
    (columnSum rr V) (columnSum s W0) successors h9V hc6' hc7' hc8'
    hc9lo hc9hi hs5
  refine ⟨saved,hs6,hs7,?_⟩
  rcases hcases with ⟨_hu,hh⟩ | ⟨_hu,_hr,hs⟩
  · rcases hh with ⟨_hr,hs⟩ | ⟨_hr,hs⟩ | ⟨_hr,hs | hs⟩
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
  · exact Or.inl hs

#print axioms high_eighth_scalar
#print axioms original_fifteen_ten_eighth
#print axioms actual_ten_eighteen_high_eighth

end Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth
