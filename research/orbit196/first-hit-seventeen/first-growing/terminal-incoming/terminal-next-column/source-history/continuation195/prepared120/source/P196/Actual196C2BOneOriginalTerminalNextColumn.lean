import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
import P196.Actual196C2BOneSameCOriginalSuccessor

/-!
The SAME original successor frame with C6=9 restricts its next terminal
column to the three pairs (S5,S6)=(7,3),(8,5),(8,6).
No C7 restriction is imposed. Fixed-prefix normalization and the earlier
fifth cases are reused; only the next-column projection is new.
-/
namespace Actual196C2BOneOriginalTerminalNextColumn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneEarlierFifthSuccessorScalar
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "terminalNextPending%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightSuccessor
    (`Actual196FirstGrowingFifteenEThreeEightSuccessor ++ n.getId)))

private theorem next_column_projection
    (d5 d6 r5 r6 s5 s6 rb6 rb7 rd6 rd7 rr6 rr7 : Nat)
    (hb7 : rb7≤1) (hd7 : rd7≤1) (hr7 : rr7≤1)
    (hcases : (rb6=0 ∧ rd6=1 ∧ r5=3 ∧ s5=7) ∨
      (rb6=1 ∧ rd6=0 ∧ r5=4 ∧ s5=8))
    (hD5 : d5=SevenColumn.lowDigit 15 1+SevenColumn.lowDigit 15 rb6)
    (hBr6 : SevenColumn.carry 9 rb7=rb6)
    (hD6 : d6=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 rb7)
    (hDr6 : SevenColumn.carry d6 rd7=rd6)
    (hR6 : r6=SevenColumn.lowDigit d6 (SevenColumn.carry d5 0)+
      SevenColumn.lowDigit d6 rd7)
    (hRr6 : SevenColumn.carry r6 rr7=rr6)
    (hS6 : s6=SevenColumn.lowDigit r6 (SevenColumn.carry r5 0)+
      SevenColumn.lowDigit r5 rr6) :
    (s5=7 ∧ r5=3 ∧ r6=0 ∧ s6=3) ∨
    (s5=8 ∧ r5=4 ∧ ((r6=1 ∧ s6=5) ∨ (r6=2 ∧ s6=6))) := by
  have hbCases : rb7=0 ∨ rb7=1 := by omega
  have hdCases : rd7=0 ∨ rd7=1 := by omega
  have hrCases : rr7=0 ∨ rr7=1 := by omega
  rcases hcases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases hbCases with rfl | rfl <;>
    rcases hdCases with rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    simp_all [SevenColumn.lowDigit,SevenColumn.carry] <;> omega

theorem original_nine_terminal_next_cases
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) :
    (S 5=7 ∧ R 5=3 ∧ R 6=0 ∧ S 6=3) ∨
    (S 5=8 ∧ R 5=4 ∧ ((R 6=1 ∧ S 6=5) ∨ (R 6=2 ∧ S 6=6))) := by
  have hV := history.width
  have hVW := history.width_RS
  obtain ⟨hc5,hcl5,hcl6,hbl5,hdl5,hrl5,hr4⟩ :=
    (terminalNextPending% fixed_prefix_lower_carries) V W C B D R S history
  have hCbit7 := DecimalDigits.carry_bounded C V history.admissible_C.2.2.1
    (V-7) (Nat.sub_le V 7)
  have hCr6 := (positiveBoundaryAccepted% reverse_frame) C V 6 history.admissible_C (by omega)
  simp only [Nat.reduceAdd] at hCr6
  rw [hc6,history.back_C_six] at hCr6
  have hCback7 : DecimalDigits.carry C (V-7)=1 := by
    unfold SevenColumn.carry at hCr6
    omega
  have hB5 := (positiveBoundaryAccepted% nongrowing_emission) C V 5
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB5
  rw [history.map_CB 5 (by omega),hc5,hcl5,history.back_C_six] at hB5
  have hb5 : B 5=15 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB5
  have hB6 := (positiveBoundaryAccepted% nongrowing_emission) C V 6
    history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB6
  rw [history.map_CB 6 (by omega),hc6,hcl6,hCback7] at hB6
  have hb6 : B 6=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hB6
  have hbl6 : DecimalDigits.carry B 6=1 := by
    change (B 5+DecimalDigits.carry B 5)/10=1
    rw [hb5,hbl5]
  have hD5 := (positiveBoundaryAccepted% nongrowing_emission) B V 5
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD5
  rw [history.map_BD 5 (by omega),hb5,hbl5] at hD5
  have hD6 := (positiveBoundaryAccepted% nongrowing_emission) B V 6
    history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD6
  rw [history.map_BD 6 (by omega),hb6,hbl6] at hD6
  have hR5 := (positiveBoundaryAccepted% nongrowing_emission) D V 5
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR5
  rw [history.map_DR 5 (by omega),hdl5] at hR5
  have hRr5 := (positiveBoundaryAccepted% reverse_frame) R V 5 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr5
  have hS5 := (positiveBoundaryAccepted% growing_emission) R V 5
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS5
  rw [history.map_RS 5 (by omega),hrl5,hr4] at hS5
  have hb6bit := DecimalDigits.carry_bounded B V history.admissible_B.2.2.1
    (V-6) (Nat.sub_le V 6)
  have hd6bit := DecimalDigits.carry_bounded D V history.admissible_D.2.2.1
    (V-6) (Nat.sub_le V 6)
  have hr6bit := DecimalDigits.carry_bounded R V history.admissible_R.2.2.1
    (V-6) (Nat.sub_le V 6)
  have hDback := (terminalNextPending% fifth_output_reverse_one)
    (DecimalDigits.carry B (V-6)) (D 5) (DecimalDigits.carry D (V-6))
    (by omega) (by omega) hD5
  obtain ⟨_hCback,_hRback,hcases⟩ := earlier_fifth_successor_cases
    1 (DecimalDigits.carry B (V-6)) (DecimalDigits.carry D (V-6))
    (DecimalDigits.carry R (V-6)) (B 5) (D 5) (R 5)
    (DecimalDigits.carry R (V-5)) (S 5)
    (by decide) (by omega) (by omega) (by omega) hB5
    (by simpa only [hb5] using hD5)
    hDback hR5 hRr5 hS5 history.terminal_sixth
  have hBr6 := (positiveBoundaryAccepted% reverse_frame) B V 6 history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr6
  rw [hb6] at hBr6
  have hDr6 := (positiveBoundaryAccepted% reverse_frame) D V 6 history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr6
  have hdl6 : DecimalDigits.carry D 6=SevenColumn.carry (D 5) 0 := by
    change (D 5+DecimalDigits.carry D 5)/10=(D 5+0)/10
    rw [hdl5]
  have hR6 := (positiveBoundaryAccepted% nongrowing_emission) D V 6
    history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR6
  rw [history.map_DR 6 (by omega),hdl6] at hR6
  have hRr6 := (positiveBoundaryAccepted% reverse_frame) R V 6 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr6
  have hrl6 : DecimalDigits.carry R 6=SevenColumn.carry (R 5) 0 := by
    change (R 5+DecimalDigits.carry R 5)/10=(R 5+0)/10
    rw [hrl5]
  have hS6 := (positiveBoundaryAccepted% growing_emission) R V 6
    history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS6
  rw [history.map_RS 6 (by omega),hrl6] at hS6
  exact next_column_projection (D 5) (D 6) (R 5) (R 6) (S 5) (S 6)
    (DecimalDigits.carry B (V-6)) (DecimalDigits.carry B (V-7))
    (DecimalDigits.carry D (V-6)) (DecimalDigits.carry D (V-7))
    (DecimalDigits.carry R (V-6)) (DecimalDigits.carry R (V-7))
    (DecimalDigits.carry_bounded B V history.admissible_B.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 _ (Nat.sub_le V 7))
    hcases hD5 hBr6 hD6 hDr6 hR6 hRr6 hS6

theorem actual_nine_terminal_next_cases
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    (columnSum s W 5=7 ∧ columnSum s W 6=3) ∨
    (columnSum s W 5=8 ∧ (columnSum s W 6=5 ∨ columnSum s W 6=6)) := by
  obtain ⟨_hKV,_hSactual,terminal,b,d,r,_hCactual,_hBactual,_hDactual,
    _hRactual,hcolumns,history⟩ :=
      original_fifth_same_c_successor_frame
        t L N M V K W v e a p c s actual original hv
  have hV := history.width
  have hterminal6 : columnSum terminal V 6=9 := by
    rw [hcolumns 6 (by omega)]
    exact hc6
  have result := original_nine_terminal_next_cases V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) history hterminal6
  rcases result with hseven | height
  · exact Or.inl ⟨hseven.1,hseven.2.2.2⟩
  · refine Or.inr ⟨height.1,?_⟩
    rcases height.2.2 with hfive | hsix
    · exact Or.inl hfive.2
    · exact Or.inr hsix.2

#print axioms original_nine_terminal_next_cases
#print axioms actual_nine_terminal_next_cases

end Actual196C2BOneOriginalTerminalNextColumn
