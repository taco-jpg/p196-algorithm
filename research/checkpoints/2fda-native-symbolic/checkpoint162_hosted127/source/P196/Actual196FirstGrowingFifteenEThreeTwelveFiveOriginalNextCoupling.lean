import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
import P196.Actual196C2BOneOriginalTerminalNextColumn

/-!
Continue the SAME original successor frame from C6=C7=9, C8=12 and S5=7.
The supplied C9/C10 cases and the emitted-nine reverse ports stay explicit.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneOriginalTerminalNextColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nine_output_zero_lower_one
    (b : Nat) (hb : b<2)
    (h : 0=SevenColumn.lowDigit 9 b+SevenColumn.lowDigit 9 1) :
    b=1 := by
  unfold SevenColumn.lowDigit at h
  omega

private theorem fixed_original_seven_fields
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 8<V) (hc6 : C 6=9) (hc7 : C 7=9) (hs5 : S 5=7) :
    DecimalDigits.carry C 8=0 ∧ DecimalDigits.carry B 8=1 ∧
    DecimalDigits.carry D 8=1 ∧ DecimalDigits.carry R 8=0 ∧
    R 5=3 ∧ R 6=0 ∧ R 7=0 ∧ S 6=3 ∧ S 7=0 := by
  have h6V : 6<V := Nat.lt_trans (by decide : 6<8) hwidth
  have h7V : 7<V := Nat.lt_trans (by decide : 7<8) hwidth
  have h7W : 7<W := by
    have hw := history.width_RS
    omega
  obtain ⟨hcl8,hbl8,hb6,hb7,hbr68,hdr68,hcases⟩ :=
    (terminalNextPending% nine_nine_successor_eighth_fields)
      V W C B D R S history hwidth hc6 hc7
  have hbits : DecimalDigits.carry B (V-6)=0 ∧
      DecimalDigits.carry D (V-6)=1 ∧ R 5=3 := by
    rcases hcases with hseven | height
    · exact ⟨hseven.1,hseven.2.1,hseven.2.2.1⟩
    · have bad : (7:Nat)=8 := hs5.symm.trans height.2.2.2
      cases bad
  have hbr8 : DecimalDigits.carry B (V-8)=0 := hbr68.symm.trans hbits.1
  have hdr8 : DecimalDigits.carry D (V-8)=1 :=
    (hdr68 hbr8).symm.trans hbits.2.1
  have hnext := original_nine_terminal_next_cases V W C B D R S history hc6
  have hR6S6 : R 6=0 ∧ S 6=3 := by
    rcases hnext with hseven | height
    · exact ⟨hseven.2.2.1,hseven.2.2.2⟩
    · have bad : (7:Nat)=8 := hs5.symm.trans height.1
      cases bad
  have hbl7bit : DecimalDigits.carry B 7<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded B V
      history.admissible_B.2.2.1 7 (Nat.le_of_lt h7V))
  have hbl6bit : DecimalDigits.carry B 6<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded B V
      history.admissible_B.2.2.1 6 (Nat.le_of_lt h6V))
  have hb78 : DecimalDigits.carry B 8=DecimalDigits.carry B 7 := by
    change SevenColumn.carry (B 7) (DecimalDigits.carry B 7)=_
    rw [hb7,(eThreeEightAccepted% nine_column_carry) _ hbl7bit]
  have hbl7 : DecimalDigits.carry B 7=1 := hb78.symm.trans hbl8
  have hb67 : DecimalDigits.carry B 7=DecimalDigits.carry B 6 := by
    change SevenColumn.carry (B 6) (DecimalDigits.carry B 6)=_
    rw [hb6,(eThreeEightAccepted% nine_column_carry) _ hbl6bit]
  have hbl6 : DecimalDigits.carry B 6=1 := hb67.symm.trans hbl7
  have hBr7 := (positiveBoundaryAccepted% reverse_frame) B V 7
    history.admissible_B h7V
  simp only [Nat.reduceAdd] at hBr7
  have hbr7 : DecimalDigits.carry B (V-7)=0 := by
    simpa only [hb7,hbr8,SevenColumn.carry,Nat.add_zero,Nat.reduceDiv]
      using hBr7.symm
  have hD6 := (positiveBoundaryAccepted% nongrowing_emission) B V 6
    history.admissible_B h6V history.mode_B
  have hD7 := (positiveBoundaryAccepted% nongrowing_emission) B V 7
    history.admissible_B h7V history.mode_B
  simp only [Nat.reduceAdd] at hD6 hD7
  rw [history.map_BD 6 h6V] at hD6
  rw [history.map_BD 7 h7V] at hD7
  have hd6 : D 6=9 := by
    simpa only [hb6,hbl6,hbr7,SevenColumn.lowDigit,Nat.reduceAdd,
      Nat.add_zero,Nat.reduceMod] using hD6
  have hd7 : D 7=9 := by
    simpa only [hb7,hbl7,hbr8,SevenColumn.lowDigit,Nat.reduceAdd,
      Nat.add_zero,Nat.reduceMod] using hD7
  have hDr7 := (positiveBoundaryAccepted% reverse_frame) D V 7
    history.admissible_D h7V
  simp only [Nat.reduceAdd] at hDr7
  have hdr7 : DecimalDigits.carry D (V-7)=1 := by
    simpa only [hd7,hdr8,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]
      using hDr7.symm
  have hR6 := (positiveBoundaryAccepted% nongrowing_emission) D V 6
    history.admissible_D h6V history.mode_D
  simp only [Nat.reduceAdd] at hR6
  rw [history.map_DR 6 h6V,hd6,hdr7,hR6S6.1] at hR6
  have hdl6 : DecimalDigits.carry D 6=1 :=
    nine_output_zero_lower_one _ (Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 6
        (Nat.le_of_lt h6V))) hR6
  have hdl7 : DecimalDigits.carry D 7=1 := by
    change SevenColumn.carry (D 6) (DecimalDigits.carry D 6)=1
    rw [hd6,hdl6]
    all_goals decide +kernel
  have hdl8 : DecimalDigits.carry D 8=1 := by
    change SevenColumn.carry (D 7) (DecimalDigits.carry D 7)=1
    rw [hd7,hdl7]
    all_goals decide +kernel
  have hR7 := (positiveBoundaryAccepted% nongrowing_emission) D V 7
    history.admissible_D h7V history.mode_D
  simp only [Nat.reduceAdd] at hR7
  rw [history.map_DR 7 h7V] at hR7
  have hr7 : R 7=0 := by
    simpa only [hd7,hdl7,hdr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod]
      using hR7
  have hrl6bit : DecimalDigits.carry R 6<2 :=
    Nat.lt_succ_of_le (DecimalDigits.carry_bounded R V
      history.admissible_R.2.2.1 6 (Nat.le_of_lt h6V))
  have hrl7 : DecimalDigits.carry R 7=0 := by
    change SevenColumn.carry (R 6) (DecimalDigits.carry R 6)=0
    rw [hR6S6.1]
    exact (eThreeEightAccepted% small_column_carry) 0 _ (by decide) hrl6bit
  have hrl8 : DecimalDigits.carry R 8=0 := by
    change SevenColumn.carry (R 7) (DecimalDigits.carry R 7)=0
    rw [hr7,hrl7]
    all_goals decide +kernel
  have hRr7 := (positiveBoundaryAccepted% reverse_frame) R V 7
    history.admissible_R h7V
  simp only [Nat.reduceAdd] at hRr7
  rw [hr7] at hRr7
  have hrr7 : DecimalDigits.carry R (V-7)=0 :=
    hRr7.symm.trans ((eThreeEightAccepted% small_column_carry) 0 _ (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded R V
        history.admissible_R.2.2.1 (V-8) (Nat.sub_le V 8))))
  have hS7 := (positiveBoundaryAccepted% growing_emission) R V 7
    history.admissible_R h7V (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS7
  rw [history.map_RS 7 h7W] at hS7
  have hs7 : S 7=0 := by
    simpa only [hr7,hrl7,hR6S6.1,hrr7,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] using hS7
  exact ⟨hcl8,hbl8,hdl8,hrl8,hbits.2.2,hR6S6.1,hr7,hR6S6.2,hs7⟩

theorem five_original_successor_next
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 10<V) (hc6 : C 6=9) (hc7 : C 7=9)
    (hc8 : C 8=12) (hs5 : S 5=7)
    (hcases : (C 9=6 ∧ (C 10=11 ∨ C 10=12)) ∨
      (C 9=8 ∧ C 10=16) ∨ (C 9=9 ∧ C 10=9))
    (hnine : C 9=9 →
      DecimalDigits.carry C (V-9)=0 ∧
      DecimalDigits.carry C (V-10)=0 ∧
      DecimalDigits.carry C (V-11)=0) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 5=3 ∧ R 6=0 ∧ R 7=0 ∧ S 6=3 ∧ S 7=0 ∧
    FiveOriginalTailCases (C 9) (C 10) (R 8) (R 9) (S 8) (S 9) := by
  have h8V : 8<V := Nat.lt_trans (by decide : 8<10) hwidth
  have h9V : 9<V := Nat.lt_trans (by decide : 9<10) hwidth
  have hVW := history.width_RS
  have h8W : 8<W := by omega
  have h9W : 9<W := by omega
  obtain ⟨hcl8,hbl8,hdl8,hrl8,hr5,hr6,hr7,hs6,hs7⟩ :=
    fixed_original_seven_fields V W C B D R S history h8V hc6 hc7 hs5
  have hcl9 : DecimalDigits.carry C 9=1 := by
    change SevenColumn.carry (C 8) (DecimalDigits.carry C 8)=1
    rw [hc8,hcl8]
    all_goals decide +kernel
  have hcl10 : DecimalDigits.carry C 10=SevenColumn.carry (C 9) 1 := by
    change SevenColumn.carry (C 9) (DecimalDigits.carry C 9)=_
    rw [hcl9]
  have hbl9 : DecimalDigits.carry B 9=SevenColumn.carry (B 8) 1 := by
    change SevenColumn.carry (B 8) (DecimalDigits.carry B 8)=_
    rw [hbl8]
  have hbl10 : DecimalDigits.carry B 10=
      SevenColumn.carry (B 9) (SevenColumn.carry (B 8) 1) := by
    change SevenColumn.carry (B 9) (DecimalDigits.carry B 9)=_
    rw [hbl9]
  have hdl9 : DecimalDigits.carry D 9=SevenColumn.carry (D 8) 1 := by
    change SevenColumn.carry (D 8) (DecimalDigits.carry D 8)=_
    rw [hdl8]
  have hrl9 : DecimalDigits.carry R 9=SevenColumn.carry (R 8) 0 := by
    change SevenColumn.carry (R 8) (DecimalDigits.carry R 8)=_
    rw [hrl8]
  have hB8 := (positiveBoundaryAccepted% nongrowing_emission) C V 8
    history.admissible_C h8V history.mode_C
  simp only [Nat.reduceAdd] at hB8
  rw [history.map_CB 8 h8V] at hB8
  have hB9 := (positiveBoundaryAccepted% nongrowing_emission) C V 9
    history.admissible_C h9V history.mode_C
  simp only [Nat.reduceAdd] at hB9
  rw [history.map_CB 9 h9V] at hB9
  have hB10 := (positiveBoundaryAccepted% nongrowing_emission) C V 10
    history.admissible_C hwidth history.mode_C
  simp only [Nat.reduceAdd] at hB10
  rw [history.map_CB 10 hwidth] at hB10
  have hD8 := (positiveBoundaryAccepted% nongrowing_emission) B V 8
    history.admissible_B h8V history.mode_B
  simp only [Nat.reduceAdd] at hD8
  rw [history.map_BD 8 h8V] at hD8
  have hD9 := (positiveBoundaryAccepted% nongrowing_emission) B V 9
    history.admissible_B h9V history.mode_B
  simp only [Nat.reduceAdd] at hD9
  rw [history.map_BD 9 h9V] at hD9
  have hD10 := (positiveBoundaryAccepted% nongrowing_emission) B V 10
    history.admissible_B hwidth history.mode_B
  simp only [Nat.reduceAdd] at hD10
  rw [history.map_BD 10 hwidth] at hD10
  have hR8 := (positiveBoundaryAccepted% nongrowing_emission) D V 8
    history.admissible_D h8V history.mode_D
  simp only [Nat.reduceAdd] at hR8
  rw [history.map_DR 8 h8V] at hR8
  have hR9 := (positiveBoundaryAccepted% nongrowing_emission) D V 9
    history.admissible_D h9V history.mode_D
  simp only [Nat.reduceAdd] at hR9
  rw [history.map_DR 9 h9V] at hR9
  have hCr9 := (positiveBoundaryAccepted% reverse_frame) C V 9
    history.admissible_C h9V
  simp only [Nat.reduceAdd] at hCr9
  have hCr10 := (positiveBoundaryAccepted% reverse_frame) C V 10
    history.admissible_C hwidth
  simp only [Nat.reduceAdd] at hCr10
  have hBr9 := (positiveBoundaryAccepted% reverse_frame) B V 9
    history.admissible_B h9V
  simp only [Nat.reduceAdd] at hBr9
  have hBr10 := (positiveBoundaryAccepted% reverse_frame) B V 10
    history.admissible_B hwidth
  simp only [Nat.reduceAdd] at hBr10
  have hDr9 := (positiveBoundaryAccepted% reverse_frame) D V 9
    history.admissible_D h9V
  simp only [Nat.reduceAdd] at hDr9
  have hDr10 := (positiveBoundaryAccepted% reverse_frame) D V 10
    history.admissible_D hwidth
  simp only [Nat.reduceAdd] at hDr10
  have hRr8 := (positiveBoundaryAccepted% reverse_frame) R V 8
    history.admissible_R h8V
  simp only [Nat.reduceAdd] at hRr8
  have hRr9 := (positiveBoundaryAccepted% reverse_frame) R V 9
    history.admissible_R h9V
  simp only [Nat.reduceAdd] at hRr9
  have hS8 := (positiveBoundaryAccepted% growing_emission) R V 8
    history.admissible_R h8V (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS8
  rw [history.map_RS 8 h8W] at hS8
  have hS9 := (positiveBoundaryAccepted% growing_emission) R V 9
    history.admissible_R h9V (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS9
  rw [history.map_RS 9 h9W] at hS9
  rw [hc8,hcl8] at hB8
  rw [hcl9] at hB9
  rw [hcl10] at hB10
  rw [hbl8] at hD8
  rw [hbl9] at hD9
  rw [hbl10] at hD10
  rw [hdl8] at hR8
  rw [hdl9] at hR9
  rw [hrl8,hr7] at hS8
  rw [hrl9] at hS9
  have pairs := five_original_r_pairs (C 9) (C 10)
    (DecimalDigits.carry C (V-9)) (DecimalDigits.carry C (V-10))
    (DecimalDigits.carry C (V-11)) (B 8) (B 9) (B 10)
    (DecimalDigits.carry B (V-9)) (DecimalDigits.carry B (V-10))
    (DecimalDigits.carry B (V-11)) (D 8) (D 9) (D 10)
    (DecimalDigits.carry D (V-9)) (DecimalDigits.carry D (V-10))
    (DecimalDigits.carry D (V-11)) (R 8) (R 9) hcases hnine
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded C V
      history.admissible_C.2.2.1 (V-10) (Nat.sub_le V 10)))
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded C V
      history.admissible_C.2.2.1 (V-11) (Nat.sub_le V 11)))
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded B V
      history.admissible_B.2.2.1 (V-11) (Nat.sub_le V 11)))
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded D V
      history.admissible_D.2.2.1 (V-11) (Nat.sub_le V 11)))
    hCr9 hCr10 hB8 hB9 hB10 hBr9 hBr10 hD8 hD9 hD10
    hDr9 hDr10 hR8 hR9
  have outputs := five_original_tail_outputs (C 9) (C 10) (R 8) (R 9)
    (DecimalDigits.carry R (V-8)) (DecimalDigits.carry R (V-9))
    (DecimalDigits.carry R (V-10)) (S 8) (S 9)
    (Nat.lt_succ_of_le (DecimalDigits.carry_bounded R V
      history.admissible_R.2.2.1 (V-10) (Nat.sub_le V 10)))
    pairs hRr8 hRr9 hS8 hS9
  exact ⟨history,hr5,hr6,hr7,hs6,hs7,outputs⟩

#print axioms five_original_successor_next
end Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling
