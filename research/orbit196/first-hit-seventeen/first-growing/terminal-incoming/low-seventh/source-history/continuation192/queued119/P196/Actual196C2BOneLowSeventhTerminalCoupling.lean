import P196.Actual196C2BOneJZeroPositiveBoundaryCoupling
import P196.Actual196C2BOneLowSeventhTerminalScalar

/-!
Attach the new low-seventh correlation to the complete original
successor frame. The accepted emission/reverse-frame helpers and
unchanged prefix-to-port extraction are reused. No original map,
carry, width or terminal alternative is removed.
-/
namespace Actual196C2BOneLowSeventhTerminalCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneLowSeventhTerminalScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem original_low_seventh_terminal_fields
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc6 : C 6=9) (hc7 : C 7=12 ∨ C 7=13) :
    R 5=3 ∧ R 6=0 ∧ S 5=7 := by
  have hV := history.width
  have hVW := history.width_RS
  have hc0 : C 0=1 := by
    have hp := congrArg (fun s : List Nat => s.getD 0 0) history.prefix_C
    change C 0=1 at hp
    exact hp
  have hc1 : C 1=4 := by
    have hp := congrArg (fun s : List Nat => s.getD 1 0) history.prefix_C
    change C 1=4 at hp
    exact hp
  have hc2 : C 2=7 := by
    have hp := congrArg (fun s : List Nat => s.getD 2 0) history.prefix_C
    change C 2=7 at hp
    exact hp
  have hc3 : C 3=4 := by
    have hp := congrArg (fun s : List Nat => s.getD 3 0) history.prefix_C
    change C 3=4 at hp
    exact hp
  have hc4 : C 4=5 := by
    have hp := congrArg (fun s : List Nat => s.getD 4 0) history.prefix_C
    change C 4=5 at hp
    exact hp
  have hc5 : C 5=7 := by
    have hp := congrArg (fun s : List Nat => s.getD 5 0) history.prefix_C
    change C 5=7 at hp
    exact hp
  have hb0 : B 0=2 := by
    have hp := congrArg (fun s : List Nat => s.getD 0 0) history.prefix_B
    change B 0=2 at hp
    exact hp
  have hb1 : B 1=8 := by
    have hp := congrArg (fun s : List Nat => s.getD 1 0) history.prefix_B
    change B 1=8 at hp
    exact hp
  have hb2 : B 2=14 := by
    have hp := congrArg (fun s : List Nat => s.getD 2 0) history.prefix_B
    change B 2=14 at hp
    exact hp
  have hb3 : B 3=8 := by
    have hp := congrArg (fun s : List Nat => s.getD 3 0) history.prefix_B
    change B 3=8 at hp
    exact hp
  have hb4 : B 4=10 := by
    have hp := congrArg (fun s : List Nat => s.getD 4 0) history.prefix_B
    change B 4=10 at hp
    exact hp
  have hd0 : D 0=4 := by
    have hp := congrArg (fun s : List Nat => s.getD 0 0) history.prefix_D
    change D 0=4 at hp
    exact hp
  have hd1 : D 1=17 := by
    have hp := congrArg (fun s : List Nat => s.getD 1 0) history.prefix_D
    change D 1=17 at hp
    exact hp
  have hd2 : D 2=8 := by
    have hp := congrArg (fun s : List Nat => s.getD 2 0) history.prefix_D
    change D 2=8 at hp
    exact hp
  have hd3 : D 3=18 := by
    have hp := congrArg (fun s : List Nat => s.getD 3 0) history.prefix_D
    change D 3=18 at hp
    exact hp
  have hd4 : D 4=1 := by
    have hp := congrArg (fun s : List Nat => s.getD 4 0) history.prefix_D
    change D 4=1 at hp
    exact hp
  have hr0 : R 0=9 := by
    have hp := congrArg (fun s : List Nat => s.getD 0 0) history.prefix_R
    change R 0=9 at hp
    exact hp
  have hr1 : R 1=14 := by
    have hp := congrArg (fun s : List Nat => s.getD 1 0) history.prefix_R
    change R 1=14 at hp
    exact hp
  have hr2 : R 2=18 := by
    have hp := congrArg (fun s : List Nat => s.getD 2 0) history.prefix_R
    change R 2=18 at hp
    exact hp
  have hr3 : R 3=16 := by
    have hp := congrArg (fun s : List Nat => s.getD 3 0) history.prefix_R
    change R 3=16 at hp
    exact hp
  have hr4 : R 4=4 := by
    have hp := congrArg (fun s : List Nat => s.getD 4 0) history.prefix_R
    change R 4=4 at hp
    exact hp
  have hcLow5 : DecimalDigits.carry C 5=0 := by
    simp only [DecimalDigits.carry,hc0,hc1,hc2,hc3,hc4,Nat.reduceAdd,Nat.reduceDiv]
  have hcLow6 : DecimalDigits.carry C 6=0 := by
    change (C 5+DecimalDigits.carry C 5)/10=0
    rw [hc5,hcLow5]
  have hbLow5 : DecimalDigits.carry B 5=1 := by
    simp only [DecimalDigits.carry,hb0,hb1,hb2,hb3,hb4,Nat.reduceAdd,Nat.reduceDiv]
  have hdLow5 : DecimalDigits.carry D 5=0 := by
    simp only [DecimalDigits.carry,hd0,hd1,hd2,hd3,hd4,Nat.reduceAdd,Nat.reduceDiv]
  have hrLow5 : DecimalDigits.carry R 5=0 := by
    simp only [DecimalDigits.carry,hr0,hr1,hr2,hr3,hr4,Nat.reduceAdd,Nat.reduceDiv]
  have hb5 : B 5=15 := by
    have he := (positiveBoundaryAccepted% nongrowing_emission)
      C V 5 history.admissible_C (by omega) history.mode_C
    simp only [Nat.reduceAdd] at he
    rw [history.map_CB 5 (by omega),hc5,hcLow5,history.back_C_six] at he
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
  have hbLow6 : DecimalDigits.carry B 6=1 := by
    change (B 5+DecimalDigits.carry B 5)/10=1
    rw [hb5,hbLow5]
  have hcLow7 : DecimalDigits.carry C 7=SevenColumn.carry (C 6) 0 := by
    change (C 6+DecimalDigits.carry C 6)/10=(C 6+0)/10
    rw [hcLow6]
  have hCr6 := (positiveBoundaryAccepted% reverse_frame) C V 6 history.admissible_C (by omega)
  simp only [Nat.reduceAdd,history.back_C_six] at hCr6
  have hB6 := (positiveBoundaryAccepted% nongrowing_emission)
    C V 6 history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB6
  rw [history.map_CB 6 (by omega),hcLow6] at hB6
  have hB7 := (positiveBoundaryAccepted% nongrowing_emission)
    C V 7 history.admissible_C (by omega) history.mode_C
  simp only [Nat.reduceAdd] at hB7
  rw [history.map_CB 7 (by omega),hcLow7] at hB7
  have hBr6 := (positiveBoundaryAccepted% reverse_frame) B V 6 history.admissible_B (by omega)
  have hBr7 := (positiveBoundaryAccepted% reverse_frame) B V 7 history.admissible_B (by omega)
  simp only [Nat.reduceAdd] at hBr6 hBr7
  have hD5 := (positiveBoundaryAccepted% nongrowing_emission)
    B V 5 history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD5
  rw [history.map_BD 5 (by omega),hb5,hbLow5] at hD5
  have hD6 := (positiveBoundaryAccepted% nongrowing_emission)
    B V 6 history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD6
  rw [history.map_BD 6 (by omega),hbLow6] at hD6
  have hDr6 := (positiveBoundaryAccepted% reverse_frame) D V 6 history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr6
  have hR5 := (positiveBoundaryAccepted% nongrowing_emission)
    D V 5 history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR5
  rw [history.map_DR 5 (by omega),hdLow5] at hR5
  have hdLow6 : DecimalDigits.carry D 6=SevenColumn.carry (D 5) 0 := by
    change (D 5+DecimalDigits.carry D 5)/10=(D 5+0)/10
    rw [hdLow5]
  have hR6 := (positiveBoundaryAccepted% nongrowing_emission)
    D V 6 history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR6
  rw [history.map_DR 6 (by omega),hdLow6] at hR6
  have hRr5 := (positiveBoundaryAccepted% reverse_frame) R V 5 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr5
  have hS5 := (positiveBoundaryAccepted% growing_emission)
    R V 5 history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS5
  rw [history.map_RS 5 (by omega),hrLow5,hr4] at hS5
  have result := nine_low_seventh_terminal_fields
    (C 7) (B 6) (B 7) (D 5) (D 6) (R 5) (R 6) (S 5)
    (DecimalDigits.carry C (V-7)) (DecimalDigits.carry C (V-8))
    (DecimalDigits.carry B (V-6)) (DecimalDigits.carry B (V-7))
    (DecimalDigits.carry B (V-8)) (DecimalDigits.carry D (V-6))
    (DecimalDigits.carry D (V-7)) (DecimalDigits.carry R (V-5))
    (DecimalDigits.carry R (V-6))
    hc7
    (DecimalDigits.carry_bounded C V history.admissible_C.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded C V history.admissible_C.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded B V history.admissible_B.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 _ (Nat.sub_le V 6))
    (by simpa only [hc6] using hCr6)
    (by simpa only [hc6] using hB6)
    (by simpa only [hc6,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hB7)
    hBr6 hBr7 hD5 hD6 hDr6 hR5 hR6 hRr5 hS5 history.terminal_sixth
  exact ⟨result.1,result.2.1,result.2.2.1⟩

#print axioms original_low_seventh_terminal_fields
end Actual196C2BOneLowSeventhTerminalCoupling
