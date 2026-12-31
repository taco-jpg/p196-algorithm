import Lean
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196C2BOneJZeroFirstGrowingPositivePorts
import P196.Actual196C2BOneJZeroPositiveBoundaryScalar

/-!
A SAME-word boundary contradiction for the selected positive I16/I7=9 frame.
The full positive frame is retained. The later C-to-B-to-D-to-R-to-S history
is an explicit additional input, on the very same C, rather than an inferred
original first-hit supplier. The macro references three exact accepted
NinePort helper declarations without copying their proofs.
-/
namespace Actual196C2BOneJZeroPositiveBoundaryCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveBoundaryScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "positiveBoundaryAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

private theorem carry_nine_identity (r : Nat) (hr : r≤1) :
    SevenColumn.carry 9 r=r := by
  unfold SevenColumn.carry
  omega

theorem first_growing_positive_terminal_cases
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (input : FirstGrowingPositivePortFrame L N M V v I H G F E A P C) :
    (C 6=9 ∧ (C 7=10 ∨ C 7=11)) ∨ C 6=10 := by
  have h := input.previous
  have hL := h.width
  have hLN := h.width_EA
  have hNM := h.width_AP
  have hMV := h.width_PC
  have he5 : E 5=16 := by
    simpa only [input.selected_zero,Nat.add_zero] using h.previous_E
  have ha5 : A 5=6 := by
    simpa only [input.selected_zero,Nat.add_zero] using h.previous_A
  have hp5 : P 5=11 := by
    simpa only [input.selected_zero,Nat.add_zero] using h.previous_P
  have hfPorts : DecimalDigits.carry F (L-8)=DecimalDigits.carry F (L-7) := by
    have hr := (positiveBoundaryAccepted% reverse_frame) F L 7 h.admissible_F (by omega)
    simp only [Nat.reduceAdd,input.f_seven] at hr
    have hb := DecimalDigits.carry_bounded F L h.admissible_F.2.2.1
      (L-8) (Nat.sub_le L 8)
    rw [carry_nine_identity _ hb] at hr
    exact hr
  have hE6 := (positiveBoundaryAccepted% nongrowing_emission)
    F L 6 h.admissible_F (by omega) h.mode_F
  simp only [Nat.reduceAdd] at hE6
  rw [h.map_FE 6 (by omega),input.f_six,h.low_F_six] at hE6
  have hEr6 := (positiveBoundaryAccepted% reverse_frame) E L 6 h.admissible_E (by omega)
  have hAr6 := (positiveBoundaryAccepted% reverse_frame) A N 6 h.admissible_A (by omega)
  have hPr6 := (positiveBoundaryAccepted% reverse_frame) P M 6 h.admissible_P (by omega)
  simp only [Nat.reduceAdd] at hEr6 hAr6 hPr6
  have hA6 := (positiveBoundaryAccepted% growing_emission)
    E L 6 h.admissible_E (by omega) (by decide) h.mode_E
  simp only [Nat.reduceSub] at hA6
  rw [h.map_EA 6 (by omega),h.low_E_six,he5] at hA6
  have hP6 := (positiveBoundaryAccepted% growing_emission)
    A N 6 h.admissible_A (by omega) (by decide) h.mode_A
  simp only [Nat.reduceSub] at hP6
  rw [h.map_AP 6 (by omega),h.low_A_six,ha5] at hP6
  have hC6 := (positiveBoundaryAccepted% growing_emission)
    P M 6 h.admissible_P (by omega) (by decide) h.mode_P
  simp only [Nat.reduceSub] at hC6
  rw [h.map_PC 6 (by omega),h.low_P_six,hp5] at hC6
  have hE7 := (positiveBoundaryAccepted% nongrowing_emission)
    F L 7 h.admissible_F (by omega) h.mode_F
  simp only [Nat.reduceAdd] at hE7
  rw [h.map_FE 7 (by omega),input.f_seven,input.low_F_seven,hfPorts] at hE7
  have heLow7 : DecimalDigits.carry E 7=SevenColumn.carry (E 6) 1 := by
    change (E 6+DecimalDigits.carry E 6)/10=(E 6+1)/10
    rw [h.low_E_six]
  have haLow7 : DecimalDigits.carry A 7=SevenColumn.carry (A 6) 0 := by
    change (A 6+DecimalDigits.carry A 6)/10=(A 6+0)/10
    rw [h.low_A_six]
  have hpLow7 : DecimalDigits.carry P 7=SevenColumn.carry (P 6) 1 := by
    change (P 6+DecimalDigits.carry P 6)/10=(P 6+1)/10
    rw [h.low_P_six]
  have hA7 := (positiveBoundaryAccepted% growing_emission)
    E L 7 h.admissible_E (by omega) (by decide) h.mode_E
  simp only [Nat.reduceSub] at hA7
  rw [h.map_EA 7 (by omega),heLow7] at hA7
  have hAr7 := (positiveBoundaryAccepted% reverse_frame) A N 7 h.admissible_A (by omega)
  simp only [Nat.reduceAdd] at hAr7
  have hP7 := (positiveBoundaryAccepted% growing_emission)
    A N 7 h.admissible_A (by omega) (by decide) h.mode_A
  simp only [Nat.reduceSub] at hP7
  rw [h.map_AP 7 (by omega),haLow7] at hP7
  have hPr7 := (positiveBoundaryAccepted% reverse_frame) P M 7 h.admissible_P (by omega)
  simp only [Nat.reduceAdd] at hPr7
  have hC7 := (positiveBoundaryAccepted% growing_emission)
    P M 7 h.admissible_P (by omega) (by decide) h.mode_P
  simp only [Nat.reduceSub] at hC7
  rw [h.map_PC 7 (by omega),hpLow7] at hC7
  exact positive_terminal_seventh_cases
    (DecimalDigits.carry F (L-7)) (E 6) (A 6) (P 6) (C 6)
    (E 7) (A 7) (P 7) (C 7)
    (DecimalDigits.carry E (L-6)) (DecimalDigits.carry A (N-6))
    (DecimalDigits.carry P (M-6)) (DecimalDigits.carry E (L-7))
    (DecimalDigits.carry A (N-7)) (DecimalDigits.carry P (M-7))
    (DecimalDigits.carry A (N-8)) (DecimalDigits.carry P (M-8))
    (DecimalDigits.carry_bounded F L h.admissible_F.2.2.1 _ (Nat.sub_le L 7))
    (DecimalDigits.carry_bounded E L h.admissible_E.2.2.1 _ (Nat.sub_le L 7))
    (DecimalDigits.carry_bounded A N h.admissible_A.2.2.1 _ (Nat.sub_le N 7))
    (DecimalDigits.carry_bounded P M h.admissible_P.2.2.1 _ (Nat.sub_le M 7))
    (DecimalDigits.carry_bounded A N h.admissible_A.2.2.1 _ (Nat.sub_le N 8))
    (DecimalDigits.carry_bounded P M h.admissible_P.2.2.1 _ (Nat.sub_le M 8))
    hE6 hEr6 hA6 hAr6 hP6 hPr6 hC6 hE7 hA7 hAr7 hP7 hPr7 hC7

structure OriginalJZeroSuccessorFrame
    (V W : Nat) (C B D R S : Nat → Nat) : Prop where
  width : 8≤V
  width_RS : V+1=W
  admissible_C : Admissible V C
  admissible_B : Admissible V B
  admissible_D : Admissible V D
  admissible_R : Admissible V R
  admissible_S : Admissible W S
  mode_C : DecimalDigits.carry C V=0
  mode_B : DecimalDigits.carry B V=0
  mode_D : DecimalDigits.carry D V=0
  mode_R : DecimalDigits.carry R V=1
  map_CB : ∀ i, i<V → nextColumns C V i=B i
  map_BD : ∀ i, i<V → nextColumns B V i=D i
  map_DR : ∀ i, i<V → nextColumns D V i=R i
  map_RS : ∀ i, i<W → nextColumns R V i=S i
  prefix_C : wordPrefix C 6=[1,4,7,4,5,7]
  prefix_B : wordPrefix B 5=[2,8,14,8,10]
  prefix_D : wordPrefix D 5=[4,17,8,18,1]
  prefix_R : wordPrefix R 5=[9,14,18,16,4]
  back_C_six : DecimalDigits.carry C (V-6)=1
  terminal_sixth : S 5=7 ∨ S 5=8

theorem positive_terminal_successor_contradiction
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hc : (C 6=9 ∧ (C 7=10 ∨ C 7=11)) ∨ C 6=10) : False := by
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
  have hbLow7 : DecimalDigits.carry B 7=SevenColumn.carry (B 6) 1 := by
    change (B 6+DecimalDigits.carry B 6)/10=(B 6+1)/10
    rw [hbLow6]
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
  have hD7 := (positiveBoundaryAccepted% nongrowing_emission)
    B V 7 history.admissible_B (by omega) history.mode_B
  simp only [Nat.reduceAdd] at hD7
  rw [history.map_BD 7 (by omega),hbLow7] at hD7
  have hDr6 := (positiveBoundaryAccepted% reverse_frame) D V 6 history.admissible_D (by omega)
  have hDr7 := (positiveBoundaryAccepted% reverse_frame) D V 7 history.admissible_D (by omega)
  simp only [Nat.reduceAdd] at hDr6 hDr7
  have hR5 := (positiveBoundaryAccepted% nongrowing_emission)
    D V 5 history.admissible_D (by omega) history.mode_D
  simp only [Nat.reduceAdd] at hR5
  rw [history.map_DR 5 (by omega),hdLow5] at hR5
  have hRr5 := (positiveBoundaryAccepted% reverse_frame) R V 5 history.admissible_R (by omega)
  simp only [Nat.reduceAdd] at hRr5
  have hS5 := (positiveBoundaryAccepted% growing_emission)
    R V 5 history.admissible_R (by omega) (by decide) history.mode_R
  simp only [Nat.reduceSub] at hS5
  rw [history.map_RS 5 (by omega),hrLow5,hr4] at hS5
  have hs6 := original_jzero_successor_sixth
    (C 6) (C 7) (B 6) (B 7) (D 5) (D 6) (D 7) (R 5) (S 5)
    (DecimalDigits.carry C (V-7)) (DecimalDigits.carry C (V-8))
    (DecimalDigits.carry B (V-6)) (DecimalDigits.carry B (V-7))
    (DecimalDigits.carry B (V-8)) (DecimalDigits.carry D (V-6))
    (DecimalDigits.carry D (V-7)) (DecimalDigits.carry D (V-8))
    (DecimalDigits.carry R (V-5)) (DecimalDigits.carry R (V-6))
    hc
    (DecimalDigits.carry_bounded C V history.admissible_C.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded C V history.admissible_C.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded B V history.admissible_B.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded B V history.admissible_B.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 _ (Nat.sub_le V 7))
    (DecimalDigits.carry_bounded D V history.admissible_D.2.2.1 _ (Nat.sub_le V 8))
    (DecimalDigits.carry_bounded R V history.admissible_R.2.2.1 _ (Nat.sub_le V 6))
    hCr6 hB6 hB7 hBr6 hBr7 hD5 hD6 hD7 hDr6 hDr7 hR5 hRr5 hS5
  rcases history.terminal_sixth with hs | hs <;> omega

theorem first_growing_positive_same_successor_impossible
    (L N M V W v : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (positive : FirstGrowingPositivePortFrame L N M V v I H G F E A P C)
    (successors : OriginalJZeroSuccessorFrame V W C B D R S) : False :=
  positive_terminal_successor_contradiction V W C B D R S successors
    (first_growing_positive_terminal_cases L N M V v I H G F E A P C positive)

#print axioms first_growing_positive_terminal_cases
#print axioms positive_terminal_successor_contradiction
#print axioms first_growing_positive_same_successor_impossible

end Actual196C2BOneJZeroPositiveBoundaryCoupling
