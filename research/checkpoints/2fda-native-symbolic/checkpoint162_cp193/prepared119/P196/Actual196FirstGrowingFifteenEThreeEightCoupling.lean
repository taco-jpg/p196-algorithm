import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightScalar
import P196.Actual196FirstGrowingFifteenEThreeSevenCoupling

/-!
Selected I7=11/I8=8 fields for the complete SAME E3 history.
All inherited private records are read through their exact generated projections.
-/
namespace Actual196FirstGrowingFifteenEThreeEightCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem eighth_indices (K S L N M V : Nat)
    (hK : 8≤K) (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    8<L ∧ 8<N ∧ 8<M ∧ 8<V := by omega

structure FifteenEThreeEightFrame
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat) : Prop where
  previous : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
    a b c d e f g h
  selected_seventh : I 7=11
  selected_eighth : I 8=8
  width_eighth : 8<V
  h_reverse_eight : DecimalDigits.carry H (L-8)=1
  g_reverse_eight : DecimalDigits.carry G (L-8)=1
  f_reverse_eight : DecimalDigits.carry F (L-8)=1
  e_seven : E 7=16
  a_seven : A 7=10
  p_seven : P 7=2
  c_six : C 6=9
  c_seven : C 7=9
  c_reverse_eight : DecimalDigits.carry C (V-8)=1
  f_eight_upper : F 8≤15
  e_eight_upper : E 8≤12
  a_eight_lower : 6≤A 8
  a_eight_upper : A 8≤15
  p_eight_upper : P 8≤9
  c_eight_lower : 9≤C 8
  c_eight_upper : C 8≤12

theorem fifteen_e_three_eight_fields
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (hI7 : I 7=11) (hI8 : I 8=8) :
    FifteenEThreeEightFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h := by
  have base := hp.previous_remaining.previous.previous.1
  have sixth := hp.previous_remaining.previous.sixth
  have incoming := hp.previous_incoming
  obtain ⟨h8L,h8N,h8M,h8V⟩ := eighth_indices K S L N M V
    incoming.source_width incoming.width_qj incoming.width_ji
    base.width_EA base.width_AP base.width_PC
  have hir8 : DecimalDigits.carry I (L-8)=0 := by
    rcases hp.target_reverse_cases with hc | hc
    · have hbad : 11=10 := hI7.symm.trans hc.1
      cases hbad
    · exact hc.2
  have em7 := (eThreeSevenPorts% e_three_seventh_emissions)
    L N M V v I H G F E A P C hp.previous_remaining hp.original_three
  have sf6 := (eThreeSevenPorts% e_three_sixth_fields)
    L N M V v I H G F E A P C hp.previous_remaining hp.original_three
  have hIH7 := (eThreeSevenPorts% EThreeSeventhEmissions.ih) em7
  have hH7 : H 7=3 := by
    simpa only [hI7,hir8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH7
  have hIl8 : DecimalDigits.carry I 8=1 := by
    change SevenColumn.carry (I 7) (DecimalDigits.carry I 7)=1
    rw [hI7,sixth.i_lower_seven]
    decide +kernel
  have hHl8 : DecimalDigits.carry H 8=0 := by
    change SevenColumn.carry (H 7) (DecimalDigits.carry H 7)=0
    rw [hH7,sixth.h_lower_seven]
    decide +kernel
  have hIH8 := (eThreeSevenFolded% nongrowing_emission) I L 8
    base.admissible_I h8L base.mode_I
  simp only [Nat.reduceAdd] at hIH8
  rw [base.map_IH 8 h8L,hI8,hIl8] at hIH8
  have hHr8 := (eThreeSevenFolded% reverse_frame) H L 8 base.admissible_H h8L
  simp only [Nat.reduceAdd] at hHr8
  obtain ⟨_hH8,hHr8one⟩ := e_three_eight_first_port
    (DecimalDigits.carry I (L-9)) (H 8)
    (DecimalDigits.carry H (L-9)) (DecimalDigits.carry H (L-8))
    ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H)
    hIH8 hHr8
  have hHG7 := (eThreeSevenPorts% EThreeSeventhEmissions.hg) em7
  have hG7 : G 7=8 := by
    simpa only [hH7,hHr8one,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG7
  have hGl8 : DecimalDigits.carry G 8=0 := by
    change SevenColumn.carry (G 7) (DecimalDigits.carry G 7)=0
    rw [hG7,sixth.g_lower_seven]
    decide +kernel
  have hHG8 := (eThreeSevenFolded% nongrowing_emission) H L 8
    base.admissible_H h8L base.mode_H
  simp only [Nat.reduceAdd] at hHG8
  rw [base.map_HG 8 h8L,hHl8] at hHG8
  have hGF8 := (eThreeSevenFolded% nongrowing_emission) G L 8
    base.admissible_G h8L base.mode_G
  simp only [Nat.reduceAdd] at hGF8
  rw [base.map_GF 8 h8L,hGl8] at hGF8
  have hGr8 := (eThreeSevenFolded% reverse_frame) G L 8 base.admissible_G h8L
  simp only [Nat.reduceAdd] at hGr8
  obtain ⟨_hH8',_hHr8one',_hG8,hGr8one,_hF8,hF8upper⟩ :=
    e_three_eight_first_ports
      (DecimalDigits.carry I (L-9)) (H 8) (DecimalDigits.carry H (L-9))
      (G 8) (DecimalDigits.carry G (L-9)) (F 8)
      (DecimalDigits.carry H (L-8)) (DecimalDigits.carry G (L-8))
      ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 9 base.admissible_G)
      hIH8 hHr8 hHG8 hGr8 hGF8
  have hGF7 := (eThreeSevenPorts% EThreeSeventhEmissions.gf) em7
  have hFE7 := (eThreeSevenPorts% EThreeSeventhEmissions.fe) em7
  have hC6 := (eThreeSevenPorts% EThreeSixthFields.c_six) sf6
  have hCr6 := (eThreeSevenFolded% reverse_frame) C V 6 base.admissible_C
    (Nat.lt_trans (by decide : 6<8) h8V)
  simp only [Nat.reduceAdd] at hCr6
  rw [hC6,base.back_C_six] at hCr6
  have hCbit7 := (eThreeSevenFolded% port_bit) C V 7 base.admissible_C
  have hCback7 : DecimalDigits.carry C (V-7)=1 :=
    ((eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry C (V-7)) hCbit7).symm.trans hCr6
  have hCr7 := (eThreeSevenFolded% reverse_frame) C V 7 base.admissible_C
    (Nat.lt_trans (by decide : 7<8) h8V)
  simp only [Nat.reduceAdd] at hCr7
  obtain ⟨hFr8one,hE7,hA7,hP7,hC7,hCr8one⟩ := e_three_eight_terminal_seventh
    (F 7) (E 7) (A 7) (P 7) (C 7) (DecimalDigits.carry F (L-8))
    (DecimalDigits.carry E (L-8)) (DecimalDigits.carry A (N-8))
    (DecimalDigits.carry P (M-8)) (DecimalDigits.carry C (V-8))
    ((eThreeSevenFolded% port_bit) F L 8 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 8 base.admissible_E)
    ((eThreeSevenFolded% port_bit) A N 8 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 8 base.admissible_P)
    ((eThreeSevenFolded% port_bit) C V 8 base.admissible_C)
    (by simpa only [hG7,hGr8one] using hGF7)
    hFE7
    ((eThreeSevenPorts% EThreeSeventhEmissions.ea) em7)
    ((eThreeSevenPorts% EThreeSeventhEmissions.ap) em7)
    ((eThreeSevenPorts% EThreeSeventhEmissions.pc) em7)
    (hCr7.trans hCback7)
  have hF7 : F 7=17 := by
    simpa only [hG7,hGr8one,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF7
  have hFl7 := (eThreeSevenPorts% EThreeSixthFields.f_lower) sf6
  have hEl7 := (eThreeSevenPorts% EThreeSixthFields.e_lower) sf6
  have hAl7 := (eThreeSevenPorts% EThreeSixthFields.a_lower) sf6
  have hPl7 := (eThreeSevenPorts% EThreeSixthFields.p_lower) sf6
  have hFl8 : DecimalDigits.carry F 8=1 := by
    change SevenColumn.carry (F 7) (DecimalDigits.carry F 7)=1
    rw [hF7,hFl7]
    decide +kernel
  have hEl8 : DecimalDigits.carry E 8=1 := by
    change SevenColumn.carry (E 7) (DecimalDigits.carry E 7)=1
    rw [hE7,hEl7]
    decide +kernel
  have hAl8 : DecimalDigits.carry A 8=1 := by
    change SevenColumn.carry (A 7) (DecimalDigits.carry A 7)=1
    rw [hA7,hAl7]
    decide +kernel
  have hPl8 : DecimalDigits.carry P 8=0 := by
    change SevenColumn.carry (P 7) (DecimalDigits.carry P 7)=0
    rw [hP7,hPl7]
    decide +kernel
  have hFr8 := (eThreeSevenFolded% reverse_frame) F L 8 base.admissible_F h8L
  have hEr8 := (eThreeSevenFolded% reverse_frame) E L 8 base.admissible_E h8L
  have hAr8 := (eThreeSevenFolded% reverse_frame) A N 8 base.admissible_A h8N
  have hPr8 := (eThreeSevenFolded% reverse_frame) P M 8 base.admissible_P h8M
  have hCr8 := (eThreeSevenFolded% reverse_frame) C V 8 base.admissible_C h8V
  simp only [Nat.reduceAdd] at hFr8 hEr8 hAr8 hPr8 hCr8
  have hFE8 := (eThreeSevenFolded% nongrowing_emission) F L 8
    base.admissible_F h8L base.mode_F
  simp only [Nat.reduceAdd] at hFE8
  rw [base.map_FE 8 h8L,hFl8] at hFE8
  have hEA8 := (eThreeSevenFolded% growing_emission) E L 8
    base.admissible_E h8L (by decide) base.mode_E
  have hAP8 := (eThreeSevenFolded% growing_emission) A N 8
    base.admissible_A h8N (by decide) base.mode_A
  have hPC8 := (eThreeSevenFolded% growing_emission) P M 8
    base.admissible_P h8M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA8 hAP8 hPC8
  rw [base.map_EA 8 h8N,hEl8,hE7,←hEr8] at hEA8
  rw [base.map_AP 8 h8M,hAl8,hA7,←hAr8] at hAP8
  rw [base.map_PC 8 h8V,hPl8,hP7,←hPr8] at hPC8
  obtain ⟨hE8upper,hA8lower,hA8upper,hP8upper,hC8lower,hC8upper⟩ :=
    e_three_eight_terminal_eighth_bound
      (F 8) (E 8) (A 8) (P 8) (C 8)
      (DecimalDigits.carry F (L-9)) (DecimalDigits.carry E (L-9))
      (DecimalDigits.carry A (N-9)) (DecimalDigits.carry P (M-9))
      (DecimalDigits.carry C (V-9))
      hF8upper
      ((eThreeSevenFolded% port_bit) F L 9 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 9 base.admissible_E)
      ((eThreeSevenFolded% port_bit) A N 9 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 9 base.admissible_P)
      ((eThreeSevenFolded% port_bit) C V 9 base.admissible_C)
      (hFr8.trans hFr8one) hFE8 hEA8 hAP8 hPC8 (hCr8.trans hCr8one)
  exact ⟨hp,hI7,hI8,h8V,hHr8one,hGr8one,hFr8one,hE7,hA7,hP7,hC6,hC7,hCr8one,
    hF8upper,hE8upper,hA8lower,hA8upper,hP8upper,hC8lower,hC8upper⟩

#print axioms fifteen_e_three_eight_fields
end Actual196FirstGrowingFifteenEThreeEightCoupling
