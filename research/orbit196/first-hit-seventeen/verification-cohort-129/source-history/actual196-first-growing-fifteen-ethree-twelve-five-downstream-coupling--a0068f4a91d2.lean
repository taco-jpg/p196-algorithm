import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling

/-!
The selected I9=5 upper reverse branch retains the complete SAME incoming
history. The three correlated C ninth/tenth cases retain all eleven words.
The C9=C10=9 case uses the accepted P-to-C emitted-nine orientation.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure FifteenEThreeTwelveFiveDownstreamFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  g_columns : G 9=3 ∧ G 10=9
  middle_ninth :
    F 9=7+DecimalDigits.carry G (L-10) ∧
    E 9=15+2*DecimalDigits.carry G (L-10)+DecimalDigits.carry F (L-10)
  lower_tenth :
    DecimalDigits.carry G 10=0 ∧ DecimalDigits.carry F 10=0 ∧
    DecimalDigits.carry E 10=1
  g_reverse_stable :
    DecimalDigits.carry G (L-11)=DecimalDigits.carry G (L-10)
  terminal_cases : FiveUpperDownstreamCases
    (C 9) (C 10) (P 9) (P 10) (DecimalDigits.carry P (M-10))
  nine_tail : C 9=9 →
    P 9=9 ∧ P 10=9 ∧ C 10=9 ∧ DecimalDigits.carry P 10=0 ∧
    DecimalDigits.carry P (M-10)=1 ∧ DecimalDigits.carry P (M-11)=1 ∧
    DecimalDigits.carry C (V-9)=0 ∧ DecimalDigits.carry C (V-10)=0 ∧
    DecimalDigits.carry C (V-11)=0

theorem fifteen_e_three_twelve_five_upper_reverse_downstream
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have incoming := history.previous
  have following := incoming.previous
  have base := following.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have h12L := history.twelfth_widths.2.2.1
  have h12N := history.twelfth_widths.2.2.2.1
  have h12M := history.twelfth_widths.2.2.2.2.1
  have h12V := history.twelfth_widths.2.2.2.2.2
  have h9L : 9<L := Nat.lt_trans (by decide : 9<12) h12L
  have h10L : 10<L := Nat.lt_trans (by decide : 10<12) h12L
  have h9N : 9<N := Nat.lt_trans (by decide : 9<12) h12N
  have h10N : 10<N := Nat.lt_trans (by decide : 10<12) h12N
  have h9M : 9<M := Nat.lt_trans (by decide : 9<12) h12M
  have h10M : 10<M := Nat.lt_trans (by decide : 10<12) h12M
  have h9V : 9<V := Nat.lt_trans (by decide : 9<12) h12V
  have h10V : 10<V := Nat.lt_trans (by decide : 10<12) h12V
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := incoming.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,hp8,ha8,he8,hf8,hib9,hhb9,_hgb9,_hfb9,hpb9,_hi4,_hi7⟩ := htwelve
  have hh8 : H 8=17 := by
    simpa only [hib9,Nat.add_zero] using following.h_eighth
  have hg8 : G 8=15 := by
    simpa only [hib9,hhb9,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd]
      using following.g_eighth
  obtain ⟨hil9,hhl9,hgl9,hfl9,hel9,hal9,hpl9⟩ :=
    (eThreeFiveIncoming% twelve_lower_ninth_ports) L N M I H G F E A P
      base.admissible_I base.admissible_H base.admissible_G base.admissible_F
      base.admissible_E base.admissible_A base.admissible_P h9L h9N h9M
      following.previous_eighth.selected_eighth hh8 hg8 hf8 he8 ha8
      following.previous_eighth.p_seven hp8
  have hIH9 := (eThreeSevenFolded% nongrowing_emission) I L 9
    base.admissible_I h9L base.mode_I
  simp only [Nat.reduceAdd] at hIH9
  rw [base.map_IH 9 h9L,hil9,history.selected_ninth,history.selected_reverse] at hIH9
  have hh9 : H 9=11 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH9
  have hHG9 := (eThreeSevenFolded% nongrowing_emission) H L 9
    base.admissible_H h9L base.mode_H
  simp only [Nat.reduceAdd] at hHG9
  rw [base.map_HG 9 h9L,hhl9,hh9,history.reverse_ports.2.2.1] at hHG9
  have hg9 : G 9=3 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG9
  have hhl10 : DecimalDigits.carry H 10=1 := by
    change SevenColumn.carry (H 9) (DecimalDigits.carry H 9)=1
    rw [hh9,hhl9]
    all_goals decide +kernel
  have hHG10 := (eThreeSevenFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  simp only [Nat.reduceAdd] at hHG10
  rw [base.map_HG 10 h10L,hhl10,history.tenth_values.2.2.2,
    history.reverse_ports.2.2.2] at hHG10
  have hg10 : G 10=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG10
  have hgl10 : DecimalDigits.carry G 10=0 := by
    change SevenColumn.carry (G 9) (DecimalDigits.carry G 9)=0
    rw [hg9,hgl9]
    all_goals decide +kernel
  have hGF9 := (eThreeSevenFolded% nongrowing_emission) G L 9
    base.admissible_G h9L base.mode_G
  have hFE9 := (eThreeSevenFolded% nongrowing_emission) F L 9
    base.admissible_F h9L base.mode_F
  simp only [Nat.reduceAdd] at hGF9 hFE9
  rw [base.map_GF 9 h9L,hg9,hgl9] at hGF9
  rw [base.map_FE 9 h9L,hfl9] at hFE9
  obtain ⟨hf9,he9,hf9small,he9large,he9bound⟩ :=
    five_upper_reverse_ninth_values (F 9) (E 9)
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 10 base.admissible_F) hGF9 hFE9
  have hfl10 : DecimalDigits.carry F 10=0 := by
    change SevenColumn.carry (F 9) (DecimalDigits.carry F 9)=0
    rw [hfl9]
    exact (eThreeEightAccepted% small_column_carry) (F 9) 1 hf9small (by decide)
  have hel10 : DecimalDigits.carry E 10=1 := by
    change SevenColumn.carry (E 9) (DecimalDigits.carry E 9)=1
    rw [hel9]
    exact (eThreeEightAccepted% high_column_carry) (E 9) 0
      (Nat.le_trans (by decide : 10≤15) he9large) he9bound (by decide)
  have hEr9 := (eThreeSevenFolded% reverse_frame) E L 9 base.admissible_E h9L
  simp only [Nat.reduceAdd] at hEr9
  have her9 : DecimalDigits.carry E (L-9)=1 :=
    hEr9.symm.trans ((eThreeEightAccepted% high_column_carry) (E 9)
      (DecimalDigits.carry E (L-10))
      (Nat.le_trans (by decide : 10≤15) he9large) he9bound
      ((eThreeSevenFolded% port_bit) E L 10 base.admissible_E))
  have hGr10 := (eThreeSevenFolded% reverse_frame) G L 10 base.admissible_G h10L
  simp only [Nat.reduceAdd] at hGr10
  have hgrstable : DecimalDigits.carry G (L-11)=DecimalDigits.carry G (L-10) := by
    rw [hg10,(eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry G (L-11))
      ((eThreeSevenFolded% port_bit) G L 11 base.admissible_G)] at hGr10
    exact hGr10
  have hEA9 := (eThreeSevenFolded% growing_emission) E L 9
    base.admissible_E h9L (by decide) base.mode_E
  have hAP9 := (eThreeSevenFolded% growing_emission) A N 9
    base.admissible_A h9N (by decide) base.mode_A
  have hPC9 := (eThreeSevenFolded% growing_emission) P M 9
    base.admissible_P h9M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA9 hAP9 hPC9
  rw [base.map_EA 9 h9N,hel9,he8,her9] at hEA9
  rw [base.map_AP 9 h9M,hal9,ha8] at hAP9
  rw [base.map_PC 9 h9V,hpl9,hp8,hpb9] at hPC9
  have hPC9' : C 9=SevenColumn.lowDigit (P 9) 0 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]
      using hPC9
  have hAr9 := (eThreeSevenFolded% reverse_frame) A N 9 base.admissible_A h9N
  have hPr9 := (eThreeSevenFolded% reverse_frame) P M 9 base.admissible_P h9M
  simp only [Nat.reduceAdd] at hAr9 hPr9
  rw [hpb9] at hPr9
  have hGF10 := (eThreeSevenFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  have hFE10 := (eThreeSevenFolded% nongrowing_emission) F L 10
    base.admissible_F h10L base.mode_F
  simp only [Nat.reduceAdd] at hGF10 hFE10
  rw [base.map_GF 10 h10L,hg10,hgl10,hgrstable] at hGF10
  rw [base.map_FE 10 h10L,hfl10] at hFE10
  have hFr10 := (eThreeSevenFolded% reverse_frame) F L 10 base.admissible_F h10L
  have hEr10 := (eThreeSevenFolded% reverse_frame) E L 10 base.admissible_E h10L
  have hAr10 := (eThreeSevenFolded% reverse_frame) A N 10 base.admissible_A h10N
  have hPr10 := (eThreeSevenFolded% reverse_frame) P M 10 base.admissible_P h10M
  simp only [Nat.reduceAdd] at hFr10 hEr10 hAr10 hPr10
  have hal10 : DecimalDigits.carry A 10=SevenColumn.carry (A 9) 0 := by
    change SevenColumn.carry (A 9) (DecimalDigits.carry A 9)=_
    rw [hal9]
  have hpl10 : DecimalDigits.carry P 10=SevenColumn.carry (P 9) 0 := by
    change SevenColumn.carry (P 9) (DecimalDigits.carry P 9)=_
    rw [hpl9]
  have hEA10 := (eThreeSevenFolded% growing_emission) E L 10
    base.admissible_E h10L (by decide) base.mode_E
  have hAP10 := (eThreeSevenFolded% growing_emission) A N 10
    base.admissible_A h10N (by decide) base.mode_A
  have hPC10 := (eThreeSevenFolded% growing_emission) P M 10
    base.admissible_P h10M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA10 hAP10 hPC10
  rw [base.map_EA 10 h10N,hel10] at hEA10
  rw [base.map_AP 10 h10M,hal10] at hAP10
  rw [base.map_PC 10 h10V,hpl10] at hPC10
  have hcases := five_upper_reverse_downstream_cases
    (E 9) (A 9) (P 9) (C 9) (F 10) (E 10) (A 10) (P 10) (C 10)
    (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
    (DecimalDigits.carry F (L-11)) (DecimalDigits.carry E (L-10))
    (DecimalDigits.carry E (L-11)) (DecimalDigits.carry A (N-9))
    (DecimalDigits.carry A (N-10)) (DecimalDigits.carry A (N-11))
    (DecimalDigits.carry P (M-10)) (DecimalDigits.carry P (M-11))
    ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 10 base.admissible_F)
    ((eThreeSevenFolded% port_bit) F L 11 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 11 base.admissible_E)
    ((eThreeSevenFolded% port_bit) A N 10 base.admissible_A)
    ((eThreeSevenFolded% port_bit) A N 11 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 10 base.admissible_P)
    ((eThreeSevenFolded% port_bit) P M 11 base.admissible_P)
    he9 hEA9 hAr9 hAP9 hPC9' hGF10 hFr10 hFE10 hEr10 hEA10 hAr10 hAP10
    hPr10 hPr9 hPC10
  refine {
    previous:=history,g_columns:=⟨hg9,hg10⟩,middle_ninth:=⟨hf9,he9⟩,
    lower_tenth:=⟨hgl10,hfl10,hel10⟩,g_reverse_stable:=hgrstable,
    terminal_cases:=hcases,nine_tail:=?_}
  intro hc9
  have hnine : C 10=9 ∧ P 9=9 ∧ P 10=9 ∧ DecimalDigits.carry P (M-10)=1 := by
    rcases hcases with hsix | height | hnine
    · have hbad : (9:Nat)=6 := hc9.symm.trans hsix.1
      cases hbad
    · have hbad : (9:Nat)=8 := hc9.symm.trans height.1
      cases hbad
    · exact hnine.2
  obtain ⟨hc10,hp9,hp10,hpr10⟩ := hnine
  have hplten : DecimalDigits.carry P 10=0 := by
    rw [hp9] at hpl10
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hpl10
  have hpr11 : DecimalDigits.carry P (M-11)=1 := by
    rw [hp10,(eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry P (M-11))
      ((eThreeSevenFolded% port_bit) P M 11 base.admissible_P)] at hPr10
    exact hPr10.trans hpr10
  have hcr10 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      P C M V 9 base.admissible_P base.admissible_C base.width_PC.symm h9M
      base.mode_P base.map_PC hp9 hplten hpr10
  have hCr9 := (eThreeSevenFolded% reverse_frame) C V 9 base.admissible_C h9V
  have hCr10 := (eThreeSevenFolded% reverse_frame) C V 10 base.admissible_C h10V
  simp only [Nat.reduceAdd] at hCr9 hCr10
  have hcr9 : DecimalDigits.carry C (V-9)=0 := by
    simpa only [hc9,hcr10,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]
      using hCr9.symm
  have hcr11 : DecimalDigits.carry C (V-11)=0 := by
    rw [hc10,(eThreeEightAccepted% nine_column_carry)
      (DecimalDigits.carry C (V-11))
      ((eThreeSevenFolded% port_bit) C V 11 base.admissible_C)] at hCr10
    exact hCr10.trans hcr10
  exact ⟨hp9,hp10,hc10,hplten,hpr10,hpr11,hcr9,hcr10,hcr11⟩

#print axioms fifteen_e_three_twelve_five_upper_reverse_downstream
end Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
