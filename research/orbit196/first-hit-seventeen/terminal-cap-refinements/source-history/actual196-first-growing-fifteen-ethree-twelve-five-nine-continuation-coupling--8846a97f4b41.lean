import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
Consecutive terminal nines retain the complete selected I9=5 history.
The twelfth column keeps both correlated alternatives.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private structure NineBaseFields
    (L N : Nat) (G F E A : Nat → Nat) : Prop where
  e_nine : E 9=18
  a_nine : A 9=10
  f_ten : F 10=9
  e_ten : E 10=9
  a_ten : A 10=8
  g_back_ten : DecimalDigits.carry G (L-10)=1
  g_back_eleven : DecimalDigits.carry G (L-11)=1
  f_back_ten : DecimalDigits.carry F (L-10)=1
  f_back_eleven : DecimalDigits.carry F (L-11)=1
  e_back_ten : DecimalDigits.carry E (L-10)=0
  e_back_eleven : DecimalDigits.carry E (L-11)=0
  a_back_nine : DecimalDigits.carry A (N-9)=1
  a_back_ten : DecimalDigits.carry A (N-10)=0
  a_lower_ten : DecimalDigits.carry A 10=1

private theorem consecutive_nine_base_fields
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc9 : C 9=9) :
    NineBaseFields L N G F E A := by
  have incoming := history.previous.previous
  have following := incoming.previous
  have base := following.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have h12L := history.previous.twelfth_widths.2.2.1
  have h12N := history.previous.twelfth_widths.2.2.2.1
  have h12M := history.previous.twelfth_widths.2.2.2.2.1
  have h8L : 8<L := Nat.lt_trans (by decide : 8<12) h12L
  have h9L : 9<L := Nat.lt_trans (by decide : 9<12) h12L
  have h10L : 10<L := Nat.lt_trans (by decide : 10<12) h12L
  have h8N : 8<N := Nat.lt_trans (by decide : 8<12) h12N
  have h9N : 9<N := Nat.lt_trans (by decide : 9<12) h12N
  have h10N : 10<N := Nat.lt_trans (by decide : 10<12) h12N
  have h9M : 9<M := Nat.lt_trans (by decide : 9<12) h12M
  have h10M : 10<M := Nat.lt_trans (by decide : 10<12) h12M
  obtain ⟨hp9,hp10,_hc10,_hpl10,_hpb10,_hpb11,_hcb9,_hcb10,_hcb11⟩ :=
    history.nine_tail hc9
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := incoming.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,_hp8,ha8,he8,_hf8,_hib9,_hhb9,_hgb9,_hfb9,_hpb9,
    _hi4,_hi7⟩ := htwelve
  have hel9 : DecimalDigits.carry E 9=0 := by
    change SevenColumn.carry (E 8) (DecimalDigits.carry E 8)=0
    rw [he8]
    exact (eThreeEightAccepted% small_column_carry) 1
      (DecimalDigits.carry E 8) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded E L
        base.admissible_E.2.2.1 8 (Nat.le_of_lt h8L)))
  have hal9 : DecimalDigits.carry A 9=0 := by
    change SevenColumn.carry (A 8) (DecimalDigits.carry A 8)=0
    rw [ha8]
    exact (eThreeEightAccepted% small_column_carry) 8
      (DecimalDigits.carry A 8) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded A N
        base.admissible_A.2.2.1 8 (Nat.le_of_lt h8N)))
  have he9lo : 10≤E 9 := by
    calc
      10≤15 := by decide
      _≤15+2*DecimalDigits.carry G (L-10) := Nat.le_add_right _ _
      _≤15+2*DecimalDigits.carry G (L-10)+DecimalDigits.carry F (L-10) :=
        Nat.le_add_right _ _
      _=E 9 := history.middle_ninth.2.symm
  have hEr9 := (eThreeSevenFolded% reverse_frame) E L 9
    base.admissible_E h9L
  simp only [Nat.reduceAdd] at hEr9
  have her9 : DecimalDigits.carry E (L-9)=1 :=
    hEr9.symm.trans ((eThreeEightAccepted% high_column_carry)
      (E 9) (DecimalDigits.carry E (L-10)) he9lo
      (base.admissible_E.2.2.1 9 h9L)
      ((eThreeSevenFolded% port_bit) E L 10 base.admissible_E))
  have hEA9 := (eThreeSevenFolded% growing_emission) E L 9
    base.admissible_E h9L (by decide) base.mode_E
  have hAP9 := (eThreeSevenFolded% growing_emission) A N 9
    base.admissible_A h9N (by decide) base.mode_A
  simp only [Nat.reduceSub] at hEA9 hAP9
  rw [base.map_EA 9 h9N,hel9,he8,her9] at hEA9
  rw [base.map_AP 9 h9M,hal9,ha8,hp9] at hAP9
  have hEA9' : A 9=SevenColumn.lowDigit (E 9) 0+2 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA9
  have hGF10 := (eThreeSevenFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  have hFE10 := (eThreeSevenFolded% nongrowing_emission) F L 10
    base.admissible_F h10L base.mode_F
  have hFr10 := (eThreeSevenFolded% reverse_frame) F L 10
    base.admissible_F h10L
  have hEr10 := (eThreeSevenFolded% reverse_frame) E L 10
    base.admissible_E h10L
  simp only [Nat.reduceAdd] at hGF10 hFE10 hFr10 hEr10
  rw [base.map_GF 10 h10L,history.g_columns.2,history.lower_tenth.1,
    history.g_reverse_stable] at hGF10
  rw [base.map_FE 10 h10L,history.lower_tenth.2.1] at hFE10
  have hal10 : DecimalDigits.carry A 10=SevenColumn.carry (A 9) 0 := by
    change SevenColumn.carry (A 9) (DecimalDigits.carry A 9)=_
    rw [hal9]
  have hEA10 := (eThreeSevenFolded% growing_emission) E L 10
    base.admissible_E h10L (by decide) base.mode_E
  have hAP10 := (eThreeSevenFolded% growing_emission) A N 10
    base.admissible_A h10N (by decide) base.mode_A
  simp only [Nat.reduceSub] at hEA10 hAP10
  rw [base.map_EA 10 h10N,history.lower_tenth.2.2] at hEA10
  rw [base.map_AP 10 h10M,hal10,hp10] at hAP10
  obtain ⟨hgr10,hfr10,hfr11,he9,ha9,hf10,he10,ha10,her10,her11,har9,har10⟩ :=
    five_consecutive_nine_base_values
      (E 9) (A 9) (F 10) (E 10) (A 10)
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      (DecimalDigits.carry F (L-11)) (DecimalDigits.carry E (L-10))
      (DecimalDigits.carry E (L-11)) (DecimalDigits.carry A (N-9))
      (DecimalDigits.carry A (N-10))
      ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 10 base.admissible_F)
      ((eThreeSevenFolded% port_bit) F L 11 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 11 base.admissible_E)
      ((eThreeSevenFolded% port_bit) A N 9 base.admissible_A)
      ((eThreeSevenFolded% port_bit) A N 10 base.admissible_A)
      history.middle_ninth.2 hEA9' hAP9 hGF10 hFr10 hFE10 hEr10 hEA10 hAP10
  have hal10one : DecimalDigits.carry A 10=1 := by
    simpa only [ha9,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hal10
  exact {
    e_nine:=he9, a_nine:=ha9, f_ten:=hf10, e_ten:=he10, a_ten:=ha10
    g_back_ten:=hgr10, g_back_eleven:=history.g_reverse_stable.trans hgr10
    f_back_ten:=hfr10, f_back_eleven:=hfr11
    e_back_ten:=her10, e_back_eleven:=her11
    a_back_nine:=har9, a_back_ten:=har10, a_lower_ten:=hal10one }


private structure NineEleventhFields
    (S L N M : Nat) (j I H G F E A P : Nat → Nat) : Prop where
  j_eleven : j 11=5
  j_back_eleven : DecimalDigits.carry j (S-11)=0
  i_eleven : I 11=13
  h_eleven : H 11=7
  g_eleven : G 11=15
  f_eleven : F 11=10
  e_eleven : E 11=0
  a_eleven : A 11=10
  p_eleven : P 11=9
  i_back_twelve : DecimalDigits.carry I (L-12)=1
  h_back_twelve : DecimalDigits.carry H (L-12)=0
  g_back_twelve : DecimalDigits.carry G (L-12)=0
  f_back_twelve : DecimalDigits.carry F (L-12)=0
  a_back_eleven : DecimalDigits.carry A (N-11)=1
  p_back_twelve : DecimalDigits.carry P (M-12)=1
  j_lower_twelve : DecimalDigits.carry j 12=0
  i_lower_twelve : DecimalDigits.carry I 12=1
  h_lower_twelve : DecimalDigits.carry H 12=0
  g_lower_twelve : DecimalDigits.carry G 12=1
  f_lower_twelve : DecimalDigits.carry F 12=1
  e_lower_twelve : DecimalDigits.carry E 12=0
  a_lower_twelve : DecimalDigits.carry A 12=1
  p_lower_twelve : DecimalDigits.carry P 12=0

private theorem thirteen_middle_case (i j b : Nat) (hi : i=13)
    (hc :
      (2≤j ∧ j≤6 ∧ b=0 ∧ i=j+8) ∨
      (10≤j ∧ j≤13 ∧ b=1 ∧ i=j-1)) :
    j=5 ∧ b=0 := by
  rcases hc with ⟨_hlo,_hhi,hb,heq⟩ | ⟨_hlo,hhi,_hb,heq⟩
  · exact ⟨by omega,hb⟩
  · omega

private theorem consecutive_nine_eleventh_fields
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc9 : C 9=9) (hc11 : C 11=9)
    (middle : NineBaseFields L N G F E A) :
    NineEleventhFields S L N M j I H G F E A P := by
  have incoming := history.previous.previous
  have following := incoming.previous
  have base := following.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have h12L := history.previous.twelfth_widths.2.2.1
  have h12N := history.previous.twelfth_widths.2.2.2.1
  have h12M := history.previous.twelfth_widths.2.2.2.2.1
  have h12V := history.previous.twelfth_widths.2.2.2.2.2
  have h11L : 11<L := Nat.lt_trans (by decide : 11<12) h12L
  have h11N : 11<N := Nat.lt_trans (by decide : 11<12) h12N
  have h11M : 11<M := Nat.lt_trans (by decide : 11<12) h12M
  have h11V : 11<V := Nat.lt_trans (by decide : 11<12) h12V
  obtain ⟨_hp9,hp10,_hc10,hpl10,_hpr10,hpr11,_hcr9,_hcr10,_hcr11⟩ :=
    history.nine_tail hc9
  have hgl11 : DecimalDigits.carry G 11=0 := by
    change SevenColumn.carry (G 10) (DecimalDigits.carry G 10)=0
    rw [history.g_columns.2,history.lower_tenth.1]
    all_goals decide +kernel
  have hfl11 : DecimalDigits.carry F 11=0 := by
    change SevenColumn.carry (F 10) (DecimalDigits.carry F 10)=0
    rw [middle.f_ten,history.lower_tenth.2.1]
    all_goals decide +kernel
  have hel11 : DecimalDigits.carry E 11=1 := by
    change SevenColumn.carry (E 10) (DecimalDigits.carry E 10)=1
    rw [middle.e_ten,history.lower_tenth.2.2]
    all_goals decide +kernel
  have hal11 : DecimalDigits.carry A 11=0 := by
    change SevenColumn.carry (A 10) (DecimalDigits.carry A 10)=0
    rw [middle.a_ten,middle.a_lower_ten]
    all_goals decide +kernel
  have hpl11 : DecimalDigits.carry P 11=0 := by
    change SevenColumn.carry (P 10) (DecimalDigits.carry P 10)=0
    rw [hp10,hpl10]
    all_goals decide +kernel
  have hIr11 := (eThreeSevenFolded% reverse_frame) I L 11
    base.admissible_I h11L
  have hHr11 := (eThreeSevenFolded% reverse_frame) H L 11
    base.admissible_H h11L
  have hGr11 := (eThreeSevenFolded% reverse_frame) G L 11
    base.admissible_G h11L
  have hFr11 := (eThreeSevenFolded% reverse_frame) F L 11
    base.admissible_F h11L
  have hEr11 := (eThreeSevenFolded% reverse_frame) E L 11
    base.admissible_E h11L
  have hAr11 := (eThreeSevenFolded% reverse_frame) A N 11
    base.admissible_A h11N
  have hPr11 := (eThreeSevenFolded% reverse_frame) P M 11
    base.admissible_P h11M
  simp only [Nat.reduceAdd] at hIr11 hHr11 hGr11 hFr11 hEr11 hAr11 hPr11
  rw [history.previous.reverse_ports.2.1] at hIr11
  rw [history.previous.reverse_ports.2.2.2] at hHr11
  rw [middle.g_back_eleven] at hGr11
  rw [middle.f_back_eleven] at hFr11
  rw [middle.e_back_eleven] at hEr11
  rw [hpr11] at hPr11
  have hIH11 := (eThreeSevenFolded% nongrowing_emission) I L 11
    base.admissible_I h11L base.mode_I
  have hHG11 := (eThreeSevenFolded% nongrowing_emission) H L 11
    base.admissible_H h11L base.mode_H
  have hGF11 := (eThreeSevenFolded% nongrowing_emission) G L 11
    base.admissible_G h11L base.mode_G
  have hFE11 := (eThreeSevenFolded% nongrowing_emission) F L 11
    base.admissible_F h11L base.mode_F
  simp only [Nat.reduceAdd] at hIH11 hHG11 hGF11 hFE11
  rw [base.map_IH 11 h11L,history.previous.lower_eleven.2.2.1] at hIH11
  rw [base.map_HG 11 h11L,history.previous.lower_eleven.2.2.2] at hHG11
  rw [base.map_GF 11 h11L,hgl11] at hGF11
  rw [base.map_FE 11 h11L,hfl11] at hFE11
  have hEA11 := (eThreeSevenFolded% growing_emission) E L 11
    base.admissible_E h11L (by decide) base.mode_E
  have hAP11 := (eThreeSevenFolded% growing_emission) A N 11
    base.admissible_A h11N (by decide) base.mode_A
  have hPC11 := (eThreeSevenFolded% growing_emission) P M 11
    base.admissible_P h11M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA11 hAP11 hPC11
  rw [base.map_EA 11 h11N,hel11,middle.e_ten,middle.e_back_eleven] at hEA11
  rw [base.map_AP 11 h11M,hal11,middle.a_ten] at hAP11
  rw [base.map_PC 11 h11V,hpl11,hp10,hpr11,hc11] at hPC11
  have hEA11' : A 11=SevenColumn.lowDigit (E 11) 1+9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA11
  have hpDigit : SevenColumn.lowDigit (P 11) 0=9 := by
    have hzero : 9=SevenColumn.lowDigit (P 11) 0 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]
        using hPC11
    exact hzero.symm
  obtain ⟨hi11,hh11,hg11,hf11,he11,ha11,hp11,hir12,hhr12,hgr12,hfr12,har11,hpr12⟩ :=
    five_consecutive_nine_eleventh_values
      (I 11) (H 11) (G 11) (F 11) (E 11) (A 11) (P 11)
      (DecimalDigits.carry I (L-12)) (DecimalDigits.carry H (L-12))
      (DecimalDigits.carry G (L-12)) (DecimalDigits.carry F (L-12))
      (DecimalDigits.carry E (L-12)) (DecimalDigits.carry A (N-11))
      (DecimalDigits.carry A (N-12)) (DecimalDigits.carry P (M-12))
      ((eThreeSevenFolded% port_bit) I L 12 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 12 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 12 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 12 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 12 base.admissible_E)
      ((eThreeSevenFolded% port_bit) A N 11 base.admissible_A)
      ((eThreeSevenFolded% port_bit) A N 12 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 12 base.admissible_P)
      hIr11 hHr11 hGr11 hFr11 hEr11 hAr11 hPr11
      hIH11 hHG11 hGF11 hFE11 hEA11' hAP11 hpDigit
  obtain ⟨hj11,hjr11⟩ := thirteen_middle_case
    (I 11) (j 11) (DecimalDigits.carry j (S-11))
    hi11 history.previous.eleventh_cases
  have hjl12 : DecimalDigits.carry j 12=0 := by
    change SevenColumn.carry (j 11) (DecimalDigits.carry j 11)=0
    rw [hj11,history.previous.lower_eleven.2.1]
    all_goals decide +kernel
  have hil12 : DecimalDigits.carry I 12=1 := by
    change SevenColumn.carry (I 11) (DecimalDigits.carry I 11)=1
    rw [hi11,history.previous.lower_eleven.2.2.1]
    all_goals decide +kernel
  have hhl12 : DecimalDigits.carry H 12=0 := by
    change SevenColumn.carry (H 11) (DecimalDigits.carry H 11)=0
    rw [hh11,history.previous.lower_eleven.2.2.2]
    all_goals decide +kernel
  have hgl12 : DecimalDigits.carry G 12=1 := by
    change SevenColumn.carry (G 11) (DecimalDigits.carry G 11)=1
    rw [hg11,hgl11]
    all_goals decide +kernel
  have hfl12 : DecimalDigits.carry F 12=1 := by
    change SevenColumn.carry (F 11) (DecimalDigits.carry F 11)=1
    rw [hf11,hfl11]
    all_goals decide +kernel
  have hel12 : DecimalDigits.carry E 12=0 := by
    change SevenColumn.carry (E 11) (DecimalDigits.carry E 11)=0
    rw [he11,hel11]
    all_goals decide +kernel
  have hal12 : DecimalDigits.carry A 12=1 := by
    change SevenColumn.carry (A 11) (DecimalDigits.carry A 11)=1
    rw [ha11,hal11]
    all_goals decide +kernel
  have hpl12 : DecimalDigits.carry P 12=0 := by
    change SevenColumn.carry (P 11) (DecimalDigits.carry P 11)=0
    rw [hp11,hpl11]
    all_goals decide +kernel
  exact {
    j_eleven:=hj11, j_back_eleven:=hjr11
    i_eleven:=hi11, h_eleven:=hh11, g_eleven:=hg11, f_eleven:=hf11
    e_eleven:=he11, a_eleven:=ha11, p_eleven:=hp11
    i_back_twelve:=hir12, h_back_twelve:=hhr12
    g_back_twelve:=hgr12, f_back_twelve:=hfr12
    a_back_eleven:=har11, p_back_twelve:=hpr12
    j_lower_twelve:=hjl12, i_lower_twelve:=hil12, h_lower_twelve:=hhl12
    g_lower_twelve:=hgl12, f_lower_twelve:=hfl12, e_lower_twelve:=hel12
    a_lower_twelve:=hal12, p_lower_twelve:=hpl12 }


private structure NineTwelfthFields
    (L N M V : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  i_upper : I 12≤15
  a_twelve : A 12=8
  p_twelve : P 12=9
  c_twelve : C 12=9
  a_back_twelve : DecimalDigits.carry A (N-12)=0
  p_back_thirteen : DecimalDigits.carry P (M-13)=1
  c_back_twelve : DecimalDigits.carry C (V-12)=0
  c_back_thirteen : DecimalDigits.carry C (V-13)=0
  e_lower_thirteen : DecimalDigits.carry E 13=DecimalDigits.carry E (L-12)
  alternatives :
    (I 12=9 ∧ DecimalDigits.carry I (L-13)=1 ∧
      H 12=0 ∧ DecimalDigits.carry H (L-13)=1 ∧
      G 12=1 ∧ DecimalDigits.carry G (L-13)=0 ∧
      F 12=3 ∧ DecimalDigits.carry F (L-13)=1 ∧
      E 12=8 ∧ DecimalDigits.carry E (L-12)=0) ∨
    (I 12=10 ∧ DecimalDigits.carry I (L-13)=0 ∧
      H 12=1 ∧ DecimalDigits.carry H (L-13)=1 ∧
      G 12=3 ∧ DecimalDigits.carry G (L-13)=1 ∧
      F 12=8 ∧ DecimalDigits.carry F (L-13)=0 ∧
      E 12=17 ∧ DecimalDigits.carry E (L-12)=1)

private theorem consecutive_nine_twelfth_fields
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (middle : NineBaseFields L N G F E A)
    (eleventh : NineEleventhFields S L N M j I H G F E A P) :
    NineTwelfthFields L N M V I H G F E A P C := by
  have incoming := history.previous.previous
  have following := incoming.previous
  have ports := following.previous_ninth.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have jframe := ports.previous_incoming
  have h12S := history.previous.twelfth_widths.2.1
  have h12L := history.previous.twelfth_widths.2.2.1
  have h12N := history.previous.twelfth_widths.2.2.2.1
  have h12M := history.previous.twelfth_widths.2.2.2.2.1
  have h12V := history.previous.twelfth_widths.2.2.2.2.2
  have h11S : 11<S := Nat.lt_trans (by decide : 11<12) h12S
  have h11L : 11<L := Nat.lt_trans (by decide : 11<12) h12L
  have h11M : 11<M := Nat.lt_trans (by decide : 11<12) h12M
  have hJr11 := (eThreeSevenFolded% reverse_frame) j S 11
    jframe.j_admissible h11S
  simp only [Nat.reduceAdd] at hJr11
  rw [eleventh.j_eleven,eleventh.j_back_eleven] at hJr11
  have hJI12 := (eThreeSevenFolded% growing_emission) j S 12
    jframe.j_admissible h12S (by decide) jframe.grow_j
  simp only [Nat.reduceSub] at hJI12
  rw [jframe.map_ji 12 h12L,eleventh.j_lower_twelve,eleventh.j_eleven] at hJI12
  have hJbounds := growing_output_bounds 5 0 (I 12) (j 12)
    (DecimalDigits.carry j (S-12)) (by decide)
    ((eThreeSevenFolded% port_bit) j S 12 jframe.j_admissible)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hJr11)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hJI12)
  have hi12upper : I 12≤15 := by
    simpa only [Nat.reduceAdd] using hJbounds.2
  have hEr11 := (eThreeSevenFolded% reverse_frame) E L 11
    base.admissible_E h11L
  simp only [Nat.reduceAdd] at hEr11
  rw [eleventh.e_eleven,middle.e_back_eleven] at hEr11
  have hEA12 := (eThreeSevenFolded% growing_emission) E L 12
    base.admissible_E h12L (by decide) base.mode_E
  simp only [Nat.reduceSub] at hEA12
  rw [base.map_EA 12 h12N,eleventh.e_lower_twelve,eleventh.e_eleven] at hEA12
  have hAbounds := growing_output_bounds 0 0 (A 12) (E 12)
    (DecimalDigits.carry E (L-12)) (by decide)
    ((eThreeSevenFolded% port_bit) E L 12 base.admissible_E)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hEr11)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hEA12)
  have ha12upper : A 12≤10 := by
    simpa only [Nat.zero_add] using hAbounds.2
  have hAr12 := (eThreeSevenFolded% reverse_frame) A N 12
    base.admissible_A h12N
  have hPr12 := (eThreeSevenFolded% reverse_frame) P M 12
    base.admissible_P h12M
  simp only [Nat.reduceAdd] at hAr12 hPr12
  rw [eleventh.p_back_twelve] at hPr12
  have hAP12 := (eThreeSevenFolded% growing_emission) A N 12
    base.admissible_A h12N (by decide) base.mode_A
  simp only [Nat.reduceSub] at hAP12
  rw [base.map_AP 12 h12M,eleventh.a_lower_twelve,eleventh.a_eleven] at hAP12
  obtain ⟨ha12,hp12,har12,hpr13⟩ :=
    five_consecutive_nine_next_terminal_values
      (A 12) (P 12) (DecimalDigits.carry A (N-12))
      (DecimalDigits.carry A (N-13)) (DecimalDigits.carry P (M-13))
      ha12upper
      ((eThreeSevenFolded% port_bit) A N 12 base.admissible_A)
      ((eThreeSevenFolded% port_bit) A N 13 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 13 base.admissible_P)
      hAr12 hPr12 hAP12
  have hEr12 := (eThreeSevenFolded% reverse_frame) E L 12
    base.admissible_E h12L
  simp only [Nat.reduceAdd] at hEr12
  have hEbalance := growing_source_balance 0 8 0 (E 12)
    (DecimalDigits.carry E (L-12)) (DecimalDigits.carry E (L-13))
    (by decide) (by decide) (by decide)
    (Nat.lt_succ_of_le (base.admissible_E.2.2.1 12 h12L))
    ((eThreeSevenFolded% port_bit) E L 12 base.admissible_E)
    ((eThreeSevenFolded% port_bit) E L 13 base.admissible_E)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hEr11)
    (by simpa only [ha12,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hEA12)
    hEr12
  have hel13 : DecimalDigits.carry E 13=DecimalDigits.carry E (L-12) := by
    change SevenColumn.carry (E 12) (DecimalDigits.carry E 12)=_
    rw [eleventh.e_lower_twelve]
    exact hEbalance.2
  have hIr12 := (eThreeSevenFolded% reverse_frame) I L 12
    base.admissible_I h12L
  have hHr12 := (eThreeSevenFolded% reverse_frame) H L 12
    base.admissible_H h12L
  have hGr12 := (eThreeSevenFolded% reverse_frame) G L 12
    base.admissible_G h12L
  have hFr12 := (eThreeSevenFolded% reverse_frame) F L 12
    base.admissible_F h12L
  simp only [Nat.reduceAdd] at hIr12 hHr12 hGr12 hFr12
  rw [eleventh.i_back_twelve] at hIr12
  rw [eleventh.h_back_twelve] at hHr12
  rw [eleventh.g_back_twelve] at hGr12
  rw [eleventh.f_back_twelve] at hFr12
  have hIH12 := (eThreeSevenFolded% nongrowing_emission) I L 12
    base.admissible_I h12L base.mode_I
  have hHG12 := (eThreeSevenFolded% nongrowing_emission) H L 12
    base.admissible_H h12L base.mode_H
  have hGF12 := (eThreeSevenFolded% nongrowing_emission) G L 12
    base.admissible_G h12L base.mode_G
  have hFE12 := (eThreeSevenFolded% nongrowing_emission) F L 12
    base.admissible_F h12L base.mode_F
  simp only [Nat.reduceAdd] at hIH12 hHG12 hGF12 hFE12
  rw [base.map_IH 12 h12L,eleventh.i_lower_twelve] at hIH12
  rw [base.map_HG 12 h12L,eleventh.h_lower_twelve] at hHG12
  rw [base.map_GF 12 h12L,eleventh.g_lower_twelve] at hGF12
  rw [base.map_FE 12 h12L,eleventh.f_lower_twelve] at hFE12
  have hcases := five_consecutive_nine_twelfth_values
    (I 12) (H 12) (G 12) (F 12) (E 12)
    (DecimalDigits.carry I (L-13)) (DecimalDigits.carry H (L-13))
    (DecimalDigits.carry G (L-13)) (DecimalDigits.carry F (L-13))
    (DecimalDigits.carry E (L-12)) hi12upper
    ((eThreeSevenFolded% port_bit) I L 13 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 13 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 13 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 13 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 12 base.admissible_E)
    hIr12 hHr12 hGr12 hFr12 hIH12 hHG12 hGF12 hFE12 hEbalance.1
  have hPC12 := (eThreeSevenFolded% growing_emission) P M 12
    base.admissible_P h12M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hPC12
  rw [base.map_PC 12 h12V,eleventh.p_lower_twelve,
    eleventh.p_eleven,eleventh.p_back_twelve,hp12] at hPC12
  have hc12 : C 12=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC12
  have hcr12 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      P C M V 11 base.admissible_P base.admissible_C base.width_PC.symm h11M
      base.mode_P base.map_PC eleventh.p_eleven
      eleventh.p_lower_twelve eleventh.p_back_twelve
  have hpl13 : DecimalDigits.carry P 13=0 := by
    change SevenColumn.carry (P 12) (DecimalDigits.carry P 12)=0
    rw [hp12,eleventh.p_lower_twelve]
    all_goals decide +kernel
  have hcr13 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      P C M V 12 base.admissible_P base.admissible_C base.width_PC.symm h12M
      base.mode_P base.map_PC hp12 hpl13 hpr13
  exact {
    i_upper:=hi12upper, a_twelve:=ha12, p_twelve:=hp12, c_twelve:=hc12
    a_back_twelve:=har12, p_back_thirteen:=hpr13
    c_back_twelve:=hcr12, c_back_thirteen:=hcr13
    e_lower_thirteen:=hel13, alternatives:=hcases }


structure FifteenEThreeTwelveFiveNineContinuationFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  selected_nines : C 9=9 ∧ C 11=9
  base_columns : E 9=18 ∧ A 9=10 ∧ F 10=9 ∧ E 10=9 ∧ A 10=8
  base_reverse :
    DecimalDigits.carry G (L-10)=1 ∧ DecimalDigits.carry G (L-11)=1 ∧
    DecimalDigits.carry F (L-10)=1 ∧ DecimalDigits.carry F (L-11)=1 ∧
    DecimalDigits.carry E (L-10)=0 ∧ DecimalDigits.carry E (L-11)=0 ∧
    DecimalDigits.carry A (N-9)=1 ∧ DecimalDigits.carry A (N-10)=0
  eleventh_columns :
    I 11=13 ∧ H 11=7 ∧ G 11=15 ∧ F 11=10 ∧ E 11=0 ∧ A 11=10 ∧ P 11=9
  eleventh_middle : j 11=5 ∧ DecimalDigits.carry j (S-11)=0
  eleventh_reverse :
    DecimalDigits.carry I (L-12)=1 ∧ DecimalDigits.carry H (L-12)=0 ∧
    DecimalDigits.carry G (L-12)=0 ∧ DecimalDigits.carry F (L-12)=0 ∧
    DecimalDigits.carry A (N-11)=1 ∧ DecimalDigits.carry P (M-12)=1
  lower_twelve :
    DecimalDigits.carry j 12=0 ∧ DecimalDigits.carry I 12=1 ∧
    DecimalDigits.carry H 12=0 ∧ DecimalDigits.carry G 12=1 ∧
    DecimalDigits.carry F 12=1 ∧ DecimalDigits.carry E 12=0 ∧
    DecimalDigits.carry A 12=1 ∧ DecimalDigits.carry P 12=0
  twelfth_upper : I 12≤15
  twelfth_terminal : A 12=8 ∧ P 12=9 ∧ C 12=9
  twelfth_ports :
    DecimalDigits.carry A (N-12)=0 ∧ DecimalDigits.carry P (M-13)=1 ∧
    DecimalDigits.carry C (V-12)=0 ∧ DecimalDigits.carry C (V-13)=0 ∧
    DecimalDigits.carry E 13=DecimalDigits.carry E (L-12)
  twelfth_cases :
    (I 12=9 ∧ DecimalDigits.carry I (L-13)=1 ∧
      H 12=0 ∧ DecimalDigits.carry H (L-13)=1 ∧
      G 12=1 ∧ DecimalDigits.carry G (L-13)=0 ∧
      F 12=3 ∧ DecimalDigits.carry F (L-13)=1 ∧
      E 12=8 ∧ DecimalDigits.carry E (L-12)=0) ∨
    (I 12=10 ∧ DecimalDigits.carry I (L-13)=0 ∧
      H 12=1 ∧ DecimalDigits.carry H (L-13)=1 ∧
      G 12=3 ∧ DecimalDigits.carry G (L-13)=1 ∧
      F 12=8 ∧ DecimalDigits.carry F (L-13)=0 ∧
      E 12=17 ∧ DecimalDigits.carry E (L-12)=1)

theorem fifteen_e_three_twelve_five_consecutive_nine
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc9 : C 9=9) (hc11 : C 11=9) :
    FifteenEThreeTwelveFiveNineContinuationFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have middle := consecutive_nine_base_fields
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hc9
  have eleventh := consecutive_nine_eleventh_fields
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hc9 hc11 middle
  have twelfth := consecutive_nine_twelfth_fields
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history middle eleventh
  exact {
    previous:=history, selected_nines:=⟨hc9,hc11⟩
    base_columns:=⟨middle.e_nine,middle.a_nine,middle.f_ten,middle.e_ten,middle.a_ten⟩
    base_reverse:=⟨middle.g_back_ten,middle.g_back_eleven,
      middle.f_back_ten,middle.f_back_eleven,middle.e_back_ten,
      middle.e_back_eleven,middle.a_back_nine,middle.a_back_ten⟩
    eleventh_columns:=⟨eleventh.i_eleven,eleventh.h_eleven,eleventh.g_eleven,
      eleventh.f_eleven,eleventh.e_eleven,eleventh.a_eleven,eleventh.p_eleven⟩
    eleventh_middle:=⟨eleventh.j_eleven,eleventh.j_back_eleven⟩
    eleventh_reverse:=⟨eleventh.i_back_twelve,eleventh.h_back_twelve,
      eleventh.g_back_twelve,eleventh.f_back_twelve,
      eleventh.a_back_eleven,eleventh.p_back_twelve⟩
    lower_twelve:=⟨eleventh.j_lower_twelve,eleventh.i_lower_twelve,
      eleventh.h_lower_twelve,eleventh.g_lower_twelve,eleventh.f_lower_twelve,
      eleventh.e_lower_twelve,eleventh.a_lower_twelve,eleventh.p_lower_twelve⟩
    twelfth_upper:=twelfth.i_upper
    twelfth_terminal:=⟨twelfth.a_twelve,twelfth.p_twelve,twelfth.c_twelve⟩
    twelfth_ports:=⟨twelfth.a_back_twelve,twelfth.p_back_thirteen,
      twelfth.c_back_twelve,twelfth.c_back_thirteen,twelfth.e_lower_thirteen⟩
    twelfth_cases:=twelfth.alternatives }

#print axioms fifteen_e_three_twelve_five_consecutive_nine
end Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling
