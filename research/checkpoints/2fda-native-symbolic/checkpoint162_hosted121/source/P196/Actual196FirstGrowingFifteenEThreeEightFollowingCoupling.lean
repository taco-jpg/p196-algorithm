import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightFollowingScalar
import P196.Actual196FirstGrowingFifteenEThreeEightCoupling
import P196.Actual196FirstGrowingFifteenEThreeNinthCoupling

/-!
The selected original I7=11, I8=8 words retain both terminal eighth
alternatives. The next incoming maps bound I9 and eliminate only the two
incompatible internal port choices. Every word is the SAME retained word.
-/
namespace Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem following_indices (R K S L N M V : Nat)
    (hR : 9≤R) (hRK : R+1=K) (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    9<K ∧ 9<S ∧ 9<L ∧ 9<N ∧ 9<M ∧ 9<V := by omega

private theorem eighth_smaller_indices (L N M V : Nat)
    (hL : 9<L) (hN : 9<N) (hM : 9<M) (hV : 9<V) :
    8<L ∧ 8<N ∧ 8<M ∧ 8<V := by omega

private theorem initial_next_lower (i h H G : Nat)
    (hi : i<2) (hh : h<2)
    (hH : H=17+i) (hG : G=14+2*i+h) :
    SevenColumn.carry H 0=1 ∧ SevenColumn.carry G 0=1 := by
  have hHl : 10≤H := by omega
  have hHu : H≤18 := by omega
  have hGl : 10≤G := by omega
  have hGu : G≤18 := by omega
  exact ⟨(eThreeEightAccepted% high_column_carry) H 0 hHl hHu (by decide),
    (eThreeEightAccepted% high_column_carry) G 0 hGl hGu (by decide)⟩

private structure EighthLocalFields
    (L N M V : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  h_eight : H 8=17+DecimalDigits.carry I (L-9)
  g_eight : G 8=14+2*DecimalDigits.carry I (L-9)+DecimalDigits.carry H (L-9)
  f_eight : F 8=8+4*DecimalDigits.carry I (L-9)+
    2*DecimalDigits.carry H (L-9)+DecimalDigits.carry G (L-9)
  i_lower_nine : DecimalDigits.carry I 9=0
  h_lower_nine : DecimalDigits.carry H 9=1
  g_lower_nine : DecimalDigits.carry G 9=1
  f_lower_eight : DecimalDigits.carry F 8=1
  e_lower_eight : DecimalDigits.carry E 8=1
  a_lower_eight : DecimalDigits.carry A 8=1
  p_lower_eight : DecimalDigits.carry P 8=0
  cases : EightTerminalSourceCases (C 8) (P 8) (A 8) (E 8) (F 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry P (M-9))

private theorem eighth_local_fields
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (eight : FifteenEThreeEightFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (h8L : 8<L) (h8N : 8<N) (h8M : 8<M) (h8V : 8<V)
    (hc : C 8=9 ∨ C 8=12) :
    EighthLocalFields L N M V I H G F E A P C := by
  have hp := eight.previous
  have base := hp.previous_remaining.previous.previous.1
  have sixth := hp.previous_remaining.previous.sixth
  have em7 := (eThreeSevenPorts% e_three_seventh_emissions)
    L N M V v I H G F E A P C hp.previous_remaining hp.original_three
  have sf6 := (eThreeSevenPorts% e_three_sixth_fields)
    L N M V v I H G F E A P C hp.previous_remaining hp.original_three
  have hIback8 : DecimalDigits.carry I (L-8)=0 := by
    rcases hp.target_reverse_cases with hten | heleven
    · have hbad : (11:Nat)=10 := eight.selected_seventh.symm.trans hten.1
      cases hbad
    · exact heleven.2
  have hH7 : H 7=3 := by
    have heq := (eThreeSevenPorts% EThreeSeventhEmissions.ih) em7
    simpa only [eight.selected_seventh,hIback8,
      SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heq
  have hG7 : G 7=8 := by
    have heq := (eThreeSevenPorts% EThreeSeventhEmissions.hg) em7
    simpa only [hH7,eight.h_reverse_eight,
      SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heq
  have hF7 : F 7=17 := by
    have heq := (eThreeSevenPorts% EThreeSeventhEmissions.gf) em7
    simpa only [hG7,eight.g_reverse_eight,
      SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heq
  have hIl8 : DecimalDigits.carry I 8=1 := by
    change SevenColumn.carry (I 7) (DecimalDigits.carry I 7)=1
    rw [eight.selected_seventh,sixth.i_lower_seven]
    decide +kernel
  have hHl8 : DecimalDigits.carry H 8=0 := by
    change SevenColumn.carry (H 7) (DecimalDigits.carry H 7)=0
    rw [hH7,sixth.h_lower_seven]
    decide +kernel
  have hGl8 : DecimalDigits.carry G 8=0 := by
    change SevenColumn.carry (G 7) (DecimalDigits.carry G 7)=0
    rw [hG7,sixth.g_lower_seven]
    decide +kernel
  have hFl8 : DecimalDigits.carry F 8=1 := by
    change SevenColumn.carry (F 7) (DecimalDigits.carry F 7)=1
    rw [hF7,(eThreeSevenPorts% EThreeSixthFields.f_lower) sf6]
    decide +kernel
  have hEl8 : DecimalDigits.carry E 8=1 := by
    change SevenColumn.carry (E 7) (DecimalDigits.carry E 7)=1
    rw [eight.e_seven,(eThreeSevenPorts% EThreeSixthFields.e_lower) sf6]
    decide +kernel
  have hAl8 : DecimalDigits.carry A 8=1 := by
    change SevenColumn.carry (A 7) (DecimalDigits.carry A 7)=1
    rw [eight.a_seven,(eThreeSevenPorts% EThreeSixthFields.a_lower) sf6]
    decide +kernel
  have hPl8 : DecimalDigits.carry P 8=0 := by
    change SevenColumn.carry (P 7) (DecimalDigits.carry P 7)=0
    rw [eight.p_seven,(eThreeSevenPorts% EThreeSixthFields.p_lower) sf6]
    decide +kernel
  have hIH8 := (eThreeSevenFolded% nongrowing_emission) I L 8
    base.admissible_I h8L base.mode_I
  have hHG8 := (eThreeSevenFolded% nongrowing_emission) H L 8
    base.admissible_H h8L base.mode_H
  have hGF8 := (eThreeSevenFolded% nongrowing_emission) G L 8
    base.admissible_G h8L base.mode_G
  have hHr8 := (eThreeSevenFolded% reverse_frame) H L 8 base.admissible_H h8L
  have hGr8 := (eThreeSevenFolded% reverse_frame) G L 8 base.admissible_G h8L
  simp only [Nat.reduceAdd] at hIH8 hHG8 hGF8 hHr8 hGr8
  rw [base.map_IH 8 h8L,eight.selected_eighth,hIl8] at hIH8
  rw [base.map_HG 8 h8L,hHl8] at hHG8
  rw [base.map_GF 8 h8L,hGl8] at hGF8
  obtain ⟨hH8,_hHr8,hG8,_hGr8,hF8,_hFbound⟩ :=
    e_three_eight_first_ports
      (DecimalDigits.carry I (L-9)) (H 8) (DecimalDigits.carry H (L-9))
      (G 8) (DecimalDigits.carry G (L-9)) (F 8)
      (DecimalDigits.carry H (L-8)) (DecimalDigits.carry G (L-8))
      ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 9 base.admissible_G)
      hIH8 hHr8 hHG8 hGr8 hGF8
  have hIl9 : DecimalDigits.carry I 9=0 := by
    change SevenColumn.carry (I 8) (DecimalDigits.carry I 8)=0
    rw [eight.selected_eighth,hIl8]
    decide +kernel
  obtain ⟨hHcarry,hGcarry⟩ := initial_next_lower
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (H 8) (G 8)
    ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H) hH8 hG8
  have hHl9 : DecimalDigits.carry H 9=1 := by
    change SevenColumn.carry (H 8) (DecimalDigits.carry H 8)=1
    rw [hHl8]
    exact hHcarry
  have hGl9 : DecimalDigits.carry G 9=1 := by
    change SevenColumn.carry (G 8) (DecimalDigits.carry G 8)=1
    rw [hGl8]
    exact hGcarry
  have hFr8 := (eThreeSevenFolded% reverse_frame) F L 8 base.admissible_F h8L
  have hEr8 := (eThreeSevenFolded% reverse_frame) E L 8 base.admissible_E h8L
  have hAr8 := (eThreeSevenFolded% reverse_frame) A N 8 base.admissible_A h8N
  have hPr8 := (eThreeSevenFolded% reverse_frame) P M 8 base.admissible_P h8M
  simp only [Nat.reduceAdd] at hFr8 hEr8 hAr8 hPr8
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
  rw [base.map_EA 8 h8N,hEl8,eight.e_seven,←hEr8] at hEA8
  rw [base.map_AP 8 h8M,hAl8,eight.a_seven,←hAr8] at hAP8
  rw [base.map_PC 8 h8V,hPl8,eight.p_seven,←hPr8] at hPC8
  have hcases := e_three_eight_terminal_source_cases
    (C 8) (P 8) (A 8) (E 8) (F 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry A (N-9))
    (DecimalDigits.carry P (M-9))
    ((eThreeSevenFolded% port_bit) I L 9 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 9 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 9 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 9 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 9 base.admissible_E)
    ((eThreeSevenFolded% port_bit) A N 9 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 9 base.admissible_P)
    eight.f_eight_upper eight.e_eight_upper eight.a_eight_upper eight.p_eight_upper
    hF8 hc (hFr8.trans eight.f_reverse_eight) hFE8 hEA8 hAP8 hPC8
  exact ⟨hH8,hG8,hF8,hIl9,hHl9,hGl9,hFl8,hEl8,hAl8,hPl8,hcases⟩


private theorem zero_next_value (f r : Nat) (hr : r<2)
    (he : f=SevenColumn.lowDigit 0 1+SevenColumn.lowDigit 0 r) :
    f=1+r := by
  simp only [SevenColumn.lowDigit,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod] at he
  have hmod : r%10=r := Nat.mod_eq_of_lt (by omega)
  simpa only [hmod] using he

private theorem nine_reverse_one (r : Nat) (hr : r<2)
    (he : SevenColumn.carry 9 r=1) : r=1 := by
  have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
  exact hcarry.symm.trans he

private theorem incoming_following_fields
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (ninth : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hI7 : I 7=11) (hI8 : I 8=8)
    (h9K : 9<K) (h9S : 9<S) (h9L : 9<L) :
    j 8=13 ∧ DecimalDigits.carry j (S-8)=1 ∧
      q 8=5+9*DecimalDigits.carry q (K-8) ∧ j 9≤15 ∧ I 9≤12 := by
  have incoming := ninth.previous_ports.previous_incoming
  obtain ⟨_hqpos,_hjl,_hju,hq8,_hil,_hiu,hcases⟩ :=
    ninth.eleven_ninth hI7
  rw [hI8] at hcases
  obtain ⟨hj8,hjr8,hqshape⟩ := e_three_eight_incoming_shape
    (q 8) (j 8) (DecimalDigits.carry q (K-8)) (DecimalDigits.carry j (S-8))
    ((eThreeSevenFolded% port_bit) j S 8 incoming.j_admissible) hq8 hcases
  have hJl9 : DecimalDigits.carry j 9=1 := by
    change SevenColumn.carry (j 8) (DecimalDigits.carry j 8)=1
    rw [hj8,ninth.previous_ports.middle_lower_eight]
    decide +kernel
  have hQJ9 := (eThreeSevenFolded% growing_emission) q K 9
    incoming.q_admissible h9K (by decide) incoming.grow_q
  have hJI9 := (eThreeSevenFolded% growing_emission) j S 9
    incoming.j_admissible h9S (by decide) incoming.grow_j
  have hJr9 := (eThreeSevenFolded% reverse_frame) j S 9
    incoming.j_admissible h9S
  simp only [Nat.reduceSub,Nat.reduceAdd] at hQJ9 hJI9 hJr9
  rw [incoming.map_qj 9 h9S] at hQJ9
  rw [incoming.map_ji 9 h9L,hJl9,hj8,←hJr9] at hJI9
  obtain ⟨hjbound,hibound⟩ := e_three_eight_following_upper
    (q 8) (q 9) (j 9) (I 9) (DecimalDigits.carry q 9)
    (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
    (DecimalDigits.carry j (S-10))
    ((eThreeSevenFolded% port_bit) q K 8 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) j S 10 incoming.j_admissible)
    hqshape hQJ9 hJI9
  exact ⟨hj8,hjr8,hqshape,hjbound,hibound⟩

private theorem nine_following_values
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (eight : FifteenEThreeEightFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (localFields : EighthLocalFields L N M V I H G F E A P C)
    (h9L : 9<L) (h9N : 9<N) (h9M : 9<M) (h9V : 9<V) (h8V : 8<V)
    (selected : EightFollowingCases (C 8) (P 8) (A 8) (E 8) (F 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
      (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
      (DecimalDigits.carry E (L-9)) (DecimalDigits.carry P (M-9))
      (I 9) (H 9) (G 9) (DecimalDigits.carry I (L-10))
      (DecimalDigits.carry H (L-10)))
    (hc9 : C 8=9) :
    F 9=1+DecimalDigits.carry G (L-10) ∧
    1≤F 9 ∧ F 9≤2 ∧ 3≤E 9 ∧ E 9≤6 ∧
      E 9=2*F 9+1+DecimalDigits.carry F (L-10) ∧
      A 9=E 9+10 ∧ P 9=E 9+7 ∧ C 9=E 9+5 ∧ 9≤C 9 ∧ C 9≤11 := by
  have base := eight.previous.previous_remaining.previous.previous.1
  rcases selected with hnine | htwelve
  · obtain ⟨_hc9,hP8,hA8,hE8,hF8,_hib,_hhb,_hgb,_hfb,_heb,
      _hi9,_hir,_hh9,_hhr,hG9⟩ := hnine
    have hFl9 : DecimalDigits.carry F 9=1 := by
      change SevenColumn.carry (F 8) (DecimalDigits.carry F 8)=1
      rw [hF8,localFields.f_lower_eight]
      decide +kernel
    have hEl9 : DecimalDigits.carry E 9=1 := by
      change SevenColumn.carry (E 8) (DecimalDigits.carry E 8)=1
      rw [hE8,localFields.e_lower_eight]
      decide +kernel
    have hAl9 : DecimalDigits.carry A 9=0 := by
      change SevenColumn.carry (A 8) (DecimalDigits.carry A 8)=0
      rw [hA8,localFields.a_lower_eight]
      decide +kernel
    have hPl9 : DecimalDigits.carry P 9=0 := by
      change SevenColumn.carry (P 8) (DecimalDigits.carry P 8)=0
      rw [hP8,localFields.p_lower_eight]
      decide +kernel
    have hCr8 := (eThreeSevenFolded% reverse_frame) C V 8 base.admissible_C h8V
    simp only [Nat.reduceAdd] at hCr8
    have hCb9 : DecimalDigits.carry C (V-9)=1 :=
      nine_reverse_one (DecimalDigits.carry C (V-9))
        ((eThreeSevenFolded% port_bit) C V 9 base.admissible_C)
        (by simpa only [hc9,eight.c_reverse_eight] using hCr8)
    have hCr9 := (eThreeSevenFolded% reverse_frame) C V 9 base.admissible_C h9V
    simp only [Nat.reduceAdd] at hCr9
    have hGF9 := (eThreeSevenFolded% nongrowing_emission) G L 9
      base.admissible_G h9L base.mode_G
    simp only [Nat.reduceAdd] at hGF9
    rw [base.map_GF 9 h9L,localFields.g_lower_nine,hG9] at hGF9
    have hF9 := zero_next_value (F 9) (DecimalDigits.carry G (L-10))
      ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G) hGF9
    have hFE9 := (eThreeSevenFolded% nongrowing_emission) F L 9
      base.admissible_F h9L base.mode_F
    simp only [Nat.reduceAdd] at hFE9
    rw [base.map_FE 9 h9L,hFl9] at hFE9
    have hEr9 := (eThreeSevenFolded% reverse_frame) E L 9 base.admissible_E h9L
    have hAr9 := (eThreeSevenFolded% reverse_frame) A N 9 base.admissible_A h9N
    have hPr9 := (eThreeSevenFolded% reverse_frame) P M 9 base.admissible_P h9M
    simp only [Nat.reduceAdd] at hEr9 hAr9 hPr9
    have hEA9 := (eThreeSevenFolded% growing_emission) E L 9
      base.admissible_E h9L (by decide) base.mode_E
    have hAP9 := (eThreeSevenFolded% growing_emission) A N 9
      base.admissible_A h9N (by decide) base.mode_A
    have hPC9 := (eThreeSevenFolded% growing_emission) P M 9
      base.admissible_P h9M (by decide) base.mode_P
    simp only [Nat.reduceSub] at hEA9 hAP9 hPC9
    rw [base.map_EA 9 h9N,hEl9,hE8,←hEr9] at hEA9
    rw [base.map_AP 9 h9M,hAl9,hA8,←hAr9] at hAP9
    rw [base.map_PC 9 h9V,hPl9,hP8,←hPr9] at hPC9
    exact ⟨hF9,e_three_eight_nine_following_values
      (F 9) (E 9) (A 9) (P 9) (C 9)
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      (DecimalDigits.carry E (L-10)) (DecimalDigits.carry A (N-10))
      (DecimalDigits.carry P (M-10)) (DecimalDigits.carry C (V-10))
      ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 10 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 10 base.admissible_E)
      ((eThreeSevenFolded% port_bit) A N 10 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 10 base.admissible_P)
      ((eThreeSevenFolded% port_bit) C V 10 base.admissible_C)
      hF9 hFE9 hEA9 hAP9 hPC9 (hCr9.trans hCb9)⟩
  · have hbad : (9:Nat)=12 := hc9.symm.trans htwelve.1
    cases hbad


structure FifteenEThreeEightFollowingFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous_ninth : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n
  previous_eighth : FifteenEThreeEightFrame K S L N M V v q j I H G F E A P C
    a b c d e f g h
  terminal_eighth_cases : C 8=9 ∨ C 8=12
  following_widths : 9<K ∧ 9<S ∧ 9<L ∧ 9<N ∧ 9<M ∧ 9<V
  middle_eighth : j 8=13
  middle_reverse_eighth : DecimalDigits.carry j (S-8)=1
  source_eighth : q 8=5+9*DecimalDigits.carry q (K-8)
  middle_ninth_upper : j 9≤15
  target_ninth_upper : I 9≤12
  h_eighth : H 8=17+DecimalDigits.carry I (L-9)
  g_eighth : G 8=14+2*DecimalDigits.carry I (L-9)+DecimalDigits.carry H (L-9)
  f_eighth : F 8=8+4*DecimalDigits.carry I (L-9)+
    2*DecimalDigits.carry H (L-9)+DecimalDigits.carry G (L-9)
  eighth_port_cases : EightTerminalSourceCases (C 8) (P 8) (A 8) (E 8) (F 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry P (M-9))
  following_cases : EightFollowingCases (C 8) (P 8) (A 8) (E 8) (F 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry P (M-9))
    (I 9) (H 9) (G 9) (DecimalDigits.carry I (L-10))
    (DecimalDigits.carry H (L-10))
  nine_following : C 8=9 →
    F 9=1+DecimalDigits.carry G (L-10) ∧
    1≤F 9 ∧ F 9≤2 ∧ 3≤E 9 ∧ E 9≤6 ∧
      E 9=2*F 9+1+DecimalDigits.carry F (L-10) ∧
      A 9=E 9+10 ∧ P 9=E 9+7 ∧ C 9=E 9+5 ∧ 9≤C 9 ∧ C 9≤11

theorem fifteen_e_three_eight_following_frame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (ninth : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hI7 : I 7=11) (hI8 : I 8=8) (hc : C 8=9 ∨ C 8=12) :
    FifteenEThreeEightFollowingFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n := by
  have hp := ninth.previous_ports
  have base := hp.previous_remaining.previous.previous.1
  have incoming := hp.previous_incoming
  have eight := fifteen_e_three_eight_fields
    K S L N M V v q j I H G F E A P C a b c d e f g h hp hI7 hI8
  have widths := following_indices R K S L N M V
    ninth.ancestor_width ninth.previous_head.previous_ancestor.width_step
    incoming.width_qj incoming.width_ji
    base.width_EA base.width_AP base.width_PC
  obtain ⟨h9K,h9S,h9L,h9N,h9M,h9V⟩ := widths
  obtain ⟨h8L,h8N,h8M,h8V⟩ := eighth_smaller_indices L N M V h9L h9N h9M h9V
  have localFields := eighth_local_fields
    K S L N M V v q j I H G F E A P C a b c d e f g h eight h8L h8N h8M h8V hc
  obtain ⟨hj8,hjr8,hq8,hj9,hi9⟩ := incoming_following_fields
    R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n
      ninth hI7 hI8 h9K h9S h9L
  have hIr9 := (eThreeSevenFolded% reverse_frame) I L 9 base.admissible_I h9L
  have hHr9 := (eThreeSevenFolded% reverse_frame) H L 9 base.admissible_H h9L
  have hGr9 := (eThreeSevenFolded% reverse_frame) G L 9 base.admissible_G h9L
  have hFr9 := (eThreeSevenFolded% reverse_frame) F L 9 base.admissible_F h9L
  simp only [Nat.reduceAdd] at hIr9 hHr9 hGr9 hFr9
  have hIH9 := (eThreeSevenFolded% nongrowing_emission) I L 9
    base.admissible_I h9L base.mode_I
  have hHG9 := (eThreeSevenFolded% nongrowing_emission) H L 9
    base.admissible_H h9L base.mode_H
  have hGF9 := (eThreeSevenFolded% nongrowing_emission) G L 9
    base.admissible_G h9L base.mode_G
  simp only [Nat.reduceAdd] at hIH9 hHG9 hGF9
  rw [base.map_IH 9 h9L,localFields.i_lower_nine] at hIH9
  rw [base.map_HG 9 h9L,localFields.h_lower_nine] at hHG9
  rw [base.map_GF 9 h9L,localFields.g_lower_nine] at hGF9
  have selected := e_three_eight_following_select
    (C 8) (P 8) (A 8) (E 8) (F 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry P (M-9))
    (I 9) (H 9) (G 9) (F 9)
    (DecimalDigits.carry I (L-10)) (DecimalDigits.carry H (L-10))
    (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
    localFields.cases hi9
    ((eThreeSevenFolded% port_bit) I L 10 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 10 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 10 base.admissible_F)
    hIr9 hHr9 hGr9 hFr9 hIH9 hHG9 hGF9
  exact ⟨ninth,eight,hc,⟨h9K,h9S,h9L,h9N,h9M,h9V⟩,
    hj8,hjr8,hq8,hj9,hi9,localFields.h_eight,localFields.g_eight,
    localFields.f_eight,localFields.cases,selected,
    nine_following_values K S L N M V v q j I H G F E A P C
      a b c d e f g h eight localFields h9L h9N h9M h9V h8V selected⟩

#print axioms fifteen_e_three_eight_following_frame

end Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
