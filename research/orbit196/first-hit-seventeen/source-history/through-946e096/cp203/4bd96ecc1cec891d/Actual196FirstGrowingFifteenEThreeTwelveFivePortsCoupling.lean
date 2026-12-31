import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar
import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling

/-!
Restrict the two selected reverse ports on the original Q/J/I and
I/H/G/F/E/A/P maps. The tenth-index bounds follow from source reflection.
The whole previous frame and all unselected ninth alternatives remain.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeFiveIncoming%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
    (`Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling ++ n.getId)))

private theorem five_tenth_indices
    (K S L N M V u : Nat) (q : Nat → Nat)
    (hq : Admissible K q) (hK : 9<K) (hzero : q 0=9)
    (hnine : q 9=5+9*u) (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    10<K ∧ 10<S ∧ 10<L ∧ 10<N ∧ 10<M ∧ 10<V := by
  have hKne : K≠10 := by
    intro hK10
    have hs := hq.2.2.2.1 0 hq.1
    simp only [hK10,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hzero,hnine] at hs
    omega
  omega

private theorem positive_not_zero
    (c : Nat) (hc : 1≤c) (hz : c=0) : False := by omega

private theorem binary_zero_of_not_one
    (x : Nat) (hx : x<2) (hne : x≠1) : x=0 := by omega

theorem fifteen_e_three_twelve_five_double_reverse_impossible
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hcpos : 1≤C 9) (hi5 : I 9=5)
    (hir1 : DecimalDigits.carry I (L-10)=1)
    (hhr1 : DecimalDigits.carry H (L-10)=1) : False := by
  have following := history.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h9K,h9S,h9L,h9N,h9M,h9V⟩ := following.following_widths
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hq9 : q 9=5+9*DecimalDigits.carry q (K-9) := by
    simpa only [hi5] using history.incoming_ninth.2.2.1
  obtain ⟨h10K,h10S,h10L,h10N,h10M,_h10V⟩ := five_tenth_indices
    K S L N M V (DecimalDigits.carry q (K-9)) q
    incoming.q_admissible h9K hq0 hq9 incoming.width_qj incoming.width_ji
    base.width_EA base.width_AP base.width_PC
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := history.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,hp8,ha8,he8,hf8,hib9,hhb9,_hgb9,hfb9,hpb9,_hi4,_hi7⟩ := htwelve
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
  have hHG9 := (eThreeSevenFolded% nongrowing_emission) H L 9
    base.admissible_H h9L base.mode_H
  have hGF9 := (eThreeSevenFolded% nongrowing_emission) G L 9
    base.admissible_G h9L base.mode_G
  have hFE9 := (eThreeSevenFolded% nongrowing_emission) F L 9
    base.admissible_F h9L base.mode_F
  have hFr9 := (eThreeSevenFolded% reverse_frame) F L 9 base.admissible_F h9L
  simp only [Nat.reduceAdd] at hIH9 hHG9 hGF9 hFE9 hFr9
  rw [base.map_IH 9 h9L,hil9,hi5,hir1] at hIH9
  rw [base.map_HG 9 h9L,hhl9,hhr1] at hHG9
  rw [base.map_GF 9 h9L,hgl9] at hGF9
  rw [base.map_FE 9 h9L,hfl9] at hFE9
  rw [hfb9] at hFr9
  obtain ⟨hh11,hg4,_hgr0,hf9,_hfr0,he9⟩ :=
    five_double_reverse_ninth_values (H 9) (G 9) (F 9) (E 9)
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
      hIH9 hHG9 hGF9 hFE9 hFr9
  have hEr9 := (eThreeSevenFolded% reverse_frame) E L 9 base.admissible_E h9L
  have hAr9 := (eThreeSevenFolded% reverse_frame) A N 9 base.admissible_A h9N
  have hPr9 := (eThreeSevenFolded% reverse_frame) P M 9 base.admissible_P h9M
  simp only [Nat.reduceAdd] at hEr9 hAr9 hPr9
  rw [hpb9] at hPr9
  have hEA9 := (eThreeSevenFolded% growing_emission) E L 9
    base.admissible_E h9L (by decide) base.mode_E
  have hAP9 := (eThreeSevenFolded% growing_emission) A N 9
    base.admissible_A h9N (by decide) base.mode_A
  have hPC9 := (eThreeSevenFolded% growing_emission) P M 9
    base.admissible_P h9M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA9 hAP9 hPC9
  rw [base.map_EA 9 h9N,hel9,he8,←hEr9,he9] at hEA9
  rw [base.map_AP 9 h9M,hal9,ha8,←hAr9] at hAP9
  rw [base.map_PC 9 h9V,hpl9,hp8,hpb9,←hPr9] at hPC9
  obtain ⟨ha9,hp9,hterminal⟩ := nine_one_eight_nine_terminal_cases
    (A 9) (P 9) (C 9)
    (DecimalDigits.carry E (L-10)) (DecimalDigits.carry A (N-10))
    (DecimalDigits.carry P (M-10))
    ((eThreeSevenFolded% port_bit) E L 10 base.admissible_E)
    ((eThreeSevenFolded% port_bit) A N 10 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 10 base.admissible_P)
    hEA9 hAP9 hPC9 hPr9
  have hchosen : DecimalDigits.carry E (L-10)=0 ∧
      DecimalDigits.carry P (M-10)=1 := by
    rcases hterminal with hgood | hzero
    · exact ⟨hgood.1,hgood.2.1⟩
    · exact False.elim (positive_not_zero (C 9) hcpos hzero.2)
  obtain ⟨her0,hpr1⟩ := hchosen
  have ha10 : A 9=10 := by simpa only [her0,Nat.add_zero] using ha9
  have hp9' : P 9=9 := by simpa only [her0,Nat.add_zero] using hp9
  have hj9 : j 9=10 := by
    simpa only [hi5,Nat.reduceAdd] using history.incoming_ninth.1
  have hjl9 : DecimalDigits.carry j 9=1 := by
    change SevenColumn.carry (j 8) (DecimalDigits.carry j 8)=1
    rw [following.middle_eighth]
    exact (eThreeEightAccepted% high_column_carry) 13 (DecimalDigits.carry j 8)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
        8 (Nat.le_of_lt (Nat.lt_trans (by decide : 8<9) h9S))))
  have hjl10 : DecimalDigits.carry j 10=1 := by
    change SevenColumn.carry (j 9) (DecimalDigits.carry j 9)=1
    rw [hj9,hjl9]
    all_goals decide +kernel
  have hil10 : DecimalDigits.carry I 10=0 := by
    change SevenColumn.carry (I 9) (DecimalDigits.carry I 9)=0
    rw [hi5,hil9]
    all_goals decide +kernel
  have hhl10 : DecimalDigits.carry H 10=1 := by
    change SevenColumn.carry (H 9) (DecimalDigits.carry H 9)=1
    rw [hh11,hhl9]
    all_goals decide +kernel
  have hgl10 : DecimalDigits.carry G 10=0 := by
    change SevenColumn.carry (G 9) (DecimalDigits.carry G 9)=0
    rw [hg4,hgl9]
    all_goals decide +kernel
  have hfl10 : DecimalDigits.carry F 10=1 := by
    change SevenColumn.carry (F 9) (DecimalDigits.carry F 9)=1
    rw [hf9,hfl9]
    all_goals decide +kernel
  have hel10 : DecimalDigits.carry E 10=0 := by
    change SevenColumn.carry (E 9) (DecimalDigits.carry E 9)=0
    rw [he9,hel9]
    all_goals decide +kernel
  have hal10 : DecimalDigits.carry A 10=1 := by
    change SevenColumn.carry (A 9) (DecimalDigits.carry A 9)=1
    rw [ha10,hal9]
    all_goals decide +kernel
  have hQr9 := (eThreeSevenFolded% reverse_frame) q K 9 incoming.q_admissible h9K
  simp only [Nat.reduceAdd] at hQr9
  rw [hq9] at hQr9
  have hQJ10 := (eThreeSevenFolded% growing_emission) q K 10
    incoming.q_admissible h10K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ10
  rw [incoming.map_qj 10 h10S,history.incoming_ninth.2.2.2,hq9] at hQJ10
  have hj15 : j 10≤15 :=
    (growing_output_bounds 5 (DecimalDigits.carry q (K-9)) (j 10) (q 10)
      (DecimalDigits.carry q (K-10))
      ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
      ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
      hQr9 hQJ10).2
  have hJI10 := (eThreeSevenFolded% growing_emission) j S 10
    incoming.j_admissible h10S (by decide) incoming.grow_j
  have hIH10 := (eThreeSevenFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  have hHG10 := (eThreeSevenFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  have hGF10 := (eThreeSevenFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  have hFE10 := (eThreeSevenFolded% nongrowing_emission) F L 10
    base.admissible_F h10L base.mode_F
  have hEA10 := (eThreeSevenFolded% growing_emission) E L 10
    base.admissible_E h10L (by decide) base.mode_E
  have hAP10 := (eThreeSevenFolded% growing_emission) A N 10
    base.admissible_A h10N (by decide) base.mode_A
  simp only [Nat.reduceAdd,Nat.reduceSub] at hJI10 hIH10 hHG10 hGF10 hFE10 hEA10 hAP10
  rw [incoming.map_ji 10 h10L,hjl10,hj9] at hJI10
  rw [base.map_IH 10 h10L,hil10] at hIH10
  rw [base.map_HG 10 h10L,hhl10] at hHG10
  rw [base.map_GF 10 h10L,hgl10] at hGF10
  rw [base.map_FE 10 h10L,hfl10] at hFE10
  rw [base.map_EA 10 h10N,hel10,he9,her0] at hEA10
  rw [base.map_AP 10 h10M,hal10,ha10] at hAP10
  have hJr10 := (eThreeSevenFolded% reverse_frame) j S 10 incoming.j_admissible h10S
  have hIr10 := (eThreeSevenFolded% reverse_frame) I L 10 base.admissible_I h10L
  have hHr10 := (eThreeSevenFolded% reverse_frame) H L 10 base.admissible_H h10L
  have hAr10 := (eThreeSevenFolded% reverse_frame) A N 10 base.admissible_A h10N
  have hPr10 := (eThreeSevenFolded% reverse_frame) P M 10 base.admissible_P h10M
  simp only [Nat.reduceAdd] at hJr10 hIr10 hHr10 hAr10 hPr10
  rw [hir1] at hIr10
  rw [hhr1] at hHr10
  rw [hpr1] at hPr10
  have _hp9_preserved := hp9'
  exact five_double_reverse_tenth_impossible
    (j 10) (I 10) (H 10) (G 10) (F 10) (E 10) (A 10) (P 10)
    (DecimalDigits.carry j (S-10)) (DecimalDigits.carry j (S-11))
    (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
    (DecimalDigits.carry A (N-10)) (DecimalDigits.carry A (N-11))
    (DecimalDigits.carry P (M-11)) hj15
    ((eThreeSevenFolded% port_bit) j S 11 incoming.j_admissible)
    ((eThreeSevenFolded% port_bit) I L 11 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 11 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 11 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 11 base.admissible_F)
    ((eThreeSevenFolded% port_bit) A N 11 base.admissible_A)
    ((eThreeSevenFolded% port_bit) P M 11 base.admissible_P)
    hJr10 hJI10 hIr10 hIH10 hHr10 hHG10 hGF10 hFE10 hEA10 hAr10 hAP10 hPr10

theorem fifteen_e_three_twelve_five_reverse_restriction
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hcpos : 1≤C 9) :
    FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    (I 9=5 → DecimalDigits.carry I (L-10)=1 →
      DecimalDigits.carry H (L-10)=0) := by
  refine ⟨history,?_⟩
  intro hi5 hir1
  have base := history.previous.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  apply binary_zero_of_not_one (DecimalDigits.carry H (L-10))
    ((eThreeSevenFolded% port_bit) H L 10 base.admissible_H)
  intro hhr1
  exact fifteen_e_three_twelve_five_double_reverse_impossible
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hcpos hi5 hir1 hhr1

#print axioms fifteen_e_three_twelve_five_double_reverse_impossible
#print axioms fifteen_e_three_twelve_five_reverse_restriction
end Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
