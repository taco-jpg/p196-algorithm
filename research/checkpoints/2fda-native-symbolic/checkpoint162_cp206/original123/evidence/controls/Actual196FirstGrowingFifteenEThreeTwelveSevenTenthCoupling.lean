import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar
import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling

/-!
The selected target-seven continuation uses the SAME Q/J/I and downstream
maps. All earlier records remain the first field; the next index is derived
from the retained incoming prefix and reflection.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeTwelveIncomingPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
    (`Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling ++ n.getId)))

private theorem selected_tenth_indices
    (K S L N M V u : Nat) (q : Nat → Nat)
    (hq : Admissible K q) (hK : 9<K) (hzero : q 0=9)
    (hnine : q 9=7+9*u)
    (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    10<K ∧ 10<S ∧ 10<L ∧ 10<N ∧ 10<M ∧ 10<V := by
  have hKne : K≠10 := by
    intro hK10
    have hs := hq.2.2.2.1 0 hq.1
    simp only [hK10,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hzero,hnine] at hs
    omega
  omega

private theorem selected_increment_bounds
    (j : Nat) (hj : j=9 ∨ j=10) :
    1≤j-7 ∧ j-7≤8 ∧ 7+(j-7)=j := by
  rcases hj with h9 | h10 <;> omega

structure FifteenEThreeTwelveSevenTenthFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  selected_ninth : I 9=7
  e_reverse_ten : DecimalDigits.carry E (L-10)=0
  tenth_widths : 10<K ∧ 10<S ∧ 10<L ∧ 10<N ∧ 10<M ∧ 10<V
  tenth_cases :
    (I 10=2 ∧ DecimalDigits.carry I (L-11)=0 ∧ H 10=4 ∧
      j 10=9 ∧ DecimalDigits.carry j (S-10)=0 ∧
      DecimalDigits.carry j (S-11)=0) ∨
    (I 10=4 ∧ DecimalDigits.carry I (L-11)=1 ∧ H 10=9 ∧
      j 10=10 ∧ DecimalDigits.carry j (S-10)=1)
  tail_nongrowing :
    DecimalDigits.carry H (L-11)=0 ∧ G 10=9 ∧
    DecimalDigits.carry G (L-11)=0 ∧ F 10=9 ∧
    DecimalDigits.carry F (L-11)=0 ∧ E 10=9 ∧
    DecimalDigits.carry E (L-11)=0
  terminal_tenth :
    A 10=18 ∧ P 10=10 ∧ C 10=0 ∧
    DecimalDigits.carry A (N-10)=1 ∧ DecimalDigits.carry P (M-10)=1
  source_tenth :
    q 10=j 10-7+9*DecimalDigits.carry q (K-10) ∧
    DecimalDigits.carry q 11=DecimalDigits.carry q (K-10)

theorem fifteen_e_three_twelve_seven_tenth_frame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi9 : I 9=7) (her10 : DecimalDigits.carry E (L-10)=0) :
    FifteenEThreeTwelveSevenTenthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have following := history.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h9K,h9S,h9L,h9N,h9M,_h9V⟩ := following.following_widths
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hq9 : q 9=7+9*DecimalDigits.carry q (K-9) := by
    simpa only [hi9] using history.incoming_ninth.2.2.1
  have widths := selected_tenth_indices K S L N M V
    (DecimalDigits.carry q (K-9)) q incoming.q_admissible h9K hq0 hq9
    incoming.width_qj incoming.width_ji base.width_EA base.width_AP base.width_PC
  obtain ⟨h10K,h10S,h10L,h10N,h10M,h10V⟩ := widths
  obtain ⟨hir10,hh9,hhr10,hg9,hgr10,hf9,hfr10,he9,ha9raw,hp9raw,_hterminal⟩ :=
    history.seven_ninth hi9
  have ha9 : A 9=10 := by
    simpa only [her10,Nat.add_zero] using ha9raw
  have hp9 : P 9=9 := by
    simpa only [her10,Nat.add_zero] using hp9raw
  have hj9 : j 9=12 := by
    simpa only [hi9,Nat.reduceAdd] using history.incoming_ninth.1
  have hjr9 := history.incoming_ninth.2.1
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := history.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,hp8,ha8,he8,hf8,hib9,hhb9,_hgb9,_hfb9,_hpb9,_hi4,_hi7⟩ :=
    htwelve
  have hh8 : H 8=17 := by
    rw [following.h_eighth,hib9]
    all_goals decide +kernel
  have hg8 : G 8=15 := by
    rw [following.g_eighth,hib9,hhb9]
    all_goals decide +kernel
  obtain ⟨hil9,hhl9,hgl9,hfl9,hel9,hal9,hpl9⟩ :=
    (eThreeTwelveIncomingPrior% twelve_lower_ninth_ports) L N M I H G F E A P
      base.admissible_I base.admissible_H base.admissible_G base.admissible_F
      base.admissible_E base.admissible_A base.admissible_P h9L h9N h9M
      following.previous_eighth.selected_eighth hh8 hg8 hf8 he8 ha8
      following.previous_eighth.p_seven hp8
  have hil10 : DecimalDigits.carry I 10=0 := by
    change SevenColumn.carry (I 9) (DecimalDigits.carry I 9)=0
    rw [hi9,hil9]
    all_goals decide +kernel
  have hhl10 : DecimalDigits.carry H 10=1 := by
    change SevenColumn.carry (H 9) (DecimalDigits.carry H 9)=1
    rw [hh9,hhl9]
    all_goals decide +kernel
  have hgl10 : DecimalDigits.carry G 10=1 := by
    change SevenColumn.carry (G 9) (DecimalDigits.carry G 9)=1
    rw [hg9,hgl9]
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
    rw [ha9,hal9]
    all_goals decide +kernel
  have hpl10 : DecimalDigits.carry P 10=0 := by
    change SevenColumn.carry (P 9) (DecimalDigits.carry P 9)=0
    rw [hp9,hpl9]
    all_goals decide +kernel
  have hjl10 : DecimalDigits.carry j 10=1 := by
    change SevenColumn.carry (j 9) (DecimalDigits.carry j 9)=1
    rw [hj9]
    exact (eThreeEightAccepted% high_column_carry) 12 (DecimalDigits.carry j 9)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
        9 (Nat.le_of_lt h9S)))
  have hJr9 := (eThreeSevenFolded% reverse_frame) j S 9 incoming.j_admissible h9S
  have hJr10 := (eThreeSevenFolded% reverse_frame) j S 10 incoming.j_admissible h10S
  simp only [Nat.reduceAdd] at hJr9 hJr10
  rw [hj9,hjr9] at hJr9
  have hJI10 := (eThreeSevenFolded% growing_emission) j S 10
    incoming.j_admissible h10S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI10
  rw [incoming.map_ji 10 h10L,hjl10,hj9] at hJI10
  have hiBounds := growing_output_bounds 3 1 (I 10) (j 10)
    (DecimalDigits.carry j (S-10)) (by decide)
    ((eThreeSevenFolded% port_bit) j S 10 incoming.j_admissible) hJr9 hJI10
  have hi2 : 2≤I 10 := Nat.le_of_succ_le_succ hiBounds.1
  have hIr10 := (eThreeSevenFolded% reverse_frame) I L 10 base.admissible_I h10L
  have hHr10 := (eThreeSevenFolded% reverse_frame) H L 10 base.admissible_H h10L
  have hGr10 := (eThreeSevenFolded% reverse_frame) G L 10 base.admissible_G h10L
  have hFr10 := (eThreeSevenFolded% reverse_frame) F L 10 base.admissible_F h10L
  have hEr10 := (eThreeSevenFolded% reverse_frame) E L 10 base.admissible_E h10L
  simp only [Nat.reduceAdd] at hIr10 hHr10 hGr10 hFr10 hEr10
  rw [hir10] at hIr10
  rw [hhr10] at hHr10
  rw [hgr10] at hGr10
  rw [hfr10] at hFr10
  rw [her10] at hEr10
  have hIH10 := (eThreeSevenFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  have hHG10 := (eThreeSevenFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  have hGF10 := (eThreeSevenFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  have hFE10 := (eThreeSevenFolded% nongrowing_emission) F L 10
    base.admissible_F h10L base.mode_F
  simp only [Nat.reduceAdd] at hIH10 hHG10 hGF10 hFE10
  rw [base.map_IH 10 h10L,hil10] at hIH10
  rw [base.map_HG 10 h10L,hhl10] at hHG10
  rw [base.map_GF 10 h10L,hgl10] at hGF10
  rw [base.map_FE 10 h10L,hfl10] at hFE10
  obtain ⟨hicases,hhr11,hg10,hgr11,hf10,hfr11,he10,her11⟩ :=
    twelve_seven_tenth_nongrowing (I 10) (H 10) (G 10) (F 10) (E 10)
      (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
      (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
      (DecimalDigits.carry E (L-11)) hi2
      ((eThreeSevenFolded% port_bit) I L 11 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 11 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 11 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 11 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 11 base.admissible_E)
      hIr10 hHr10 hGr10 hFr10 hEr10 hIH10 hHG10 hGF10 hFE10
  have hql10 := history.incoming_ninth.2.2.2
  have hQr9 := (eThreeSevenFolded% reverse_frame) q K 9 incoming.q_admissible h9K
  have hQr10 := (eThreeSevenFolded% reverse_frame) q K 10 incoming.q_admissible h10K
  simp only [Nat.reduceAdd] at hQr9 hQr10
  rw [hq9] at hQr9
  have hQJ10 := (eThreeSevenFolded% growing_emission) q K 10
    incoming.q_admissible h10K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ10
  rw [incoming.map_qj 10 h10S,hql10,hq9] at hQJ10
  have hjBounds := growing_output_bounds 7 (DecimalDigits.carry q (K-9))
    (j 10) (q 10) (DecimalDigits.carry q (K-10))
    ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible) hQr9 hQJ10
  have hj6 : 6≤j 10 := Nat.le_of_succ_le_succ hjBounds.1
  have hiCases : I 10=2 ∨ I 10=4 := by
    rcases hicases with htwo | hfour
    · exact Or.inl htwo.1
    · exact Or.inr hfour.1
  have hJI10' := hJI10
  rw [←hJr10] at hJI10'
  have hjCasesFull := twelve_seven_tenth_incoming
    (I 10) (j 10) (DecimalDigits.carry j (S-11))
    hiCases hj6 (incoming.j_admissible.2.2.1 10 h10S)
    ((eThreeSevenFolded% port_bit) j S 11 incoming.j_admissible) hJI10'
  rw [hJr10] at hjCasesFull
  have hjCases : j 10=9 ∨ j 10=10 := by
    rcases hjCasesFull with htwo | hfour
    · exact Or.inl htwo.2.1
    · exact Or.inr hfour.2.1
  obtain ⟨hBpos,hBsmall,hBsum⟩ := selected_increment_bounds (j 10) hjCases
  have hsourceBalance : 7+(j 10-7)=
      SevenColumn.lowDigit (q 10) (DecimalDigits.carry q (K-9))+
      SevenColumn.lowDigit (7+9*DecimalDigits.carry q (K-9))
        (DecimalDigits.carry q (K-10)) :=
    hBsum.trans hQJ10
  have hsource := growing_source_balance 7 (j 10-7)
    (DecimalDigits.carry q (K-9)) (q 10)
    (DecimalDigits.carry q (K-10)) (DecimalDigits.carry q (K-11))
    hBpos hBsmall
    ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
    (Nat.lt_succ_of_le (incoming.q_admissible.2.2.1 10 h10K))
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    hQr9 hsourceBalance hQr10
  have hql11 : DecimalDigits.carry q 11=DecimalDigits.carry q (K-10) := by
    change SevenColumn.carry (q 10) (DecimalDigits.carry q 10)=_
    rw [hql10]
    exact hsource.2
  have hAr10 := (eThreeSevenFolded% reverse_frame) A N 10 base.admissible_A h10N
  have hPr10 := (eThreeSevenFolded% reverse_frame) P M 10 base.admissible_P h10M
  simp only [Nat.reduceAdd] at hAr10 hPr10
  have hEA10 := (eThreeSevenFolded% growing_emission) E L 10
    base.admissible_E h10L (by decide) base.mode_E
  have hAP10 := (eThreeSevenFolded% growing_emission) A N 10
    base.admissible_A h10N (by decide) base.mode_A
  have hPC10 := (eThreeSevenFolded% growing_emission) P M 10
    base.admissible_P h10M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA10 hAP10 hPC10
  rw [base.map_EA 10 h10N,hel10,he9,he10,her10] at hEA10
  rw [base.map_AP 10 h10M,hal10,ha9,←hAr10] at hAP10
  rw [base.map_PC 10 h10V,hpl10,hp9,←hPr10] at hPC10
  obtain ⟨ha10,hp10,hc10,haCarry,hpCarry⟩ :=
    twelve_seven_tenth_terminal (A 10) (P 10) (C 10)
      (DecimalDigits.carry A (N-11)) (DecimalDigits.carry P (M-11))
      ((eThreeSevenFolded% port_bit) A N 11 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 11 base.admissible_P)
      hEA10 hAP10 hPC10
  refine ⟨history,hi9,her10,⟨h10K,h10S,h10L,h10N,h10M,h10V⟩,?_,
    ⟨hhr11,hg10,hgr11,hf10,hfr11,he10,her11⟩,
    ⟨ha10,hp10,hc10,hAr10.symm.trans haCarry,hPr10.symm.trans hpCarry⟩,
    ⟨hsource.1,hql11⟩⟩
  rcases hicases with ⟨hiTwo,hirZero,hhFour⟩ | ⟨hiFour,hirOne,hhNine⟩
  · rcases hjCasesFull with ⟨_hiTwo,hjNine,hjrEleven,hjrTen⟩ | ⟨hiFour,_hjTen,_hjrTen⟩
    · exact Or.inl ⟨hiTwo,hirZero,hhFour,hjNine,hjrTen,hjrEleven⟩
    · have hbad : (2:Nat)=4 := hiTwo.symm.trans hiFour
      cases hbad
  · rcases hjCasesFull with ⟨hiTwo,_hjNine,_hjrEleven,_hjrTen⟩ | ⟨_hiFour,hjTen,hjrTen⟩
    · have hbad : (2:Nat)=4 := hiTwo.symm.trans hiFour
      cases hbad
    · exact Or.inr ⟨hiFour,hirOne,hhNine,hjTen,hjrTen⟩

#print axioms fifteen_e_three_twelve_seven_tenth_frame

end Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling
