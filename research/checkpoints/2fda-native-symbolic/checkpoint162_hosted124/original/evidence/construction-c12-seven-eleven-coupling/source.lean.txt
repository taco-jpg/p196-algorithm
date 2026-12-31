import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar
import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling
import P196.GrowingZeroReverseNineTailObstruction

/-!
The selected seventh-ninth branch uses the accepted complete-word nine-tail
obstruction on the SAME J to I map. The surviving eleventh position retains
all original words, widths, and incoming and downstream maps.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTenthCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeTwelveTenthScalarPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar
    (`Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar ++ n.getId)))

private theorem width_successor_index
    (K S i : Nat) (hi : i<K) (hKS : K+1=S) : i+1<S := by
  omega

private theorem selected_eleventh_indices
    (K S L N M V u : Nat) (q : Nat → Nat)
    (hq : Admissible K q) (hK : 10<K) (hzero : q 0=9)
    (hten : q 10=3+9*u)
    (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    11<K ∧ 11<S ∧ 11<L ∧ 11<N ∧ 11<M ∧ 11<V := by
  have hKne : K≠11 := by
    intro hK11
    have hs := hq.2.2.2.1 0 hq.1
    simp only [hK11,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hzero,hten] at hs
    omega
  omega

structure FifteenEThreeTwelveSevenElevenFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeTwelveSevenTenthFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  selected_tenth :
    I 10=4 ∧ DecimalDigits.carry I (L-11)=1 ∧ H 10=9 ∧
      j 10=10 ∧ DecimalDigits.carry j (S-10)=1
  eleventh_widths : 11<K ∧ 11<S ∧ 11<L ∧ 11<N ∧ 11<M ∧ 11<V
  incoming_eleventh :
    j 11=8 ∧ I 11=9 ∧ DecimalDigits.carry I (L-12)=1 ∧
      DecimalDigits.carry j (S-11)=0
  nongrowing_eleventh :
    H 11=9 ∧ DecimalDigits.carry H (L-12)=0 ∧
    G 11=9 ∧ DecimalDigits.carry G (L-12)=0 ∧
    F 11=9 ∧ DecimalDigits.carry F (L-12)=0 ∧
    E 11=9 ∧ DecimalDigits.carry E (L-12)=0
  terminal_eleventh :
    A 11=18 ∧ P 11=18 ∧ C 11=10 ∧
      DecimalDigits.carry A (N-11)=1 ∧ DecimalDigits.carry P (M-11)=1
  source_eleventh :
    q 11=5+9*DecimalDigits.carry q (K-11) ∧
    DecimalDigits.carry q 12=DecimalDigits.carry q (K-11)

theorem fifteen_e_three_twelve_seven_eleven_frame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTenthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    FifteenEThreeTwelveSevenElevenFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have prior := history.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h10K,h10S,h10L,h10N,h10M,_h10V⟩ := history.tenth_widths
  have h11S := width_successor_index K S 10 h10K incoming.width_qj
  have hj9 : j 9=12 := by
    simpa only [history.selected_ninth,Nat.reduceAdd] using prior.incoming_ninth.1
  have hjl10 : DecimalDigits.carry j 10=1 := by
    change SevenColumn.carry (j 9) (DecimalDigits.carry j 9)=1
    rw [hj9]
    exact (eThreeEightAccepted% high_column_carry) 12 (DecimalDigits.carry j 9)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
        9 (Nat.le_trans (by decide : 9≤10) (Nat.le_of_lt h10S))))
  have selected :
      I 10=4 ∧ DecimalDigits.carry I (L-11)=1 ∧ H 10=9 ∧
        j 10=10 ∧ DecimalDigits.carry j (S-10)=1 := by
    rcases history.tenth_cases with htwo | hfour
    · obtain ⟨_hi10,hir11,_hh10,hj10,_hjr10,hjr11⟩ := htwo
      have hjl11 : DecimalDigits.carry j 11=1 := by
        change SevenColumn.carry (j 10) (DecimalDigits.carry j 10)=1
        rw [hj10,hjl10]
        all_goals decide +kernel
      have hprevious : j (11-1)=9 := by simpa only [Nat.reduceSub] using hj10
      exact (GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
        j I S L 11 incoming.j_admissible base.admissible_I incoming.width_ji
        incoming.map_ji incoming.grow_j (by decide) h11S
        hprevious hjl11 hjr11 hir11).elim
    · exact hfour
  obtain ⟨hi10,hir11,hh10,hj10,_hjr10⟩ := selected
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hq10 : q 10=3+9*DecimalDigits.carry q (K-10) := by
    simpa only [hj10,Nat.reduceSub] using history.source_tenth.1
  have widths := selected_eleventh_indices K S L N M V
    (DecimalDigits.carry q (K-10)) q incoming.q_admissible h10K hq0 hq10
    incoming.width_qj incoming.width_ji base.width_EA base.width_AP base.width_PC
  obtain ⟨h11K,_h11S,h11L,h11N,h11M,h11V⟩ := widths
  have hQr10 := (eThreeSevenFolded% reverse_frame) q K 10 incoming.q_admissible h10K
  have hQr11 := (eThreeSevenFolded% reverse_frame) q K 11 incoming.q_admissible h11K
  simp only [Nat.reduceAdd] at hQr10 hQr11
  rw [hq10] at hQr10
  have hQJ11 := (eThreeSevenFolded% growing_emission) q K 11
    incoming.q_admissible h11K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ11
  rw [incoming.map_qj 11 h11S,history.source_tenth.2,hq10] at hQJ11
  have hjbounds := growing_output_bounds 3 (DecimalDigits.carry q (K-10))
    (j 11) (q 11) (DecimalDigits.carry q (K-11))
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible) hQr10 hQJ11
  have hjl11 : DecimalDigits.carry j 11=1 := by
    change SevenColumn.carry (j 10) (DecimalDigits.carry j 10)=1
    rw [hj10,hjl10]
    all_goals decide +kernel
  have hJr11 := (eThreeSevenFolded% reverse_frame) j S 11 incoming.j_admissible h11S
  have hIr11 := (eThreeSevenFolded% reverse_frame) I L 11 base.admissible_I h11L
  simp only [Nat.reduceAdd] at hJr11 hIr11
  rw [hir11] at hIr11
  have hJI11 := (eThreeSevenFolded% growing_emission) j S 11
    incoming.j_admissible h11S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI11
  rw [incoming.map_ji 11 h11L,hjl11,hj10,←hJr11] at hJI11
  obtain ⟨hi11,hj11,hir12,hjCarry⟩ :=
    twelve_seven_eleven_incoming (I 11) (j 11)
      (DecimalDigits.carry I (L-12)) (DecimalDigits.carry j (S-12))
      hjbounds.2
      ((eThreeSevenFolded% port_bit) I L 12 base.admissible_I)
      ((eThreeSevenFolded% port_bit) j S 12 incoming.j_admissible) hIr11 hJI11
  have hjr11 : DecimalDigits.carry j (S-11)=0 := hJr11.symm.trans hjCarry
  have hil11 : DecimalDigits.carry I 11=0 := by
    change SevenColumn.carry (I 10) (DecimalDigits.carry I 10)=0
    rw [hi10]
    exact (eThreeEightAccepted% small_column_carry) 4 (DecimalDigits.carry I 10)
      (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded I L base.admissible_I.2.2.1
        10 (Nat.le_of_lt h10L)))
  obtain ⟨_hir10,hh9,_hhr10,hg9,_hgr10,hf9,_hfr10,he9,_ha9,_hp9,_hcases⟩ :=
    prior.seven_ninth history.selected_ninth
  have hhl10 : DecimalDigits.carry H 10=1 := by
    change SevenColumn.carry (H 9) (DecimalDigits.carry H 9)=1
    rw [hh9]
    exact (eThreeEightAccepted% high_column_carry) 14 (DecimalDigits.carry H 9)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded H L base.admissible_H.2.2.1
        9 (Nat.le_trans (by decide : 9≤10) (Nat.le_of_lt h10L))))
  have hhl11 : DecimalDigits.carry H 11=1 := by
    change SevenColumn.carry (H 10) (DecimalDigits.carry H 10)=1
    rw [hh10,hhl10]
    all_goals decide +kernel
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := prior.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,hp8,ha8,he8,hf8,hib9,hhb9,_hgb9,_hfb9,_hpb9,_hi4,_hi7⟩ :=
    htwelve
  have hh8 : H 8=17 := by
    rw [following.h_eighth,hib9]
    all_goals decide +kernel
  have hg8 : G 8=15 := by
    rw [following.g_eighth,hib9,hhb9]
    all_goals decide +kernel
  obtain ⟨_h9K,_h9S,h9L,h9N,h9M,_h9V⟩ := following.following_widths
  obtain ⟨_hil9,_hhl9,hgl9,hfl9,hel9,_hal9,_hpl9⟩ :=
    (eThreeTwelveIncomingPrior% twelve_lower_ninth_ports) L N M I H G F E A P
      base.admissible_I base.admissible_H base.admissible_G base.admissible_F
      base.admissible_E base.admissible_A base.admissible_P h9L h9N h9M
      following.previous_eighth.selected_eighth hh8 hg8 hf8 he8 ha8
      following.previous_eighth.p_seven hp8
  obtain ⟨hhr11,hg10,hgr11,hf10,hfr11,he10,her11⟩ := history.tail_nongrowing
  have hgl11 : DecimalDigits.carry G 11=1 := by
    change SevenColumn.carry (G 10) (SevenColumn.carry (G 9) (DecimalDigits.carry G 9))=1
    rw [hg10,hg9,hgl9]
    all_goals decide +kernel
  have hfl11 : DecimalDigits.carry F 11=1 := by
    change SevenColumn.carry (F 10) (SevenColumn.carry (F 9) (DecimalDigits.carry F 9))=1
    rw [hf10,hf9,hfl9]
    all_goals decide +kernel
  have hel11 : DecimalDigits.carry E 11=0 := by
    change SevenColumn.carry (E 10) (SevenColumn.carry (E 9) (DecimalDigits.carry E 9))=0
    rw [he10,he9,hel9]
    all_goals decide +kernel
  have hIH11 := (eThreeSevenFolded% nongrowing_emission) I L 11
    base.admissible_I h11L base.mode_I
  simp only [Nat.reduceAdd] at hIH11
  rw [base.map_IH 11 h11L,hi11,hil11,hir12] at hIH11
  have hh11 : H 11=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH11
  have hHr11 := (eThreeSevenFolded% reverse_frame) H L 11 base.admissible_H h11L
  have hGr11 := (eThreeSevenFolded% reverse_frame) G L 11 base.admissible_G h11L
  have hFr11 := (eThreeSevenFolded% reverse_frame) F L 11 base.admissible_F h11L
  have hEr11 := (eThreeSevenFolded% reverse_frame) E L 11 base.admissible_E h11L
  simp only [Nat.reduceAdd] at hHr11 hGr11 hFr11 hEr11
  rw [hh11,hhr11] at hHr11
  have hHG11 := (eThreeSevenFolded% nongrowing_emission) H L 11
    base.admissible_H h11L base.mode_H
  have hGF11 := (eThreeSevenFolded% nongrowing_emission) G L 11
    base.admissible_G h11L base.mode_G
  have hFE11 := (eThreeSevenFolded% nongrowing_emission) F L 11
    base.admissible_F h11L base.mode_F
  simp only [Nat.reduceAdd] at hHG11 hGF11 hFE11
  rw [base.map_HG 11 h11L,hh11,hhl11] at hHG11
  obtain ⟨hhr12,hg11⟩ :=
    (eThreeTwelveTenthScalarPrior% nine_zero_next) (G 11)
      (DecimalDigits.carry H (L-12))
      ((eThreeSevenFolded% port_bit) H L 12 base.admissible_H) hHr11 hHG11
  rw [hg11,hgr11] at hGr11
  rw [base.map_GF 11 h11L,hg11,hgl11] at hGF11
  obtain ⟨hgr12,hf11⟩ :=
    (eThreeTwelveTenthScalarPrior% nine_zero_next) (F 11)
      (DecimalDigits.carry G (L-12))
      ((eThreeSevenFolded% port_bit) G L 12 base.admissible_G) hGr11 hGF11
  rw [hf11,hfr11] at hFr11
  rw [base.map_FE 11 h11L,hf11,hfl11] at hFE11
  obtain ⟨hfr12,he11⟩ :=
    (eThreeTwelveTenthScalarPrior% nine_zero_next) (E 11)
      (DecimalDigits.carry F (L-12))
      ((eThreeSevenFolded% port_bit) F L 12 base.admissible_F) hFr11 hFE11
  have ecarry := (eThreeEightAccepted% nine_column_carry)
    (DecimalDigits.carry E (L-12))
    ((eThreeSevenFolded% port_bit) E L 12 base.admissible_E)
  have her12 : DecimalDigits.carry E (L-12)=0 := by
    rw [he11,her11,ecarry] at hEr11
    exact hEr11
  obtain ⟨ha10,hp10,_hc10,_har10,_hpr10⟩ := history.terminal_tenth
  have hal11 : DecimalDigits.carry A 11=1 := by
    change SevenColumn.carry (A 10) (DecimalDigits.carry A 10)=1
    rw [ha10]
    exact (eThreeEightAccepted% high_column_carry) 18 (DecimalDigits.carry A 10)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded A N base.admissible_A.2.2.1
        10 (Nat.le_of_lt h10N)))
  have hpl11 : DecimalDigits.carry P 11=1 := by
    change SevenColumn.carry (P 10) (DecimalDigits.carry P 10)=1
    rw [hp10]
    exact (eThreeEightAccepted% high_column_carry) 10 (DecimalDigits.carry P 10)
      (by decide) (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded P M base.admissible_P.2.2.1
        10 (Nat.le_of_lt h10M)))
  have hAr11 := (eThreeSevenFolded% reverse_frame) A N 11 base.admissible_A h11N
  have hPr11 := (eThreeSevenFolded% reverse_frame) P M 11 base.admissible_P h11M
  simp only [Nat.reduceAdd] at hAr11 hPr11
  have hEA11 := (eThreeSevenFolded% growing_emission) E L 11
    base.admissible_E h11L (by decide) base.mode_E
  have hAP11 := (eThreeSevenFolded% growing_emission) A N 11
    base.admissible_A h11N (by decide) base.mode_A
  have hPC11 := (eThreeSevenFolded% growing_emission) P M 11
    base.admissible_P h11M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA11 hAP11 hPC11
  rw [base.map_EA 11 h11N,hel11,he10,he11,her11] at hEA11
  rw [base.map_AP 11 h11M,hal11,ha10,←hAr11] at hAP11
  rw [base.map_PC 11 h11V,hpl11,hp10,←hPr11] at hPC11
  obtain ⟨ha11,hp11,hc11,haCarry,hpCarry⟩ :=
    twelve_seven_eleven_terminal (A 11) (P 11) (C 11)
      (DecimalDigits.carry A (N-12)) (DecimalDigits.carry P (M-12))
      ((eThreeSevenFolded% port_bit) A N 12 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 12 base.admissible_P) hEA11 hAP11 hPC11
  have hsourceBalance : 3+5=
      SevenColumn.lowDigit (q 11) (DecimalDigits.carry q (K-10))+
      SevenColumn.lowDigit (3+9*DecimalDigits.carry q (K-10))
        (DecimalDigits.carry q (K-11)) := by
    simpa only [hj11,Nat.reduceAdd] using hQJ11
  have hsource := growing_source_balance 3 5
    (DecimalDigits.carry q (K-10)) (q 11)
    (DecimalDigits.carry q (K-11)) (DecimalDigits.carry q (K-12))
    (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
    (Nat.lt_succ_of_le (incoming.q_admissible.2.2.1 11 h11K))
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 12 incoming.q_admissible)
    hQr10 hsourceBalance hQr11
  have hql12 : DecimalDigits.carry q 12=DecimalDigits.carry q (K-11) := by
    change SevenColumn.carry (q 11) (DecimalDigits.carry q 11)=_
    rw [history.source_tenth.2]
    exact hsource.2
  exact ⟨history,⟨hi10,hir11,hh10,hj10,_hjr10⟩,
    ⟨h11K,_h11S,h11L,h11N,h11M,h11V⟩,⟨hj11,hi11,hir12,hjr11⟩,
    ⟨hh11,hhr12,hg11,hgr12,hf11,hfr12,he11,her12⟩,
    ⟨ha11,hp11,hc11,hAr11.symm.trans haCarry,hPr11.symm.trans hpCarry⟩,
    ⟨hsource.1,hql12⟩⟩

#print axioms fifteen_e_three_twelve_seven_eleven_frame

end Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
