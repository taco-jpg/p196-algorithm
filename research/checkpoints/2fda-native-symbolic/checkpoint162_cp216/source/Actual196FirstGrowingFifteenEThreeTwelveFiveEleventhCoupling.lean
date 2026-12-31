import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar
import P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
import P196.GrowingZeroReverseNineTailObstruction
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
The selected I9=5 upper reverse branch retains the SAME complete incoming
frame. Both eleventh intervals survive. The two edge cases use the exact
opposite emitted-nine orientations on the SAME q-to-j map.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fivePriorScalar%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar
    (`Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar ++ n.getId)))

macro "fivePriorCoupling%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
    (`Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling ++ n.getId)))

private theorem five_twelfth_indices
    (K S L N M V a p u : Nat) (q : Nat → Nat)
    (hq : Admissible K q) (hK : 10<K) (hq0 : q 0=9)
    (hq2 : q 2=1+9*a) (hq9 : q 9=5+9*u) (hq10 : q 10=3+9*p)
    (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    12<K ∧ 12<S ∧ 12<L ∧ 12<N ∧ 12<M ∧ 12<V := by
  have hKne11 : K≠11 := by
    intro hK11
    have hs := hq.2.2.2.1 0 hq.1
    simp only [hK11,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hq0,hq10] at hs
    omega
  have hKne12 : K≠12 := by
    intro hK12
    have hs := hq.2.2.2.1 2 (by omega)
    simp only [hK12,Nat.reduceSub] at hs
    rw [hq2,hq9] at hs
    omega
  omega

private theorem nine_reverse_zero (r : Nat)
    (h : SevenColumn.carry 9 r=0) : r=0 := by
  unfold SevenColumn.carry at h
  omega

private theorem binary_one_of_not_zero (r : Nat)
    (hr : r<2) (hne : r≠0) : r=1 := by omega

private theorem three_predecessor_lower (j : Nat)
    (h : 3≤j+1) : 2≤j := by omega

private theorem low_edge_next_ports
    (K S : Nat) (q j : Nat → Nat)
    (hq : Admissible K q) (hj : Admissible S j)
    (hwidth : K+1=S) (h12K : 12<K)
    (hmap : ∀ i, i<S → nextColumns q K i=j i)
    (hmode : DecimalDigits.carry q K=1)
    (hql11 : DecimalDigits.carry q 11=DecimalDigits.carry q (K-10))
    (hemit : 2=SevenColumn.lowDigit (q 11) (DecimalDigits.carry q (K-10))+
      SevenColumn.lowDigit (3+9*DecimalDigits.carry q (K-10))
        (DecimalDigits.carry q (K-11)))
    (hreverse : SevenColumn.carry (q 11) (DecimalDigits.carry q (K-12))=
      DecimalDigits.carry q (K-11)) :
    DecimalDigits.carry q (K-10)=1 ∧ q 11=9 ∧
    DecimalDigits.carry q (K-11)=0 ∧ DecimalDigits.carry q (K-12)=0 ∧
    DecimalDigits.carry q 12=1 ∧ DecimalDigits.carry j (S-12)=1 := by
  have h11K : 11<K := Nat.lt_trans (by decide : 11<12) h12K
  obtain ⟨hp1,hq9,hz0,hr0⟩ := three_delay_low_edge_ports
    (q 11) (DecimalDigits.carry q (K-10))
    (DecimalDigits.carry q (K-11)) (DecimalDigits.carry q (K-12))
    (Nat.lt_succ_of_le (hq.2.2.1 11 h11K))
    ((eThreeSevenFolded% port_bit) q K 10 hq)
    ((eThreeSevenFolded% port_bit) q K 11 hq) hemit hreverse
  have hql12 : DecimalDigits.carry q 12=1 := by
    change SevenColumn.carry (q 11) (DecimalDigits.carry q 11)=1
    rw [hq9,hql11,hp1]
    all_goals decide +kernel
  have hjnot : DecimalDigits.carry j (S-12)≠0 := by
    intro hjzero
    exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
      q j K S 12 hq hj hwidth hmap hmode (by decide) h12K
      (by simpa only [Nat.reduceSub] using hq9) hql12 hr0 hjzero
  have hjone := binary_one_of_not_zero (DecimalDigits.carry j (S-12))
    ((eThreeSevenFolded% port_bit) j S 12 hj) hjnot
  exact ⟨hp1,hq9,hz0,hr0,hql12,hjone⟩

private theorem high_edge_next_ports
    (K S : Nat) (q j : Nat → Nat)
    (hq : Admissible K q) (hj : Admissible S j)
    (hwidth : K+1=S) (h12K : 12<K)
    (hmap : ∀ i, i<S → nextColumns q K i=j i)
    (hmode : DecimalDigits.carry q K=1)
    (hql11 : DecimalDigits.carry q 11=DecimalDigits.carry q (K-10))
    (hemit : 13=SevenColumn.lowDigit (q 11) (DecimalDigits.carry q (K-10))+
      SevenColumn.lowDigit (3+9*DecimalDigits.carry q (K-10))
        (DecimalDigits.carry q (K-11)))
    (hreverse : SevenColumn.carry (q 11) (DecimalDigits.carry q (K-12))=
      DecimalDigits.carry q (K-11)) :
    DecimalDigits.carry q (K-10)=0 ∧ q 11=9 ∧
    DecimalDigits.carry q (K-11)=1 ∧ DecimalDigits.carry q (K-12)=1 ∧
    DecimalDigits.carry q 12=0 ∧ DecimalDigits.carry j (S-12)=0 := by
  have h11K : 11<K := Nat.lt_trans (by decide : 11<12) h12K
  obtain ⟨hp0,hq9,hz1,hr1⟩ := three_delay_high_edge_ports
    (q 11) (DecimalDigits.carry q (K-10))
    (DecimalDigits.carry q (K-11)) (DecimalDigits.carry q (K-12))
    (Nat.lt_succ_of_le (hq.2.2.1 11 h11K))
    ((eThreeSevenFolded% port_bit) q K 10 hq)
    ((eThreeSevenFolded% port_bit) q K 11 hq)
    ((eThreeSevenFolded% port_bit) q K 12 hq) hemit hreverse
  have hql12 : DecimalDigits.carry q 12=0 := by
    change SevenColumn.carry (q 11) (DecimalDigits.carry q 11)=0
    rw [hq9,hql11,hp0]
    all_goals decide +kernel
  have hjzero :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      q j K S 11 hq hj hwidth.symm h11K hmode hmap hq9 hql12 hr1
  exact ⟨hp0,hq9,hz1,hr1,hql12,hjzero⟩

structure FifteenEThreeTwelveFiveEleventhFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n
  positive_terminal : 1≤C 9
  selected_ninth : I 9=5
  selected_reverse : DecimalDigits.carry I (L-10)=1
  twelfth_widths : 12<K ∧ 12<S ∧ 12<L ∧ 12<N ∧ 12<M ∧ 12<V
  tenth_values :
    q 10=3+9*DecimalDigits.carry q (K-10) ∧
    j 10=8 ∧ I 10=9 ∧ H 10=9
  lower_eleven :
    DecimalDigits.carry q 11=DecimalDigits.carry q (K-10) ∧
    DecimalDigits.carry j 11=0 ∧ DecimalDigits.carry I 11=0 ∧
    DecimalDigits.carry H 11=1
  reverse_ports :
    DecimalDigits.carry j (S-10)=0 ∧ DecimalDigits.carry I (L-11)=1 ∧
    DecimalDigits.carry H (L-10)=0 ∧ DecimalDigits.carry H (L-11)=0
  eleventh_bounds : 9≤I 11 ∧ I 11≤14 ∧ H 11≤9
  eleventh_cases :
    (2≤j 11 ∧ j 11≤6 ∧ DecimalDigits.carry j (S-11)=0 ∧ I 11=j 11+8) ∨
    (10≤j 11 ∧ j 11≤13 ∧ DecimalDigits.carry j (S-11)=1 ∧ I 11=j 11-1)
  low_edge : j 11=2 →
    DecimalDigits.carry q (K-10)=1 ∧ q 11=9 ∧
    DecimalDigits.carry q (K-11)=0 ∧ DecimalDigits.carry q (K-12)=0 ∧
    DecimalDigits.carry q 12=1 ∧ DecimalDigits.carry j (S-12)=1
  high_edge : j 11=13 →
    DecimalDigits.carry q (K-10)=0 ∧ q 11=9 ∧
    DecimalDigits.carry q (K-11)=1 ∧ DecimalDigits.carry q (K-12)=1 ∧
    DecimalDigits.carry q 12=0 ∧ DecimalDigits.carry j (S-12)=0

theorem fifteen_e_three_twelve_five_upper_reverse_eleventh
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hcpos : 1≤C 9) (hi5 : I 9=5)
    (hir1 : DecimalDigits.carry I (L-10)=1) :
    FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  have following := history.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h9K,h9S,h9L,h9N,h9M,_h9V⟩ := following.following_widths
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hq2 : q 2=1+9*a :=
    congrArg (fun xs : List Nat => xs.getD 2 0) incoming.source_seven
  have hq9 : q 9=5+9*DecimalDigits.carry q (K-9) := by
    simpa only [hi5] using history.incoming_ninth.2.2.1
  obtain ⟨h10K,h10S,h10L,_h10N,_h10M,_h10V⟩ :=
    (fivePriorCoupling% five_tenth_indices)
      K S L N M V (DecimalDigits.carry q (K-9)) q
      incoming.q_admissible h9K hq0 hq9 incoming.width_qj incoming.width_ji
      base.width_EA base.width_AP base.width_PC
  have hhr10 := (fifteen_e_three_twelve_five_reverse_restriction
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hcpos).2 hi5 hir1
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := history.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,hp8,ha8,he8,hf8,hib9,hhb9,_hgb9,_hfb9,_hpb9,_hi4,_hi7⟩ := htwelve
  have hh8 : H 8=17 := by
    simpa only [hib9,Nat.add_zero] using following.h_eighth
  have hg8 : G 8=15 := by
    simpa only [hib9,hhb9,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd]
      using following.g_eighth
  obtain ⟨hil9,hhl9,_hgl9,_hfl9,_hel9,_hal9,_hpl9⟩ :=
    (eThreeFiveIncoming% twelve_lower_ninth_ports) L N M I H G F E A P
      base.admissible_I base.admissible_H base.admissible_G base.admissible_F
      base.admissible_E base.admissible_A base.admissible_P h9L h9N h9M
      following.previous_eighth.selected_eighth hh8 hg8 hf8 he8 ha8
      following.previous_eighth.p_seven hp8
  have hIH9 := (eThreeSevenFolded% nongrowing_emission) I L 9
    base.admissible_I h9L base.mode_I
  simp only [Nat.reduceAdd] at hIH9
  rw [base.map_IH 9 h9L,hil9,hi5,hir1] at hIH9
  have hh9 : H 9=11 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH9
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
    rw [hh9,hhl9]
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
  have hJr10 := (eThreeSevenFolded% reverse_frame) j S 10 incoming.j_admissible h10S
  have hIr10 := (eThreeSevenFolded% reverse_frame) I L 10 base.admissible_I h10L
  simp only [Nat.reduceAdd,Nat.reduceSub] at hJI10 hJr10 hIr10
  rw [incoming.map_ji 10 h10L,hjl10,hj9] at hJI10
  rw [hir1] at hIr10
  obtain ⟨hj10,hi10,hjr10,hir11⟩ :=
    (fivePriorScalar% ten_delay_reverse_one_fields)
      (j 10) (I 10) (DecimalDigits.carry j (S-10))
      (DecimalDigits.carry j (S-11)) (DecimalDigits.carry I (L-11))
      hj15 ((eThreeSevenFolded% port_bit) j S 11 incoming.j_admissible)
      ((eThreeSevenFolded% port_bit) I L 11 base.admissible_I)
      hJr10 hJI10 hIr10
  have hIH10 := (eThreeSevenFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  simp only [Nat.reduceAdd] at hIH10
  rw [base.map_IH 10 h10L,hil10,hi10,hir11] at hIH10
  have hh10 : H 10=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH10
  have hHr10 := (eThreeSevenFolded% reverse_frame) H L 10 base.admissible_H h10L
  simp only [Nat.reduceAdd] at hHr10
  have hhr11 := nine_reverse_zero (DecimalDigits.carry H (L-11))
    (by simpa only [hh10,hhr10] using hHr10)
  have hQr10 := (eThreeSevenFolded% reverse_frame) q K 10 incoming.q_admissible h10K
  simp only [Nat.reduceAdd] at hQr10
  obtain ⟨hq10,hqcarry⟩ := growing_source_balance
    5 3 (DecimalDigits.carry q (K-9)) (q 10)
    (DecimalDigits.carry q (K-10)) (DecimalDigits.carry q (K-11))
    (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
    (Nat.lt_succ_of_le (incoming.q_admissible.2.2.1 10 h10K))
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    hQr9 (by simpa only [hj10,Nat.reduceAdd] using hQJ10) hQr10
  have hql11 : DecimalDigits.carry q 11=DecimalDigits.carry q (K-10) := by
    change SevenColumn.carry (q 10) (DecimalDigits.carry q 10)=
      DecimalDigits.carry q (K-10)
    simpa only [history.incoming_ninth.2.2.2] using hqcarry
  obtain ⟨h12K,h12S,h12L,h12N,h12M,h12V⟩ := five_twelfth_indices
    K S L N M V a (DecimalDigits.carry q (K-10))
    (DecimalDigits.carry q (K-9)) q incoming.q_admissible h10K hq0 hq2 hq9 hq10
    incoming.width_qj incoming.width_ji base.width_EA base.width_AP base.width_PC
  have h11K : 11<K := Nat.lt_trans (by decide : 11<12) h12K
  have h11S : 11<S := Nat.lt_trans (by decide : 11<12) h12S
  have h11L : 11<L := Nat.lt_trans (by decide : 11<12) h12L
  have hjl11 : DecimalDigits.carry j 11=0 := by
    change SevenColumn.carry (j 10) (DecimalDigits.carry j 10)=0
    rw [hj10,hjl10]
    all_goals decide +kernel
  have hil11 : DecimalDigits.carry I 11=0 := by
    change SevenColumn.carry (I 10) (DecimalDigits.carry I 10)=0
    rw [hi10,hil10]
    all_goals decide +kernel
  have hhl11 : DecimalDigits.carry H 11=1 := by
    change SevenColumn.carry (H 10) (DecimalDigits.carry H 10)=1
    rw [hh10,hhl10]
    all_goals decide +kernel
  have hQJ11 := (eThreeSevenFolded% growing_emission) q K 11
    incoming.q_admissible h11K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ11
  rw [incoming.map_qj 11 h11S,hql11,hq10] at hQJ11
  have hQr10' := hQr10
  rw [hq10] at hQr10'
  have hjbounds := growing_output_bounds 3
    (DecimalDigits.carry q (K-10)) (j 11) (q 11)
    (DecimalDigits.carry q (K-11))
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible) hQr10' hQJ11
  have hJI11 := (eThreeSevenFolded% growing_emission) j S 11
    incoming.j_admissible h11S (by decide) incoming.grow_j
  have hIH11 := (eThreeSevenFolded% nongrowing_emission) I L 11
    base.admissible_I h11L base.mode_I
  have hJr11 := (eThreeSevenFolded% reverse_frame) j S 11 incoming.j_admissible h11S
  have hIr11 := (eThreeSevenFolded% reverse_frame) I L 11 base.admissible_I h11L
  have hHr11 := (eThreeSevenFolded% reverse_frame) H L 11 base.admissible_H h11L
  have hQr11 := (eThreeSevenFolded% reverse_frame) q K 11 incoming.q_admissible h11K
  simp only [Nat.reduceAdd,Nat.reduceSub] at hJI11 hIH11 hJr11 hIr11 hHr11 hQr11
  rw [incoming.map_ji 11 h11L,hjl11,hj10] at hJI11
  rw [base.map_IH 11 h11L,hil11] at hIH11
  rw [hir11] at hIr11
  rw [hhr11] at hHr11
  obtain ⟨hi11lo,hi11hi,hh11hi,hcases⟩ := five_upper_reverse_eleventh_cases
    (j 11) (I 11) (H 11) (DecimalDigits.carry j (S-11))
    (DecimalDigits.carry j (S-12)) (DecimalDigits.carry I (L-12))
    (DecimalDigits.carry H (L-12))
    (three_predecessor_lower (j 11) hjbounds.1) hjbounds.2
    ((eThreeSevenFolded% port_bit) j S 12 incoming.j_admissible)
    ((eThreeSevenFolded% port_bit) I L 12 base.admissible_I)
    hJr11 hJI11 hIr11 hIH11 hHr11
  refine {
    previous:=history,positive_terminal:=hcpos,selected_ninth:=hi5,
    selected_reverse:=hir1,twelfth_widths:=⟨h12K,h12S,h12L,h12N,h12M,h12V⟩,
    tenth_values:=⟨hq10,hj10,hi10,hh10⟩,
    lower_eleven:=⟨hql11,hjl11,hil11,hhl11⟩,
    reverse_ports:=⟨hjr10,hir11,hhr10,hhr11⟩,
    eleventh_bounds:=⟨hi11lo,hi11hi,hh11hi⟩,eleventh_cases:=hcases,
    low_edge:=?_,high_edge:=?_}
  · intro hjtwo
    exact low_edge_next_ports K S q j incoming.q_admissible incoming.j_admissible
      incoming.width_qj h12K incoming.map_qj incoming.grow_q hql11
      (by simpa only [hjtwo] using hQJ11) hQr11
  · intro hjthirteen
    exact high_edge_next_ports K S q j incoming.q_admissible incoming.j_admissible
      incoming.width_qj h12K incoming.map_qj incoming.grow_q hql11
      (by simpa only [hjthirteen] using hQJ11) hQr11

#print axioms fifteen_e_three_twelve_five_upper_reverse_eleventh
end Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
