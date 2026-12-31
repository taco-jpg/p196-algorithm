import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenTenAncestor
import P196.Actual196C2BOneFourteenEightTerminalObstruction

/-!
The selected Q8=10, c=0,d=1,Q-back-nine=0 arm cannot have I9=17.
The complete retained R/Q/J/I and I/H/G/F/E/A/P/C maps are used.
The hypothetical arm forces C7=14,C8=8, which conflicts with the SAME
original successor history and S5=8. The I9=18 alternative is retained.
Accepted folded emissions and original fixed-prefix carry extraction are
reused without independent credit. No inverse search is used.
-/
namespace Actual196FirstGrowingFifteenEThreeTenTenSeventeenExcluded

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenTenAncestor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem ten_reverse_zero_scalar
    (q10 j10 qb jb : Nat) (hq : q10≤18) (hqb : qb<2)
    (hQ : SevenColumn.carry q10 qb=1)
    (hJ : SevenColumn.carry j10 jb=0)
    (hemit : j10=SevenColumn.lowDigit q10 0+SevenColumn.lowDigit 8 1) :
    q10=10 ∧ j10=9 ∧ jb=0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceMod] at hQ hJ hemit
  omega

private theorem seventeen_incoming_tenth
    (K S L : Nat) (q j I : Nat → Nat)
    (a b c d e f g h : Nat)
    (incoming : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (hK : 10<K)
    (hq9 : q 9=8) (hql9 : DecimalDigits.carry q 9=1)
    (hqb10 : DecimalDigits.carry q (K-10)=1)
    (hj8 : j 8=8) (hjl8 : DecimalDigits.carry j 8=1)
    (hj9 : j 9=9) (hjb9 : DecimalDigits.carry j (S-9)=0) :
    q 10=10 ∧ j 10=9 ∧ I 10=18 := by
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have hJr9 := (eThreeFolded% reverse_frame) j S 9
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJr9
  rw [hj9,hjb9] at hJr9
  have hjb10 : DecimalDigits.carry j (S-10)=0 := by
    unfold SevenColumn.carry at hJr9
    omega
  have hql10 : DecimalDigits.carry q 10=0 := by
    change (q 9+DecimalDigits.carry q 9)/10=0
    rw [hq9,hql9]
  have hQr10 := (eThreeFolded% reverse_frame) q K 10 incoming.q_admissible hK
  have hJr10 := (eThreeFolded% reverse_frame) j S 10
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hQr10 hJr10
  rw [hqb10] at hQr10
  rw [hjb10] at hJr10
  have hQJ10 := (eThreeFolded% growing_emission)
    q K 10 incoming.q_admissible hK (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ10
  rw [incoming.map_qj 10 (by omega),hql10,hq9,hqb10] at hQJ10
  obtain ⟨hq10,hj10,_hjb11⟩ := ten_reverse_zero_scalar
    (q 10) (j 10) (DecimalDigits.carry q (K-11))
    (DecimalDigits.carry j (S-11))
    (incoming.q_admissible.2.2.1 10 hK)
    ((eThreeFolded% port_bit) q K 11 incoming.q_admissible)
    hQr10 hJr10 hQJ10
  have hjl9 : DecimalDigits.carry j 9=0 := by
    change (j 8+DecimalDigits.carry j 8)/10=0
    rw [hj8,hjl8]
  have hjl10 : DecimalDigits.carry j 10=0 := by
    change (j 9+DecimalDigits.carry j 9)/10=0
    rw [hj9,hjl9]
  have hJI10 := (eThreeFolded% growing_emission)
    j S 10 incoming.j_admissible (by omega) (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI10
  rw [incoming.map_ji 10 (by omega),hj10,hjl10,hj9,hjb10] at hJI10
  have hi10 : I 10=18 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hJI10
  exact ⟨hq10,hj10,hi10⟩

private theorem seventeen_downstream_terminal
    (K S L N M V v : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (ports : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (hL : 10<L)
    (hi7 : I 7=10) (hi8 : I 8=11) (hi9 : I 9=17) (hi10 : I 10=18)
    (hh8 : H 8=4) (hg8 : G 8=9)
    (hgb8 : DecimalDigits.carry G (L-8)=1)
    (hgb9 : DecimalDigits.carry G (L-9)=1) :
    H 9=16 ∧ G 9=13 ∧ F 9=7 ∧ E 9=16 ∧ C 7=14 ∧ C 8=8 := by
  have base := ports.previous_remaining.previous.previous.1
  have hLN := base.width_EA
  have hNM := base.width_AP
  have hMV := base.width_PC
  obtain ⟨_hh7,hg7,hf7,he7,ha7,hp7,hc7⟩ := ports.ten_tail hi7
  rw [hgb8] at hf7 he7 ha7 hp7 hc7
  simp only [Nat.reduceMul,Nat.reduceAdd] at hf7 he7 ha7 hp7 hc7
  have hil9 : DecimalDigits.carry I 9=1 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 8 (by omega)
    change (I 8+DecimalDigits.carry I 8)/10=1
    rw [hi8]
    omega
  have hil10 : DecimalDigits.carry I 10=1 := by
    change (I 9+DecimalDigits.carry I 9)/10=1
    rw [hi9,hil9]
  have hIr10 := (eThreeFolded% reverse_frame) I L 10
    base.admissible_I (by omega)
  simp only [Nat.reduceAdd] at hIr10
  rw [hi10] at hIr10
  have hib11 := (eThreeFolded% port_bit) I L 11 base.admissible_I
  have hib10 : DecimalDigits.carry I (L-10)=1 := by
    unfold SevenColumn.carry at hIr10
    omega
  have hIH9 := (eThreeFolded% nongrowing_emission) I L 9
    base.admissible_I (by omega) base.mode_I
  simp only [Nat.reduceAdd] at hIH9
  rw [base.map_IH 9 (by omega),hi9,hil9,hib10] at hIH9
  have hh9 : H 9=16 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hIH9
  have hIH10 := (eThreeFolded% nongrowing_emission) I L 10
    base.admissible_I (by omega) base.mode_I
  simp only [Nat.reduceAdd] at hIH10
  rw [base.map_IH 10 (by omega),hi10,hil10] at hIH10
  have hh10 : 17≤H 10 ∧ H 10≤18 := by
    unfold SevenColumn.lowDigit at hIH10
    omega
  have hHr10 := (eThreeFolded% reverse_frame) H L 10
    base.admissible_H (by omega)
  simp only [Nat.reduceAdd] at hHr10
  have hhb11 := (eThreeFolded% port_bit) H L 11 base.admissible_H
  have hhb10 : DecimalDigits.carry H (L-10)=1 := by
    unfold SevenColumn.carry at hHr10
    omega
  have hhl9 : DecimalDigits.carry H 9=0 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 8 (by omega)
    change (H 8+DecimalDigits.carry H 8)/10=0
    rw [hh8]
    omega
  have hhl10 : DecimalDigits.carry H 10=1 := by
    change (H 9+DecimalDigits.carry H 9)/10=1
    rw [hh9,hhl9]
  have hHG9 := (eThreeFolded% nongrowing_emission) H L 9
    base.admissible_H (by omega) base.mode_H
  simp only [Nat.reduceAdd] at hHG9
  rw [base.map_HG 9 (by omega),hh9,hhl9,hhb10] at hHG9
  have hg9 : G 9=13 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hHG9
  have hHG10 := (eThreeFolded% nongrowing_emission) H L 10
    base.admissible_H (by omega) base.mode_H
  simp only [Nat.reduceAdd] at hHG10
  rw [base.map_HG 10 (by omega),hhl10] at hHG10
  have hg10 : 15≤G 10 ∧ G 10≤18 := by
    unfold SevenColumn.lowDigit at hHG10
    omega
  have hGr10 := (eThreeFolded% reverse_frame) G L 10
    base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr10
  have hgb11 := (eThreeFolded% port_bit) G L 11 base.admissible_G
  have hgb10 : DecimalDigits.carry G (L-10)=1 := by
    unfold SevenColumn.carry at hGr10
    omega
  have hgl8 : DecimalDigits.carry G 8=0 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 7 (by omega)
    change (G 7+DecimalDigits.carry G 7)/10=0
    rw [hg7]
    omega
  have hgl9 : DecimalDigits.carry G 9=0 := by
    change (G 8+DecimalDigits.carry G 8)/10=0
    rw [hg8,hgl8]
  have hgl10 : DecimalDigits.carry G 10=1 := by
    change (G 9+DecimalDigits.carry G 9)/10=1
    rw [hg9,hgl9]
  have hGF8 := (eThreeFolded% nongrowing_emission) G L 8
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF8
  rw [base.map_GF 8 (by omega),hg8,hgl8,hgb9] at hGF8
  have hf8 : F 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hGF8
  have hGF9 := (eThreeFolded% nongrowing_emission) G L 9
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF9
  rw [base.map_GF 9 (by omega),hg9,hgl9,hgb10] at hGF9
  have hf9 : F 9=7 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hGF9
  have hGF10 := (eThreeFolded% nongrowing_emission) G L 10
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF10
  rw [base.map_GF 10 (by omega),hgl10] at hGF10
  have hf10 : 11≤F 10 ∧ F 10≤18 := by
    unfold SevenColumn.lowDigit at hGF10
    omega
  have hFr10 := (eThreeFolded% reverse_frame) F L 10
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr10
  have hfb11 := (eThreeFolded% port_bit) F L 11 base.admissible_F
  have hfb10 : DecimalDigits.carry F (L-10)=1 := by
    unfold SevenColumn.carry at hFr10
    omega
  have hFr9 := (eThreeFolded% reverse_frame) F L 9
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr9
  rw [hf9,hfb10] at hFr9
  have hfb9 : DecimalDigits.carry F (L-9)=0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hFr9.symm
  have hFr8 := (eThreeFolded% reverse_frame) F L 8
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr8
  rw [hf8,hfb9] at hFr8
  have hfb8 : DecimalDigits.carry F (L-8)=0 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hFr8.symm
  rw [hfb8] at he7 ha7 hp7 hc7
  simp only [Nat.add_zero] at he7 ha7 hp7 hc7
  have hfl8 : DecimalDigits.carry F 8=1 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 7 (by omega)
    change (F 7+DecimalDigits.carry F 7)/10=1
    rw [hf7]
    omega
  have hfl9 : DecimalDigits.carry F 9=1 := by
    change (F 8+DecimalDigits.carry F 8)/10=1
    rw [hf8,hfl8]
  have hFE8 := (eThreeFolded% nongrowing_emission) F L 8
    base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hFE8
  rw [base.map_FE 8 (by omega),hf8,hfl8,hfb9] at hFE8
  have he8 : E 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hFE8
  have hFE9 := (eThreeFolded% nongrowing_emission) F L 9
    base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hFE9
  rw [base.map_FE 9 (by omega),hf9,hfl9,hfb10] at hFE9
  have he9 : E 9=16 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hFE9
  have hEr9 := (eThreeFolded% reverse_frame) E L 9
    base.admissible_E (by omega)
  simp only [Nat.reduceAdd] at hEr9
  rw [he9] at hEr9
  have heb10 := (eThreeFolded% port_bit) E L 10 base.admissible_E
  have heb9 : DecimalDigits.carry E (L-9)=1 := by
    unfold SevenColumn.carry at hEr9
    omega
  have hEr8 := (eThreeFolded% reverse_frame) E L 8
    base.admissible_E (by omega)
  simp only [Nat.reduceAdd] at hEr8
  rw [he8,heb9] at hEr8
  have heb8 : DecimalDigits.carry E (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hEr8.symm
  have hel8 : DecimalDigits.carry E 8=0 := by
    have hb := DecimalDigits.carry_bounded E L base.admissible_E.2.2.1 7 (by omega)
    change (E 7+DecimalDigits.carry E 7)/10=0
    rw [he7]
    omega
  have hel9 : DecimalDigits.carry E 9=0 := by
    change (E 8+DecimalDigits.carry E 8)/10=0
    rw [he8,hel8]
  have hEA8 := (eThreeFolded% growing_emission) E L 8
    base.admissible_E (by omega) (by decide) base.mode_E
  simp only [Nat.reduceSub] at hEA8
  rw [base.map_EA 8 (by omega),he8,hel8,he7,heb8] at hEA8
  have ha8 : A 8=13 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hEA8
  have hEA9 := (eThreeFolded% growing_emission) E L 9
    base.admissible_E (by omega) (by decide) base.mode_E
  simp only [Nat.reduceSub] at hEA9
  rw [base.map_EA 9 (by omega),he9,hel9,he8,heb9] at hEA9
  have ha9 : A 9=6 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hEA9
  have hAr9 := (eThreeFolded% reverse_frame) A N 9
    base.admissible_A (by omega)
  simp only [Nat.reduceAdd] at hAr9
  rw [ha9] at hAr9
  have hab10 := (eThreeFolded% port_bit) A N 10 base.admissible_A
  have hab9 : DecimalDigits.carry A (N-9)=0 := by
    unfold SevenColumn.carry at hAr9
    omega
  have hAr8 := (eThreeFolded% reverse_frame) A N 8
    base.admissible_A (by omega)
  simp only [Nat.reduceAdd] at hAr8
  rw [ha8,hab9] at hAr8
  have hab8 : DecimalDigits.carry A (N-8)=1 := by
    simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hAr8.symm
  have hal8 : DecimalDigits.carry A 8=0 := by
    have hb := DecimalDigits.carry_bounded A N base.admissible_A.2.2.1 7 (by omega)
    change (A 7+DecimalDigits.carry A 7)/10=0
    rw [ha7]
    omega
  have hAP8 := (eThreeFolded% growing_emission) A N 8
    base.admissible_A (by omega) (by decide) base.mode_A
  simp only [Nat.reduceSub] at hAP8
  rw [base.map_AP 8 (by omega),ha8,hal8,ha7,hab8] at hAP8
  have hp8 : P 8=10 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hAP8
  have hPr8 := (eThreeFolded% reverse_frame) P M 8
    base.admissible_P (by omega)
  simp only [Nat.reduceAdd] at hPr8
  rw [hp8] at hPr8
  have hpb9 := (eThreeFolded% port_bit) P M 9 base.admissible_P
  have hpb8 : DecimalDigits.carry P (M-8)=1 := by
    unfold SevenColumn.carry at hPr8
    omega
  have hpl8 : DecimalDigits.carry P 8=0 := by
    have hb := DecimalDigits.carry_bounded P M base.admissible_P.2.2.1 7 (by omega)
    change (P 7+DecimalDigits.carry P 7)/10=0
    rw [hp7]
    omega
  have hPC8 := (eThreeFolded% growing_emission) P M 8
    base.admissible_P (by omega) (by decide) base.mode_P
  simp only [Nat.reduceSub] at hPC8
  rw [base.map_PC 8 (by omega),hp8,hpl8,hp7,hpb8] at hPC8
  have hc8 : C 8=8 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using hPC8
  exact ⟨hh9,hg9,hf9,he9,hc7,hc8⟩

theorem ten_ten_seventeen_terminal_columns
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hR : 11≤R) (hi7 : I 7=10) (hi9 : I 9=17)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (ancestor : TenTenAncestorCases c d (I 9) r q R K)
    (hj8 : j 8=8) (hc : c=0) (hd : d=1)
    (hqb9 : DecimalDigits.carry q (K-9)=0)
    (hgb8 : DecimalDigits.carry G (L-8)=1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    q 10=10 ∧ j 10=9 ∧ I 10=18 ∧ H 9=16 ∧ G 9=13 ∧
      F 9=7 ∧ E 9=16 ∧ C 6=9 ∧ C 7=14 ∧ C 8=8 := by
  have ports := history.previous_ports
  have pair := ports.previous_incoming
  have hRK := history.previous_head.previous_ancestor.width_step
  have hKS := pair.width_qj
  have hSL := pair.width_ji
  have hql9 := ancestor.2.2.1
  have hQ : q 9=8 ∧ DecimalDigits.carry q (K-10)=1 := by
    rcases ancestor.2.2.2 with h00 | h01 | h10
    · have hbad := h00.2.1
      omega
    · have fields := h01.2.2.2.2.2.2 hqb9
      exact ⟨fields.1,fields.2.2.2.2.2.2.2.2⟩
    · have hbad := h10.1
      omega
  have hJ : j 9=9 ∧ DecimalDigits.carry j (S-9)=0 := by
    rcases incoming with first | second
    · rcases first.2.2.2 with h14 | h16 | h17 | h18
      · have hbad := h14.1
        omega
      · have hbad := h16.1
        omega
      · exact ⟨h17.2.1,h17.2.2⟩
      · have hbad := h18.1
        omega
    · have hbad := second.1
      omega
  have sharp := (history.ten_nongrowing hi7).2.2.2 hgb8
  obtain ⟨hq10,hj10,hi10⟩ := seventeen_incoming_tenth K S L q j I
    a b c d e f g h pair (by omega) hQ.1 hql9 hQ.2 hj8
    ports.middle_lower_eight hJ.1 hJ.2
  obtain ⟨hh9,hg9,hf9,he9,hc7,hc8⟩ := seventeen_downstream_terminal
    K S L N M V v q j I H G F E A P C a b c d e f g h ports
    (by omega) hi7 sharp.1 hi9 hi10 sharp.2.2.1
    sharp.2.2.2.2.1 hgb8 sharp.2.2.2.2.2
  have hc6 : C 6=9 := by
    simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
  exact ⟨history,hq10,hj10,hi10,hh9,hg9,hf9,he9,hc6,hc7,hc8⟩

def FifteenTenTenZeroBackActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∃ j S q K ba bb bc bd be bf bg bh,
    Canonical (orbit 196 (tI-1)) j S ∧
    Canonical (orbit 196 ((tI-1)-1)) q K ∧
    14≤S ∧ 13≤K ∧ tI-1<tI ∧ (tI-1)-1<tI-1 ∧
    S+1=L ∧ K+1=S ∧
    nextWidth (columnSum j S) S=L ∧
    nextWidth (columnSum q K) K=S ∧
    (∀ k, k<L → nextColumns (columnSum j S) S k=columnSum i L k) ∧
    (∀ k, k<S → nextColumns (columnSum q K) K k=columnSum j S k) ∧
    DecimalDigits.carry (columnSum j S) S=1 ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    FifteenTwoGrowingFrame K S L
      (columnSum q K) (columnSum j S) (columnSum i L) ba bb bc bd be bf bg bh ∧
    FifteenHeadEighteenActualExtension ((tI-1)-1) K S L
      q j i ba bb bc bd be bf bg bh ∧
    FifteenEThreePortsFrame K S L N M V v
      (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh ∧
    ∃ r R x y z v0 w n,
      Canonical (orbit 196 (((tI-1)-1)-1)) r R ∧ 12≤R ∧
      ((tI-1)-1)-1<(tI-1)-1 ∧
      R+1=K ∧ nextWidth (columnSum r R) R=K ∧
      (∀ k, k<K → nextColumns (columnSum r R) R k=columnSum q K k) ∧
      DecimalDigits.carry (columnSum r R) R=1 ∧
      FifteenHeadEighteenNextFrame R K S L
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        ba bb bc bd be bf bg bh x y z v0 w n ∧
      (bc=0 → bd=0 → w=0 → y+v0=1) ∧
      FifteenEThreeNinthFrame R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n ∧
      TenEightIncomingCases (columnSum i L 9)
        (columnSum q K 8) (columnSum q K 9) (columnSum j S 8) (columnSum j S 9)
        (DecimalDigits.carry (columnSum q K) (K-8))
        (DecimalDigits.carry (columnSum q K) (K-9))
        (DecimalDigits.carry (columnSum j S) (S-9)) ∧
      (columnSum j S 8=8 → columnSum q K 8≠1 →
        TenTenAncestorCases bc bd (columnSum i L 9)
          (columnSum r R) (columnSum q K) R K) ∧
      (columnSum j S 8=8 → columnSum q K 8≠1 → bc=0 → bd=1 →
        DecimalDigits.carry (columnSum q K) (K-9)=0 → columnSum i L 9=18)

theorem refine_ten_ten_zero_back_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenTenTenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenTenTenAncestorActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenZeroBackActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming,tightened⟩ := history.2
  have ninthActual : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
    ⟨saved.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
      hgrowj,hgrowq,frame,extension,ports,
      r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
      hgrowr,head,guard,ninth⟩
  obtain ⟨_savedNinth,_hi8,_hib9,_hh8,_hhb9,hg8,hgb9,_hs6,_lastR⟩ :=
    actual_ten_terminal_eight_next
      t tI L N M V K0 W0 v i h g f e a p c s ninthActual hi7 hs5
  have base := ports.previous_remaining.previous.previous.1
  have hGr8 := (eThreeFolded% reverse_frame) (columnSum g L) L 8
    base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr8
  rw [hg8,hgb9] at hGr8
  have hgb8 : DecimalDigits.carry (columnSum g L) (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hGr8.symm
  have selected :
      columnSum j S 8=8 → columnSum q K 8≠1 → bc=0 → bd=1 →
      DecimalDigits.carry (columnSum q K) (K-9)=0 → columnSum i L 9=18 := by
    intro hj8 hq8ne hc hd hqb9
    have ancestor := tightened hj8 hq8ne
    have hq9 : columnSum q K 9=8 := by
      rcases ancestor.2.2.2 with h00 | h01 | h10
      · have hbad := h00.2.1
        omega
      · exact (h01.2.2.2.2.2.2 hqb9).1
      · have hbad := h10.1
        omega
    have hI : columnSum i L 9=17 ∨ columnSum i L 9=18 := by
      rcases incoming with first | second
      · have relation := first.2.2.1
        rw [hq9,hqb9] at relation
        rcases first.2.2.2 with h14 | h16 | h17 | h18
        · have hj9 := h14.2.1
          omega
        · have hj9 := h16.2.1
          omega
        · exact Or.inl h17.1
        · exact Or.inr h18.1
      · have hbad := second.1
        omega
    rcases hI with hi17 | hi18
    · obtain ⟨_frame,_q10,_j10,_i10,_h9,_g9,_f9,_e9,hc6,hc7,hc8⟩ :=
        ten_ten_seventeen_terminal_columns R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n ninth
          (by omega) hi7 hi17 incoming ancestor hj8 hc hd hqb9 hgb8
      exact False.elim
        (Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible
          t L N M V K0 W0 v e a p c s saved.1.1 saved.1.2.1
          ports.previous_remaining.previous.sixth.original_v_zero
          hc6 hc7 hc8 hs5)
    · exact hi18
  exact ⟨saved,saved.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming,tightened,selected⟩

theorem refine_ten_terminal_eight_zero_back_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenZeroBackActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have old := (refine_ten_terminal_eight_ten_ancestor_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  exact ⟨history,(refine_ten_ten_zero_back_actual
    t tI L N M V K0 W0 v i h g f e a p c s old hi7 hs5).2⟩

#print axioms ten_ten_seventeen_terminal_columns
#print axioms refine_ten_ten_zero_back_actual
#print axioms refine_ten_terminal_eight_zero_back_actual
end Actual196FirstGrowingFifteenEThreeTenTenSeventeenExcluded
