import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
import P196.Actual196FirstGrowingFifteenEThreeEightFollowingCoupling

/-!
The retained terminal-twelve branch is refined on the original Q/J/I maps.
Target7 and its source-nine wrap remain. All previous words and ports are
retained by the first field; no actual-orbit entrance is introduced here.
-/
namespace Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem twelve_lower_ninth_ports
    (L N M : Nat) (I H G F E A P : Nat → Nat)
    (hI : Admissible L I) (hH : Admissible L H) (hG : Admissible L G)
    (hF : Admissible L F) (hE : Admissible L E)
    (hA : Admissible N A) (hP : Admissible M P)
    (h9L : 9<L) (h9N : 9<N) (h9M : 9<M)
    (hi8 : I 8=8) (hh8 : H 8=17) (hg8 : G 8=15)
    (hf8 : F 8=10) (he8 : E 8=1) (ha8 : A 8=8)
    (hp7 : P 7=2) (hp8 : P 8=9) :
    DecimalDigits.carry I 9=0 ∧ DecimalDigits.carry H 9=1 ∧
    DecimalDigits.carry G 9=1 ∧ DecimalDigits.carry F 9=1 ∧
    DecimalDigits.carry E 9=0 ∧ DecimalDigits.carry A 9=0 ∧
    DecimalDigits.carry P 9=0 := by
  have h8L := Nat.le_of_lt (Nat.lt_trans (by decide : 8<9) h9L)
  have h8N := Nat.le_of_lt (Nat.lt_trans (by decide : 8<9) h9N)
  have h7M := Nat.le_of_lt (Nat.lt_trans (by decide : 7<9) h9M)
  have hiBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded I L hI.2.2.1 8 h8L)
  have hhBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded H L hH.2.2.1 8 h8L)
  have hgBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded G L hG.2.2.1 8 h8L)
  have hfBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded F L hF.2.2.1 8 h8L)
  have heBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded E L hE.2.2.1 8 h8L)
  have haBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded A N hA.2.2.1 8 h8N)
  have hpBit := Nat.lt_succ_of_le (DecimalDigits.carry_bounded P M hP.2.2.1 7 h7M)
  have hil9 : DecimalDigits.carry I 9=0 := by
    change SevenColumn.carry (I 8) (DecimalDigits.carry I 8)=0
    rw [hi8]
    exact (eThreeEightAccepted% small_column_carry) 8 (DecimalDigits.carry I 8)
      (by decide) hiBit
  have hhl9 : DecimalDigits.carry H 9=1 := by
    change SevenColumn.carry (H 8) (DecimalDigits.carry H 8)=1
    rw [hh8]
    exact (eThreeEightAccepted% high_column_carry) 17 (DecimalDigits.carry H 8)
      (by decide) (by decide) hhBit
  have hgl9 : DecimalDigits.carry G 9=1 := by
    change SevenColumn.carry (G 8) (DecimalDigits.carry G 8)=1
    rw [hg8]
    exact (eThreeEightAccepted% high_column_carry) 15 (DecimalDigits.carry G 8)
      (by decide) (by decide) hgBit
  have hfl9 : DecimalDigits.carry F 9=1 := by
    change SevenColumn.carry (F 8) (DecimalDigits.carry F 8)=1
    rw [hf8]
    exact (eThreeEightAccepted% high_column_carry) 10 (DecimalDigits.carry F 8)
      (by decide) (by decide) hfBit
  have hel9 : DecimalDigits.carry E 9=0 := by
    change SevenColumn.carry (E 8) (DecimalDigits.carry E 8)=0
    rw [he8]
    exact (eThreeEightAccepted% small_column_carry) 1 (DecimalDigits.carry E 8)
      (by decide) heBit
  have hal9 : DecimalDigits.carry A 9=0 := by
    change SevenColumn.carry (A 8) (DecimalDigits.carry A 8)=0
    rw [ha8]
    exact (eThreeEightAccepted% small_column_carry) 8 (DecimalDigits.carry A 8)
      (by decide) haBit
  have hpl8 : DecimalDigits.carry P 8=0 := by
    change SevenColumn.carry (P 7) (DecimalDigits.carry P 7)=0
    rw [hp7]
    exact (eThreeEightAccepted% small_column_carry) 2 (DecimalDigits.carry P 7)
      (by decide) hpBit
  have hpl9 : DecimalDigits.carry P 9=0 := by
    change SevenColumn.carry (P 8) (DecimalDigits.carry P 8)=0
    rw [hp8,hpl8]
    all_goals decide +kernel
  exact ⟨hil9,hhl9,hgl9,hfl9,hel9,hal9,hpl9⟩

private theorem twelve_incoming_ninth
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi4 : 4≤I 9) (hi7 : I 9≤7) :
    j 9=I 9+5 ∧ DecimalDigits.carry j (S-9)=1 ∧
    q 9=I 9+9*DecimalDigits.carry q (K-9) ∧
    DecimalDigits.carry q 10=DecimalDigits.carry q (K-9) := by
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  obtain ⟨h9K,h9S,h9L,_h9N,_h9M,_h9V⟩ := following.following_widths
  have hql9 : DecimalDigits.carry q 9=DecimalDigits.carry q (K-8) := by
    change SevenColumn.carry (q 8) (DecimalDigits.carry q 8)=_
    rw [following.source_eighth,ports.source_lower_eight]
    exact shifted_five_carry (DecimalDigits.carry q (K-8)) 0
      ((eThreeSevenFolded% port_bit) q K 8 incoming.q_admissible) (by decide)
  have hjl9 : DecimalDigits.carry j 9=1 := by
    change SevenColumn.carry (j 8) (DecimalDigits.carry j 8)=1
    rw [following.middle_eighth,ports.middle_lower_eight]
    all_goals decide +kernel
  have hQJ9 := (eThreeSevenFolded% growing_emission) q K 9
    incoming.q_admissible h9K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ9
  rw [incoming.map_qj 9 h9S,hql9,following.source_eighth] at hQJ9
  have hj4 := shifted_five_output_lower
    (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
    (q 9) (DecimalDigits.carry q (K-8)) (j 9)
    ((eThreeSevenFolded% port_bit) q K 8 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible) hQJ9
  have hJI9 := (eThreeSevenFolded% growing_emission) j S 9
    incoming.j_admissible h9S (by decide) incoming.grow_j
  have hJr9 := (eThreeSevenFolded% reverse_frame) j S 9 incoming.j_admissible h9S
  simp only [Nat.reduceSub,Nat.reduceAdd] at hJI9 hJr9
  rw [incoming.map_ji 9 h9L,hjl9,following.middle_eighth,←hJr9] at hJI9
  have hmid := twelve_middle_incoming (I 9) (j 9) (DecimalDigits.carry j (S-10))
    hi4 hi7 hj4 following.middle_ninth_upper
    ((eThreeSevenFolded% port_bit) j S 10 incoming.j_admissible) hJI9
  have hjb9 : DecimalDigits.carry j (S-9)=1 := hJr9.symm.trans hmid.2
  have h8K := Nat.lt_trans (by decide : 8<9) h9K
  have hQr8 := (eThreeSevenFolded% reverse_frame) q K 8 incoming.q_admissible h8K
  have hQr9 := (eThreeSevenFolded% reverse_frame) q K 9 incoming.q_admissible h9K
  simp only [Nat.reduceAdd] at hQr8 hQr9
  rw [following.source_eighth] at hQr8
  have hbalance : 5+I 9 =
      SevenColumn.lowDigit (q 9) (DecimalDigits.carry q (K-8))+
      SevenColumn.lowDigit (5+9*DecimalDigits.carry q (K-8))
        (DecimalDigits.carry q (K-9)) := by
    calc
      5+I 9=I 9+5 := Nat.add_comm _ _
      _=j 9 := hmid.1.symm
      _=_ := hQJ9
  have hsource := growing_source_balance 5 (I 9) (DecimalDigits.carry q (K-8))
    (q 9) (DecimalDigits.carry q (K-9)) (DecimalDigits.carry q (K-10))
    (Nat.le_trans (by decide : 1≤4) hi4)
    (Nat.le_trans hi7 (by decide : 7≤8))
    ((eThreeSevenFolded% port_bit) q K 8 incoming.q_admissible)
    (Nat.lt_succ_of_le (incoming.q_admissible.2.2.1 9 h9K))
    ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
    hQr8 hbalance hQr9
  have hql10 : DecimalDigits.carry q 10=DecimalDigits.carry q (K-9) := by
    change SevenColumn.carry (q 9) (DecimalDigits.carry q 9)=_
    rw [hql9]
    exact hsource.2
  exact ⟨hmid.1,hjb9,hsource.1,hql10⟩

structure FifteenEThreeEightTwelveIncomingFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous : FifteenEThreeEightFollowingFrame R K S L N M V v
    r q j I H G F E A P C a b c d e f g h x y z v0 w n
  selected_terminal : C 8=12
  incoming_ninth : j 9=I 9+5 ∧ DecimalDigits.carry j (S-9)=1 ∧
    q 9=I 9+9*DecimalDigits.carry q (K-9) ∧
    DecimalDigits.carry q 10=DecimalDigits.carry q (K-9)
  target_ninth_cases : I 9=4 ∨ I 9=5 ∨ I 9=7
  terminal_ninth_upper : C 9≤9
  seven_ninth : I 9=7 →
    DecimalDigits.carry I (L-10)=0 ∧ H 9=14 ∧
    DecimalDigits.carry H (L-10)=0 ∧ G 9=9 ∧
    DecimalDigits.carry G (L-10)=0 ∧ F 9=9 ∧
    DecimalDigits.carry F (L-10)=0 ∧ E 9=9 ∧
    A 9=10+DecimalDigits.carry E (L-10) ∧
    P 9=9+DecimalDigits.carry E (L-10) ∧
    ((DecimalDigits.carry E (L-10)=0 ∧ DecimalDigits.carry P (M-10)=1 ∧ C 9=9) ∨
     (DecimalDigits.carry E (L-10)=1 ∧ C 9=0))

theorem fifteen_e_three_eight_twelve_incoming_frame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc8 : C 8=12) :
    FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n := by
  rcases following.following_cases with hnine | htwelve
  · have hbad : (12:Nat)=9 := hc8.symm.trans hnine.1
    cases hbad
  · obtain ⟨_hc8,hp8,ha8,he8,hf8,hib9,hhb9,hgb9,hfb9,hpb9,hi4,hi7⟩ := htwelve
    have ports := following.previous_ninth.previous_ports
    have base := ports.previous_remaining.previous.previous.1
    obtain ⟨_h9K,_h9S,h9L,h9N,h9M,h9V⟩ := following.following_widths
    have hh8 : H 8=17 := by
      rw [following.h_eighth,hib9]
      all_goals decide +kernel
    have hg8 : G 8=15 := by
      rw [following.g_eighth,hib9,hhb9]
      all_goals decide +kernel
    obtain ⟨hil9,hhl9,hgl9,hfl9,hel9,hal9,hpl9⟩ :=
      twelve_lower_ninth_ports L N M I H G F E A P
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
    simp only [Nat.reduceAdd] at hIH9 hHG9 hGF9 hFE9
    rw [base.map_IH 9 h9L,hil9] at hIH9
    rw [base.map_HG 9 h9L,hhl9] at hHG9
    rw [base.map_GF 9 h9L,hgl9] at hGF9
    rw [base.map_FE 9 h9L,hfl9] at hFE9
    have hGr9 := (eThreeSevenFolded% reverse_frame) G L 9 base.admissible_G h9L
    have hFr9 := (eThreeSevenFolded% reverse_frame) F L 9 base.admissible_F h9L
    have hEr9 := (eThreeSevenFolded% reverse_frame) E L 9 base.admissible_E h9L
    have hAr9 := (eThreeSevenFolded% reverse_frame) A N 9 base.admissible_A h9N
    have hPr9 := (eThreeSevenFolded% reverse_frame) P M 9 base.admissible_P h9M
    simp only [Nat.reduceAdd] at hGr9 hFr9 hEr9 hAr9 hPr9
    rw [hgb9] at hGr9
    rw [hfb9] at hFr9
    rw [hpb9] at hPr9
    have hin := twelve_incoming_ninth R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n following hi4 hi7
    have hcases := twelve_ninth_target_cases
      (I 9) (H 9) (G 9) (F 9)
      (DecimalDigits.carry I (L-10)) (DecimalDigits.carry H (L-10))
      (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
      hi4 hi7
      ((eThreeSevenFolded% port_bit) I L 10 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 10 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
      hIH9 hHG9 hGF9 hFr9
    have hEA9 := (eThreeSevenFolded% growing_emission) E L 9
      base.admissible_E h9L (by decide) base.mode_E
    have hAP9 := (eThreeSevenFolded% growing_emission) A N 9
      base.admissible_A h9N (by decide) base.mode_A
    have hPC9 := (eThreeSevenFolded% growing_emission) P M 9
      base.admissible_P h9M (by decide) base.mode_P
    simp only [Nat.reduceSub] at hEA9 hAP9 hPC9
    rw [base.map_EA 9 h9N,hel9,he8,←hEr9] at hEA9
    rw [base.map_AP 9 h9M,hal9,ha8,←hAr9] at hAP9
    rw [base.map_PC 9 h9V,hpl9,hp8,hpb9] at hPC9
    have hPC9' := hPC9
    rw [←hPr9] at hPC9'
    have hc9 := nine_delayed_reverse_one_upper
      (P 9) (C 9) (DecimalDigits.carry P (M-10)) hPr9 hPC9'
    refine ⟨following,hc8,hin,hcases,hc9,?_⟩
    intro hi9
    rw [hi9] at hIH9
    obtain ⟨hir0,hh14,hhr0,hg9,hgr0,hf9,hfr0,he9⟩ :=
      seven_ninth_values (H 9) (G 9) (F 9) (E 9)
        (DecimalDigits.carry I (L-10)) (DecimalDigits.carry H (L-10))
        (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
        ((eThreeSevenFolded% port_bit) I L 10 base.admissible_I)
        ((eThreeSevenFolded% port_bit) H L 10 base.admissible_H)
        ((eThreeSevenFolded% port_bit) G L 10 base.admissible_G)
        ((eThreeSevenFolded% port_bit) F L 10 base.admissible_F)
        hIH9 hHG9 hGF9 hFE9 hGr9 hFr9
    rw [he9] at hEA9
    obtain ⟨ha9,hp9,hterminal⟩ := nine_one_eight_nine_terminal_cases
      (A 9) (P 9) (C 9)
      (DecimalDigits.carry E (L-10)) (DecimalDigits.carry A (N-10))
      (DecimalDigits.carry P (M-10))
      ((eThreeSevenFolded% port_bit) E L 10 base.admissible_E)
      ((eThreeSevenFolded% port_bit) A N 10 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 10 base.admissible_P)
      hEA9 hAP9 hPC9' hPr9
    exact ⟨hir0,hh14,hhr0,hg9,hgr0,hf9,hfr0,he9,ha9,hp9,hterminal⟩

#print axioms fifteen_e_three_eight_twelve_incoming_frame

end Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
