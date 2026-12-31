import P196.Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar
import P196.Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling

/-!
The incoming ninth alternatives are restricted on their SAME Q/J/I/H maps.
The tenth index is derived from the existing word reflection.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_tenth_indices
    (K S L u : Nat) (q : Nat → Nat)
    (hq : Admissible K q) (hK : 9<K) (hzero : q 0=9)
    (hnine : q 9=4+9*u) (hKS : K+1=S) (hSL : S+1=L) :
    10<K ∧ 10<S ∧ 10<L := by
  have hKne : K≠10 := by
    intro hK10
    have hs := hq.2.2.2.1 0 hq.1
    simp only [hK10,Nat.sub_zero,Nat.reduceSub] at hs
    rw [hzero,hnine] at hs
    omega
  omega

theorem fifteen_e_three_twelve_four_impossible
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi9 : I 9=4) : False := by
  have following := history.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h9K,h9S,h9L,_h9N,_h9M,_h9V⟩ := following.following_widths
  have hq0 : q 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.source_seven
  have hq9 : q 9=4+9*DecimalDigits.carry q (K-9) := by
    simpa only [hi9] using history.incoming_ninth.2.2.1
  obtain ⟨h10K,h10S,h10L⟩ := four_tenth_indices K S L
    (DecimalDigits.carry q (K-9)) q incoming.q_admissible h9K hq0 hq9
    incoming.width_qj incoming.width_ji
  have hj9 : j 9=9 := by
    simpa only [hi9,Nat.reduceAdd] using history.incoming_ninth.1
  have hjr9 := history.incoming_ninth.2.1
  have hql10 := history.incoming_ninth.2.2.2
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := history.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,_hp8,_ha8,_he8,_hf8,_hib9,hhb9,_hgb9,_hfb9,_hpb9,_hi4,_hi7⟩ :=
    htwelve
  have hil9 : DecimalDigits.carry I 9=0 := by
    change SevenColumn.carry (I 8) (DecimalDigits.carry I 8)=0
    rw [following.previous_eighth.selected_eighth]
    exact (eThreeEightAccepted% small_column_carry) 8 (DecimalDigits.carry I 8)
      (by decide)
      (Nat.lt_succ_of_le (DecimalDigits.carry_bounded I L base.admissible_I.2.2.1
        8 (Nat.le_of_lt (Nat.lt_trans (by decide : 8<9) h9L))))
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
  have hQr9 := (eThreeSevenFolded% reverse_frame) q K 9 incoming.q_admissible h9K
  simp only [Nat.reduceAdd] at hQr9
  rw [hq9] at hQr9
  have hQJ10 := (eThreeSevenFolded% growing_emission) q K 10
    incoming.q_admissible h10K (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ10
  rw [incoming.map_qj 10 h10S,hql10,hq9] at hQJ10
  have hj14 : j 10≤14 :=
    (growing_output_bounds 4 (DecimalDigits.carry q (K-9)) (j 10) (q 10)
      (DecimalDigits.carry q (K-10))
      ((eThreeSevenFolded% port_bit) q K 9 incoming.q_admissible)
      ((eThreeSevenFolded% port_bit) q K 10 incoming.q_admissible)
      hQr9 hQJ10).2
  have hJr9 := (eThreeSevenFolded% reverse_frame) j S 9 incoming.j_admissible h9S
  have hJr10 := (eThreeSevenFolded% reverse_frame) j S 10 incoming.j_admissible h10S
  have hIr10 := (eThreeSevenFolded% reverse_frame) I L 10 base.admissible_I h10L
  have hHr9 := (eThreeSevenFolded% reverse_frame) H L 9 base.admissible_H h9L
  simp only [Nat.reduceAdd] at hJr9 hJr10 hIr10 hHr9
  rw [hj9,hjr9] at hJr9
  rw [hhb9] at hHr9
  have hJI10 := (eThreeSevenFolded% growing_emission) j S 10
    incoming.j_admissible h10S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI10
  rw [incoming.map_ji 10 h10L,hjl10,hj9] at hJI10
  have hIH9 := (eThreeSevenFolded% nongrowing_emission) I L 9
    base.admissible_I h9L base.mode_I
  simp only [Nat.reduceAdd] at hIH9
  rw [base.map_IH 9 h9L,hi9,hil9] at hIH9
  exact twelve_four_tenth_impossible (j 10) (I 10)
    (DecimalDigits.carry j (S-10)) (DecimalDigits.carry j (S-11))
    (DecimalDigits.carry I (L-10)) (DecimalDigits.carry I (L-11))
    (H 9) (DecimalDigits.carry H (L-10))
    ((eThreeSevenFolded% port_bit) j S 10 incoming.j_admissible)
    ((eThreeSevenFolded% port_bit) j S 11 incoming.j_admissible)
    ((eThreeSevenFolded% port_bit) I L 10 base.admissible_I)
    ((eThreeSevenFolded% port_bit) I L 11 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 10 base.admissible_H)
    hj14 hJr9 hJr10 hJI10 hIr10 hIH9 hHr9

theorem fifteen_e_three_twelve_five_or_seven
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n) :
    I 9=5 ∨ I 9=7 := by
  rcases history.target_ninth_cases with hfour | hfive | hseven
  · exact False.elim (fifteen_e_three_twelve_four_impossible
      R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hfour)
  · exact Or.inl hfive
  · exact Or.inr hseven

#print axioms fifteen_e_three_twelve_four_impossible
#print axioms fifteen_e_three_twelve_five_or_seven

end Actual196FirstGrowingFifteenEThreeTwelveFourExclusionCoupling
