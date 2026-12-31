import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar
import P196.Actual196FirstGrowingFifteenEThreeEightFollowingCoupling

/-!
The selected C8=9 following state contradicts the next column of the SAME
incoming and downstream maps. Every index10 width is derived from the old
ancestor widths. No repeated-state induction or extra actual entrance is used.
-/
namespace Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem next_indices (K S L N M V : Nat)
    (hK : 9<K) (hKS : K+1=S) (hSL : S+1=L)
    (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    10<S ∧ 10<L ∧ 10<N ∧ 10<M ∧ 10<V := by omega

private theorem lower_bit (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i≤K) : DecimalDigits.carry q i<2 :=
  Nat.lt_succ_of_le (DecimalDigits.carry_bounded q K ha.2.2.1 i hi)

private theorem next_lower_ports
    (L N M : Nat) (I H G F E A P : Nat → Nat)
    (hI : Admissible L I) (hH : Admissible L H) (hG : Admissible L G)
    (hF : Admissible L F) (hE : Admissible L E)
    (hA : Admissible N A) (hP : Admissible M P)
    (h9L : 9<L) (h9N : 9<N) (h9M : 9<M)
    (hi8 : I 8=8) (hh8 : H 8=18)
    (hi9 : I 9=9) (hh9 : H 9=9) (hg9 : G 9=0)
    (hf9 : F 9=1) (he9 : E 9=4) (ha9 : A 9=14) (hp9 : P 9=11) :
    DecimalDigits.carry I 10=0 ∧ DecimalDigits.carry H 10=1 ∧
    DecimalDigits.carry G 10=0 ∧ DecimalDigits.carry F 10=0 ∧
    DecimalDigits.carry E 10=0 ∧ DecimalDigits.carry A 10=1 ∧
    DecimalDigits.carry P 10=1 := by
  have h8L : 8<L := Nat.lt_trans (by decide : 8<9) h9L
  have hil9 : DecimalDigits.carry I 9=0 := by
    change SevenColumn.carry (I 8) (DecimalDigits.carry I 8)=0
    rw [hi8]
    exact (eThreeEightAccepted% small_column_carry) 8 (DecimalDigits.carry I 8)
      (by decide) (lower_bit I L 8 hI (Nat.le_of_lt h8L))
  have hhl9 : DecimalDigits.carry H 9=1 := by
    change SevenColumn.carry (H 8) (DecimalDigits.carry H 8)=1
    rw [hh8]
    exact (eThreeEightAccepted% high_column_carry) 18 (DecimalDigits.carry H 8)
      (by decide) (by decide) (lower_bit H L 8 hH (Nat.le_of_lt h8L))
  have hil10 : DecimalDigits.carry I 10=0 := by
    change SevenColumn.carry (I 9) (DecimalDigits.carry I 9)=0
    rw [hi9,hil9]
    decide +kernel
  have hhl10 : DecimalDigits.carry H 10=1 := by
    change SevenColumn.carry (H 9) (DecimalDigits.carry H 9)=1
    rw [hh9,hhl9]
    decide +kernel
  have hgl10 : DecimalDigits.carry G 10=0 := by
    change SevenColumn.carry (G 9) (DecimalDigits.carry G 9)=0
    rw [hg9]
    exact (eThreeEightAccepted% small_column_carry) 0 (DecimalDigits.carry G 9)
      (by decide) (lower_bit G L 9 hG (Nat.le_of_lt h9L))
  have hfl10 : DecimalDigits.carry F 10=0 := by
    change SevenColumn.carry (F 9) (DecimalDigits.carry F 9)=0
    rw [hf9]
    exact (eThreeEightAccepted% small_column_carry) 1 (DecimalDigits.carry F 9)
      (by decide) (lower_bit F L 9 hF (Nat.le_of_lt h9L))
  have hel10 : DecimalDigits.carry E 10=0 := by
    change SevenColumn.carry (E 9) (DecimalDigits.carry E 9)=0
    rw [he9]
    exact (eThreeEightAccepted% small_column_carry) 4 (DecimalDigits.carry E 9)
      (by decide) (lower_bit E L 9 hE (Nat.le_of_lt h9L))
  have hal10 : DecimalDigits.carry A 10=1 := by
    change SevenColumn.carry (A 9) (DecimalDigits.carry A 9)=1
    rw [ha9]
    exact (eThreeEightAccepted% high_column_carry) 14 (DecimalDigits.carry A 9)
      (by decide) (by decide) (lower_bit A N 9 hA (Nat.le_of_lt h9N))
  have hpl10 : DecimalDigits.carry P 10=1 := by
    change SevenColumn.carry (P 9) (DecimalDigits.carry P 9)=1
    rw [hp9]
    exact (eThreeEightAccepted% high_column_carry) 11 (DecimalDigits.carry P 9)
      (by decide) (by decide) (lower_bit P M 9 hP (Nat.le_of_lt h9M))
  exact ⟨hil10,hhl10,hgl10,hfl10,hel10,hal10,hpl10⟩

private theorem incoming_target_tenth_upper
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (h10S : 10<S) (h10L : 10<L) (hi9 : I 9=9) : I 10≤15 := by
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have h9S : 9<S := Nat.lt_trans (by decide : 9<10) h10S
  have h9L : 9<L := Nat.lt_trans (by decide : 9<10) h10L
  have hjl9 : DecimalDigits.carry j 9=1 := by
    change SevenColumn.carry (j 8) (DecimalDigits.carry j 8)=1
    rw [following.middle_eighth,ports.middle_lower_eight]
    decide +kernel
  have hJI9 := (eThreeSevenFolded% growing_emission) j S 9
    incoming.j_admissible h9S (by decide) incoming.grow_j
  have hJr9 := (eThreeSevenFolded% reverse_frame) j S 9 incoming.j_admissible h9S
  simp only [Nat.reduceSub,Nat.reduceAdd] at hJI9 hJr9
  rw [incoming.map_ji 9 h9L,hi9,hjl9,following.middle_eighth,←hJr9] at hJI9
  have hj9 := nine_after_thirteen_source (j 9) (DecimalDigits.carry j (S-10))
    following.middle_ninth_upper
    ((eThreeSevenFolded% port_bit) j S 10 incoming.j_admissible) hJI9
  have hJI10 := (eThreeSevenFolded% growing_emission) j S 10
    incoming.j_admissible h10S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI10
  rw [incoming.map_ji 10 h10L] at hJI10
  exact five_fourteen_following_upper (j 9) (j 10) (DecimalDigits.carry j 10)
    (DecimalDigits.carry j (S-10)) (I 10) hj9
    ((eThreeSevenFolded% port_bit) j S 10 incoming.j_admissible) hJI10

private theorem terminal_reverse_tenth
    (V : Nat) (C : Nat → Nat) (ha : Admissible V C)
    (h10V : 10<V) (hc8 : C 8=9) (hc9 : C 9=9)
    (hb8 : DecimalDigits.carry C (V-8)=1) :
    DecimalDigits.carry C (V-10)=1 := by
  have h8V : 8<V := Nat.lt_trans (by decide : 8<10) h10V
  have h9V : 9<V := Nat.lt_trans (by decide : 9<10) h10V
  have hCr8 := (eThreeSevenFolded% reverse_frame) C V 8 ha h8V
  have hCr9 := (eThreeSevenFolded% reverse_frame) C V 9 ha h9V
  simp only [Nat.reduceAdd] at hCr8 hCr9
  rw [hc8,hb8] at hCr8
  have hb9 : DecimalDigits.carry C (V-9)=1 :=
    ((eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry C (V-9))
      ((eThreeSevenFolded% port_bit) C V 9 ha)).symm.trans hCr8
  rw [hc9,hb9] at hCr9
  exact ((eThreeEightAccepted% nine_column_carry) (DecimalDigits.carry C (V-10))
    ((eThreeSevenFolded% port_bit) C V 10 ha)).symm.trans hCr9

theorem fifteen_e_three_eight_nine_impossible
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (following : FifteenEThreeEightFollowingFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hc8 : C 8=9)
    (hnext : F 9=1 ∧ E 9=4 ∧ A 9=14 ∧ P 9=11 ∧ C 9=9 ∧
      DecimalDigits.carry G (L-10)=0 ∧ DecimalDigits.carry F (L-10)=1) : False := by
  have ports := following.previous_ninth.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have incoming := ports.previous_incoming
  obtain ⟨h9K,_h9S,h9L,h9N,h9M,_h9V⟩ := following.following_widths
  obtain ⟨h10S,h10L,h10N,h10M,h10V⟩ := next_indices K S L N M V h9K
    incoming.width_qj incoming.width_ji base.width_EA base.width_AP base.width_PC
  obtain ⟨hf9,he9,ha9,hp9,hc9,_hgb10,hfb10⟩ := hnext
  rcases following.following_cases with hnine | htwelve
  · obtain ⟨_hc8,_hp8,_ha8,_he8,_hf8,hib9,_hhb9,_hgb9,_hfb9,_heb9,
      hi9,hib10,hh9,hhb10,hg9⟩ := hnine
    have hh8 : H 8=18 := by
      rw [following.h_eighth,hib9]
      decide +kernel
    obtain ⟨hil10,hhl10,hgl10,hfl10,hel10,hal10,hpl10⟩ :=
      next_lower_ports L N M I H G F E A P
        base.admissible_I base.admissible_H base.admissible_G base.admissible_F
        base.admissible_E base.admissible_A base.admissible_P h9L h9N h9M
        following.previous_eighth.selected_eighth hh8 hi9 hh9 hg9 hf9 he9 ha9 hp9
    have hi10 := incoming_target_tenth_upper R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n following h10S h10L hi9
    have hcb10 := terminal_reverse_tenth V C base.admissible_C h10V hc8 hc9
      following.previous_eighth.c_reverse_eight
    have hIr10 := (eThreeSevenFolded% reverse_frame) I L 10 base.admissible_I h10L
    have hHr10 := (eThreeSevenFolded% reverse_frame) H L 10 base.admissible_H h10L
    have hFr10 := (eThreeSevenFolded% reverse_frame) F L 10 base.admissible_F h10L
    have hCr10 := (eThreeSevenFolded% reverse_frame) C V 10 base.admissible_C h10V
    simp only [Nat.reduceAdd] at hIr10 hHr10 hFr10 hCr10
    rw [hib10] at hIr10
    rw [hhb10] at hHr10
    rw [hfb10] at hFr10
    rw [hcb10] at hCr10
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
    have hEr10 := (eThreeSevenFolded% reverse_frame) E L 10 base.admissible_E h10L
    have hAr10 := (eThreeSevenFolded% reverse_frame) A N 10 base.admissible_A h10N
    have hPr10 := (eThreeSevenFolded% reverse_frame) P M 10 base.admissible_P h10M
    simp only [Nat.reduceAdd] at hEr10 hAr10 hPr10
    have hEA10 := (eThreeSevenFolded% growing_emission) E L 10
      base.admissible_E h10L (by decide) base.mode_E
    have hAP10 := (eThreeSevenFolded% growing_emission) A N 10
      base.admissible_A h10N (by decide) base.mode_A
    have hPC10 := (eThreeSevenFolded% growing_emission) P M 10
      base.admissible_P h10M (by decide) base.mode_P
    simp only [Nat.reduceSub] at hEA10 hAP10 hPC10
    rw [base.map_EA 10 h10N,hel10,he9,←hEr10] at hEA10
    rw [base.map_AP 10 h10M,hal10,ha9,←hAr10] at hAP10
    rw [base.map_PC 10 h10V,hpl10,hp9,←hPr10] at hPC10
    exact fixed_ninth_state_next_impossible
      (I 10) (H 10) (G 10) (F 10) (E 10) (A 10) (P 10) (C 10)
      (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
      (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
      (DecimalDigits.carry E (L-11)) (DecimalDigits.carry A (N-11))
      (DecimalDigits.carry P (M-11)) (DecimalDigits.carry C (V-11))
      hi10
      ((eThreeSevenFolded% port_bit) I L 11 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 11 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 11 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 11 base.admissible_F)
      ((eThreeSevenFolded% port_bit) E L 11 base.admissible_E)
      ((eThreeSevenFolded% port_bit) A N 11 base.admissible_A)
      ((eThreeSevenFolded% port_bit) P M 11 base.admissible_P)
      ((eThreeSevenFolded% port_bit) C V 11 base.admissible_C)
      hIr10 hHr10 hFr10 hCr10 hIH10 hHG10 hGF10 hFE10 hEA10 hAP10 hPC10
  · have hbad : (9:Nat)=12 := hc8.symm.trans htwelve.1
    cases hbad

#print axioms fifteen_e_three_eight_nine_impossible

end Actual196FirstGrowingFifteenEThreeEightNineExclusionCoupling
