import P196.Actual196C2BOneJZeroFirstGrowingEighthCoupling
import P196.Actual196FirstGrowingFifteenTwoMapCoupling
import P196.Actual196FirstGrowingFifteenETwoBackwardScalar
import P196.Actual196FirstGrowingFifteenETwoGrowingScalar
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
The selected E6=2 arm of the SAME I15 history.
All four nongrowing maps, the three later growing maps, and the two genuine
earlier growing maps remain supplied as their full existing frame records.
The two whole-word nine-tail applications use the exact accepted689 endpoint.
The three folded-column utilities are exact accepted925 copies via9d4;
their reuse receives zero independent helper credit.
-/
namespace Actual196FirstGrowingFifteenETwoCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenETwoBackwardScalar
open Actual196FirstGrowingFifteenETwoGrowingScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he


private theorem port_bit (q : Nat → Nat) (K j : Nat)
    (ha : Admissible K q) :
    DecimalDigits.carry q (K-j)<2 :=
  Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded q K ha.2.2.1 (K-j) (Nat.sub_le K j))

private theorem ninth_indices (L N M V : Nat)
    (hL : 9≤L) (hLN : L+1=N) (hNM : N+1=M) (hMV : M+1=V) :
    (6<L ∧ 7<L ∧ 8<L) ∧ (6<N ∧ 7<N ∧ 8<N) ∧
    (6<M ∧ 7<M ∧ 8<M) ∧ (6<V ∧ 7<V ∧ 8<V) := by
  omega

private theorem incoming_ninth_width (K S L : Nat)
    (hK : 8≤K) (hKS : K+1=S) (hSL : S+1=L) :
    9≤L ∧ 8<S := by
  omega

private theorem nine_target_forces_eleven (j i g : Nat) (hi : i=9)
    (hc : (4≤j ∧ j≤7 ∧ g=0 ∧ i=j+7) ∨
      (11≤j ∧ j≤15 ∧ g=1 ∧ i=j-2)) : j=11 := by
  rcases hc with hc | hc <;> omega

private theorem eleven_delayed_bound (x p r v : Nat)
    (hr : r<2)
    (hemit : v=SevenColumn.lowDigit x p+SevenColumn.lowDigit 11 r) :
    v≤11 := by
  have hx : SevenColumn.lowDigit x p≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hprev : SevenColumn.lowDigit 11 r≤2 := by
    unfold SevenColumn.lowDigit
    omega
  omega

private structure ETwoSixthFields (L N V : Nat)
    (I H G F E A P C : Nat → Nat) : Prop where
  h_six : H 6=12
  g_six : G 6=5
  f_six : F 6=11
  a_six : A 6=9
  p_six : P 6=16
  c_six : C 6=9
  i_back_seven : DecimalDigits.carry I (L-7)=1
  h_back_seven : DecimalDigits.carry H (L-7)=0
  g_back_seven : DecimalDigits.carry G (L-7)=0
  f_back_seven : DecimalDigits.carry F (L-7)=0
  a_back_seven : DecimalDigits.carry A (N-7)=1
  c_back_seven : DecimalDigits.carry C (V-7)=1
  i_low_seven : DecimalDigits.carry I 7=1
  h_low_seven : DecimalDigits.carry H 7=1
  g_low_seven : DecimalDigits.carry G 7=0
  f_low_seven : DecimalDigits.carry F 7=1
  e_low_seven : DecimalDigits.carry E 7=0
  a_low_seven : DecimalDigits.carry A 7=0
  p_low_seven : DecimalDigits.carry P 7=1

private structure ETwoSeventhFields (L N M V : Nat)
    (E A P C : Nat → Nat) : Prop where
  e_seven : E 7=9
  a_seven : A 7=12
  p_seven : P 7=2
  c_seven : C 7=9
  e_back_seven : DecimalDigits.carry E (L-7)=1
  e_back_eight : DecimalDigits.carry E (L-8)=1
  a_back_eight : DecimalDigits.carry A (N-8)=0
  p_back_seven : DecimalDigits.carry P (M-7)=0
  c_back_eight : DecimalDigits.carry C (V-8)=1
  e_low_eight : DecimalDigits.carry E 8=0
  a_low_eight : DecimalDigits.carry A 8=1
  p_low_eight : DecimalDigits.carry P 8=0

private theorem sixth_fields
    (L N M V : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FirstGrowingEighthFrame L N M V 0 I H G F E A P C)
    (hL : 9≤L) (hi6 : I 6=15) (he6 : E 6=2) :
    ETwoSixthFields L N V I H G F E A P C := by
  obtain ⟨⟨hL6,_hL7,_hL8⟩,⟨hN6,_hN7,_hN8⟩,
    ⟨hM6,_hM7,_hM8⟩,⟨hV6,_hV7,_hV8⟩⟩ :=
    ninth_indices L N M V hL hs.width_EA hs.width_AP hs.width_PC
  have hFr6 : DecimalDigits.carry F (L-6)=1 := by
    simpa only [Nat.add_zero] using hs.back_F_six
  have hHr6 := reverse_frame H L 6 hs.admissible_H hL6
  have hGr6 := reverse_frame G L 6 hs.admissible_G hL6
  have hFrev6 := reverse_frame F L 6 hs.admissible_F hL6
  rw [hs.back_H_six] at hHr6
  rw [hs.back_G_six] at hGr6
  rw [hFr6] at hFrev6
  have hIH6 := nongrowing_emission I L 6 hs.admissible_I hL6 hs.mode_I
  have hHG6 := nongrowing_emission H L 6 hs.admissible_H hL6 hs.mode_H
  have hGF6 := nongrowing_emission G L 6 hs.admissible_G hL6 hs.mode_G
  have hFE6 := nongrowing_emission F L 6 hs.admissible_F hL6 hs.mode_F
  rw [hs.map_IH 6 hL6,hi6,hs.low_I_six] at hIH6
  rw [hs.map_HG 6 hL6,hs.low_H_six] at hHG6
  rw [hs.map_GF 6 hL6,hs.low_G_six] at hGF6
  rw [hs.map_FE 6 hL6,he6,hs.low_F_six] at hFE6
  obtain ⟨hh6,hg6,hf6,hir7,hhr7,hgr7,hfr7⟩ :=
    fifteen_sixth_e_two_fields
      (H 6) (G 6) (F 6)
      (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
      (DecimalDigits.carry G (L-7)) (DecimalDigits.carry F (L-7))
      (hs.admissible_H.2.2.1 6 hL6) (hs.admissible_F.2.2.1 6 hL6)
      (port_bit I L 7 hs.admissible_I) (port_bit H L 7 hs.admissible_H)
      (port_bit G L 7 hs.admissible_G) (port_bit F L 7 hs.admissible_F)
      hHr6 hGr6 hFrev6 hIH6 hHG6 hGF6 hFE6
  have hE5 : E 5=16 := by simpa only [Nat.add_zero] using hs.previous_E
  have hA5 : A 5=6 := by simpa only [Nat.add_zero] using hs.previous_A
  have hP5 : P 5=11 := by simpa only [Nat.add_zero] using hs.previous_P
  have hEr6 := reverse_frame E L 6 hs.admissible_E hL6
  have hAr6 := reverse_frame A N 6 hs.admissible_A hN6
  have hPr6 := reverse_frame P M 6 hs.admissible_P hM6
  have hCr6 := reverse_frame C V 6 hs.admissible_C hV6
  rw [he6] at hEr6
  rw [hs.back_C_six] at hCr6
  have hEA6 := growing_emission E L 6 hs.admissible_E hL6 (by decide) hs.mode_E
  have hAP6 := growing_emission A N 6 hs.admissible_A hN6 (by decide) hs.mode_A
  have hPC6 := growing_emission P M 6 hs.admissible_P hM6 (by decide) hs.mode_P
  change nextColumns E L 6=SevenColumn.lowDigit (E 6) (DecimalDigits.carry E 6)+
    SevenColumn.lowDigit (E 5) (DecimalDigits.carry E (L-6)) at hEA6
  change nextColumns A N 6=SevenColumn.lowDigit (A 6) (DecimalDigits.carry A 6)+
    SevenColumn.lowDigit (A 5) (DecimalDigits.carry A (N-6)) at hAP6
  change nextColumns P M 6=SevenColumn.lowDigit (P 6) (DecimalDigits.carry P 6)+
    SevenColumn.lowDigit (P 5) (DecimalDigits.carry P (M-6)) at hPC6
  rw [hs.map_EA 6 hN6,he6,hs.low_E_six,hE5] at hEA6
  rw [hs.map_AP 6 hM6,hs.low_A_six,hA5] at hAP6
  rw [hs.map_PC 6 hV6,hs.low_P_six,hP5] at hPC6
  obtain ⟨ha6,hp6,hc6,har7,hcr7⟩ :=
    e_two_growing_sixth_fields
      (A 6) (P 6) (C 6)
      (DecimalDigits.carry E (L-6)) (DecimalDigits.carry A (N-6))
      (DecimalDigits.carry P (M-6))
      (DecimalDigits.carry E (L-7)) (DecimalDigits.carry A (N-7))
      (DecimalDigits.carry P (M-7)) (DecimalDigits.carry C (V-7))
      (port_bit A N 6 hs.admissible_A)
      (port_bit E L 7 hs.admissible_E) (port_bit A N 7 hs.admissible_A)
      (port_bit P M 7 hs.admissible_P) (port_bit C V 7 hs.admissible_C)
      hEr6 hAr6 hPr6 hCr6 hEA6 hAP6 hPC6
  have hil7 : DecimalDigits.carry I 7=1 := by
    change (I 6+DecimalDigits.carry I 6)/10=1
    rw [hi6,hs.low_I_six]
  have hhl7 : DecimalDigits.carry H 7=1 := by
    change (H 6+DecimalDigits.carry H 6)/10=1
    rw [hh6,hs.low_H_six]
  have hgl7 : DecimalDigits.carry G 7=0 := by
    change (G 6+DecimalDigits.carry G 6)/10=0
    rw [hg6,hs.low_G_six]
  have hfl7 : DecimalDigits.carry F 7=1 := by
    change (F 6+DecimalDigits.carry F 6)/10=1
    rw [hf6,hs.low_F_six]
  have hel7 : DecimalDigits.carry E 7=0 := by
    change (E 6+DecimalDigits.carry E 6)/10=0
    rw [he6,hs.low_E_six]
  have hal7 : DecimalDigits.carry A 7=0 := by
    change (A 6+DecimalDigits.carry A 6)/10=0
    rw [ha6,hs.low_A_six]
  have hpl7 : DecimalDigits.carry P 7=1 := by
    change (P 6+DecimalDigits.carry P 6)/10=1
    rw [hp6,hs.low_P_six]
  exact ⟨hh6,hg6,hf6,ha6,hp6,hc6,hir7,hhr7,hgr7,hfr7,har7,hcr7,
    hil7,hhl7,hgl7,hfl7,hel7,hal7,hpl7⟩

private theorem seventh_fields
    (L N M V : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FirstGrowingEighthFrame L N M V 0 I H G F E A P C)
    (hL : 9≤L) (he6 : E 6=2)
    (h6 : ETwoSixthFields L N V I H G F E A P C) :
    ETwoSeventhFields L N M V E A P C := by
  obtain ⟨⟨_hL6,hL7,_hL8⟩,⟨hN6,hN7,_hN8⟩,
    ⟨_hM6,hM7,_hM8⟩,⟨_hV6,hV7,_hV8⟩⟩ :=
    ninth_indices L N M V hL hs.width_EA hs.width_AP hs.width_PC
  have hpr7 : DecimalDigits.carry P (M-7)=0 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      A P N M 6 hs.admissible_A hs.admissible_P hs.width_AP.symm hN6
      hs.mode_A hs.map_AP h6.a_six h6.a_low_seven h6.a_back_seven
  have hEr7 := reverse_frame E L 7 hs.admissible_E hL7
  have hAr7 := reverse_frame A N 7 hs.admissible_A hN7
  have hCr7 := reverse_frame C V 7 hs.admissible_C hV7
  rw [h6.a_back_seven] at hAr7
  rw [h6.c_back_seven] at hCr7
  have hEA7 := growing_emission E L 7 hs.admissible_E hL7 (by decide) hs.mode_E
  have hAP7 := growing_emission A N 7 hs.admissible_A hN7 (by decide) hs.mode_A
  have hPC7 := growing_emission P M 7 hs.admissible_P hM7 (by decide) hs.mode_P
  change nextColumns E L 7=SevenColumn.lowDigit (E 7) (DecimalDigits.carry E 7)+
    SevenColumn.lowDigit (E 6) (DecimalDigits.carry E (L-7)) at hEA7
  change nextColumns A N 7=SevenColumn.lowDigit (A 7) (DecimalDigits.carry A 7)+
    SevenColumn.lowDigit (A 6) (DecimalDigits.carry A (N-7)) at hAP7
  change nextColumns P M 7=SevenColumn.lowDigit (P 7) (DecimalDigits.carry P 7)+
    SevenColumn.lowDigit (P 6) (DecimalDigits.carry P (M-7)) at hPC7
  rw [hs.map_EA 7 hN7,h6.e_low_seven,he6] at hEA7
  rw [hs.map_AP 7 hM7,h6.a_low_seven,h6.a_six,h6.a_back_seven] at hAP7
  rw [hs.map_PC 7 hV7,h6.p_low_seven,h6.p_six,hpr7] at hPC7
  obtain ⟨he7,ha7,hp7,hc7,her7,her8,hcr8⟩ :=
    e_two_growing_seventh_fields
      (E 7) (A 7) (P 7) (C 7)
      (DecimalDigits.carry E (L-7)) (DecimalDigits.carry E (L-8))
      (DecimalDigits.carry A (N-8)) (DecimalDigits.carry C (V-8))
      (hs.admissible_E.2.2.1 7 hL7)
      (port_bit E L 7 hs.admissible_E) (port_bit E L 8 hs.admissible_E)
      (port_bit A N 8 hs.admissible_A) (port_bit C V 8 hs.admissible_C)
      hEr7 hAr7 hCr7 hEA7 hAP7 hPC7
  have hel8 : DecimalDigits.carry E 8=0 := by
    change (E 7+DecimalDigits.carry E 7)/10=0
    rw [he7,h6.e_low_seven]
  have hal8 : DecimalDigits.carry A 8=1 := by
    change (A 7+DecimalDigits.carry A 7)/10=1
    rw [ha7,h6.a_low_seven]
  have hpl8 : DecimalDigits.carry P 8=0 := by
    change (P 7+DecimalDigits.carry P 7)/10=0
    rw [hp7,h6.p_low_seven]
  have har8 : DecimalDigits.carry A (N-8)=0 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      E A L N 7 hs.admissible_E hs.admissible_A hs.width_EA.symm hL7
      hs.mode_E hs.map_EA he7 hel8 her8
  exact ⟨he7,ha7,hp7,hc7,her7,her8,har8,hpr7,hcr8,hel8,hal8,hpl8⟩

private theorem eighth_fields
    (L N M V : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FirstGrowingEighthFrame L N M V 0 I H G F E A P C)
    (hL : 9≤L) (h7 : ETwoSeventhFields L N M V E A P C) :
    14≤E 8 ∧ E 8≤16 ∧ 4≤A 8 ∧ A 8≤6 ∧
      7≤P 8 ∧ P 8≤9 ∧ P 8=A 8+3 := by
  obtain ⟨⟨_hL6,_hL7,hL8⟩,⟨_hN6,_hN7,hN8⟩,
    ⟨_hM6,_hM7,hM8⟩,⟨_hV6,_hV7,hV8⟩⟩ :=
    ninth_indices L N M V hL hs.width_EA hs.width_AP hs.width_PC
  have hEr8 := reverse_frame E L 8 hs.admissible_E hL8
  have hPr8 := reverse_frame P M 8 hs.admissible_P hM8
  have hCr8 := reverse_frame C V 8 hs.admissible_C hV8
  rw [h7.e_back_eight] at hEr8
  rw [h7.c_back_eight] at hCr8
  have hEA8 := growing_emission E L 8 hs.admissible_E hL8 (by decide) hs.mode_E
  have hAP8 := growing_emission A N 8 hs.admissible_A hN8 (by decide) hs.mode_A
  have hPC8 := growing_emission P M 8 hs.admissible_P hM8 (by decide) hs.mode_P
  change nextColumns E L 8=SevenColumn.lowDigit (E 8) (DecimalDigits.carry E 8)+
    SevenColumn.lowDigit (E 7) (DecimalDigits.carry E (L-8)) at hEA8
  change nextColumns A N 8=SevenColumn.lowDigit (A 8) (DecimalDigits.carry A 8)+
    SevenColumn.lowDigit (A 7) (DecimalDigits.carry A (N-8)) at hAP8
  change nextColumns P M 8=SevenColumn.lowDigit (P 8) (DecimalDigits.carry P 8)+
    SevenColumn.lowDigit (P 7) (DecimalDigits.carry P (M-8)) at hPC8
  rw [hs.map_EA 8 hN8,h7.e_low_eight,h7.e_seven,h7.e_back_eight] at hEA8
  rw [hs.map_AP 8 hM8,h7.a_low_eight,h7.a_seven,h7.a_back_eight] at hAP8
  rw [hs.map_PC 8 hV8,h7.p_low_eight,h7.p_seven] at hPC8
  have hEA8simple : A 8=SevenColumn.lowDigit (E 8) 0 := by
    simpa only [show SevenColumn.lowDigit 9 1=0 from rfl,Nat.add_zero] using hEA8
  have hAP8simple : P 8=SevenColumn.lowDigit (A 8) 1+2 := by
    simpa only [show SevenColumn.lowDigit 12 0=2 from rfl] using hAP8
  exact e_two_growing_eighth_fields
    (E 8) (A 8) (P 8) (C 8)
    (DecimalDigits.carry E (L-9)) (DecimalDigits.carry P (M-8))
    (DecimalDigits.carry P (M-9)) (DecimalDigits.carry C (V-9))
    (hs.admissible_E.2.2.1 8 hL8)
    (port_bit E L 9 hs.admissible_E) (port_bit P M 9 hs.admissible_P)
    (port_bit C V 9 hs.admissible_C)
    hEr8 hPr8 hCr8 hEA8simple hAP8simple hPC8

structure FifteenETwoSameHistoryFrame
    (K S L N M V : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat) : Prop where
  previous_chain : FirstGrowingEighthFrame L N M V 0 I H G F E A P C
  previous_incoming : FifteenTwoGrowingFrame K S L q j I a b c d e f g h
  e_six : E 6=2
  i_seven : I 7=10
  i_eight : I 8=7
  h_six : H 6=12
  g_six : G 6=5
  f_six : F 6=11
  a_six : A 6=9
  p_six : P 6=16
  c_six : C 6=9
  e_seven : E 7=9
  a_seven : A 7=12
  p_seven : P 7=2
  c_seven : C 7=9
  p_reverse_seven : DecimalDigits.carry P (M-7)=0
  a_reverse_eight : DecimalDigits.carry A (N-8)=0
  e_eight_lower : 14≤E 8
  e_eight_upper : E 8≤16
  a_eight_lower : 4≤A 8
  a_eight_upper : A 8≤6
  p_eight_lower : 7≤P 8
  p_eight_upper : P 8≤9
  p_eight_relation : P 8=A 8+3

theorem refine_fifteen_e_two_same_history
    (K S L N M V : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hs : FirstGrowingEighthFrame L N M V 0 I H G F E A P C)
    (hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (he6 : E 6=2) :
    FifteenETwoSameHistoryFrame K S L N M V q j I H G F E A P C a b c d e f g h := by
  obtain ⟨hL9,hS8⟩ :=
    incoming_ninth_width K S L hi.source_width hi.width_qj hi.width_ji
  obtain ⟨⟨_hL6,hL7,hL8⟩,⟨_hN6,_hN7,_hN8⟩,
    ⟨_hM6,_hM7,_hM8⟩,⟨_hV6,_hV7,_hV8⟩⟩ :=
    ninth_indices L N M V hL9 hs.width_EA hs.width_AP hs.width_PC
  have h6 := sixth_fields L N M V I H G F E A P C hs hL9 hi.original_i_seventh he6
  have h7 := seventh_fields L N M V I H G F E A P C hs hL9 he6 h6
  have h8 := eighth_fields L N M V I H G F E A P C hs hL9 h7
  have hIr7 := reverse_frame I L 7 hs.admissible_I hL7
  rw [h6.i_back_seven] at hIr7
  have hIr8 := reverse_frame I L 8 hs.admissible_I hL8
  have hIH7 := nongrowing_emission I L 7 hs.admissible_I hL7 hs.mode_I
  rw [hs.map_IH 7 hL7,h6.i_low_seven] at hIH7
  have hIH8 := nongrowing_emission I L 8 hs.admissible_I hL8 hs.mode_I
  change nextColumns I L 8=SevenColumn.lowDigit (I 8)
    (SevenColumn.carry (I 7) (DecimalDigits.carry I 7))+
    SevenColumn.lowDigit (I 8) (DecimalDigits.carry I (L-9)) at hIH8
  rw [hs.map_IH 8 hL8,h6.i_low_seven] at hIH8
  have hHr7 := reverse_frame H L 7 hs.admissible_H hL7
  rw [h6.h_back_seven] at hHr7
  have hHr8 := reverse_frame H L 8 hs.admissible_H hL8
  have hHG7 := nongrowing_emission H L 7 hs.admissible_H hL7 hs.mode_H
  rw [hs.map_HG 7 hL7,h6.h_low_seven] at hHG7
  have hHG8 := nongrowing_emission H L 8 hs.admissible_H hL8 hs.mode_H
  change nextColumns H L 8=SevenColumn.lowDigit (H 8)
    (SevenColumn.carry (H 7) (DecimalDigits.carry H 7))+
    SevenColumn.lowDigit (H 8) (DecimalDigits.carry H (L-9)) at hHG8
  rw [hs.map_HG 8 hL8,h6.h_low_seven] at hHG8
  have hGr7 := reverse_frame G L 7 hs.admissible_G hL7
  rw [h6.g_back_seven] at hGr7
  have hGr8 := reverse_frame G L 8 hs.admissible_G hL8
  have hGF7 := nongrowing_emission G L 7 hs.admissible_G hL7 hs.mode_G
  rw [hs.map_GF 7 hL7,h6.g_low_seven] at hGF7
  have hGF8 := nongrowing_emission G L 8 hs.admissible_G hL8 hs.mode_G
  change nextColumns G L 8=SevenColumn.lowDigit (G 8)
    (SevenColumn.carry (G 7) (DecimalDigits.carry G 7))+
    SevenColumn.lowDigit (G 8) (DecimalDigits.carry G (L-9)) at hGF8
  rw [hs.map_GF 8 hL8,h6.g_low_seven] at hGF8
  have hFr7 := reverse_frame F L 7 hs.admissible_F hL7
  rw [h6.f_back_seven] at hFr7
  have hFr8 := reverse_frame F L 8 hs.admissible_F hL8
  have hFE7 := nongrowing_emission F L 7 hs.admissible_F hL7 hs.mode_F
  rw [hs.map_FE 7 hL7,h6.f_low_seven,h7.e_seven] at hFE7
  have hFE8 := nongrowing_emission F L 8 hs.admissible_F hL8 hs.mode_F
  change nextColumns F L 8=SevenColumn.lowDigit (F 8)
    (SevenColumn.carry (F 7) (DecimalDigits.carry F 7))+
    SevenColumn.lowDigit (F 8) (DecimalDigits.carry F (L-9)) at hFE8
  rw [hs.map_FE 8 hL8,h6.f_low_seven] at hFE8
  have hcases := e_two_backward_ninth_cases
    (I 7) (H 7) (G 7) (F 7) (I 8) (H 8) (G 8) (F 8) (E 8)
    (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    hi.original_i_eighth_upper
    (hs.admissible_I.2.2.1 8 hL8) (hs.admissible_H.2.2.1 8 hL8)
    (hs.admissible_G.2.2.1 8 hL8)
    (port_bit I L 8 hs.admissible_I) (port_bit H L 8 hs.admissible_H)
    (port_bit G L 8 hs.admissible_G) (port_bit F L 8 hs.admissible_F)
    (port_bit I L 9 hs.admissible_I) (port_bit H L 9 hs.admissible_H)
    (port_bit G L 9 hs.admissible_G) (port_bit F L 9 hs.admissible_F)
    h8.1 h8.2.1 hIr7 hHr7 hGr7 hFr7 hIH7 hHG7 hGF7 hFE7
    hIr8 hHr8 hGr8 hFr8 hIH8 hHG8 hGF8 hFE8
  have hI : I 7=10 ∧ I 8=7 := by
    rcases hcases with hcase | hcase
    · have hj7 := nine_target_forces_eleven (j 7) (I 7) g hcase.1 hi.middle_eighth_cases
      have hem := growing_emission j S 8 hi.j_admissible hS8 (by decide) hi.grow_j
      change nextColumns j S 8=SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
        SevenColumn.lowDigit (j 7) (DecimalDigits.carry j (S-8)) at hem
      rw [hi.map_ji 8 hL8,hj7,hi.middle_reverse_eight] at hem
      have hb := eleven_delayed_bound (j 8) (DecimalDigits.carry j 8) h (I 8) hi.h_bit hem
      have hbad : 15≤11 := by simpa only [hcase.2] using hb
      exact False.elim ((by decide : ¬(15≤11)) hbad)
    · exact hcase
  exact {
    previous_chain := hs
    previous_incoming := hi
    e_six := he6
    i_seven := hI.1
    i_eight := hI.2
    h_six := h6.h_six
    g_six := h6.g_six
    f_six := h6.f_six
    a_six := h6.a_six
    p_six := h6.p_six
    c_six := h6.c_six
    e_seven := h7.e_seven
    a_seven := h7.a_seven
    p_seven := h7.p_seven
    c_seven := h7.c_seven
    p_reverse_seven := h7.p_back_seven
    a_reverse_eight := h7.a_back_eight
    e_eight_lower := h8.1
    e_eight_upper := h8.2.1
    a_eight_lower := h8.2.2.1
    a_eight_upper := h8.2.2.2.1
    p_eight_lower := h8.2.2.2.2.1
    p_eight_upper := h8.2.2.2.2.2.1
    p_eight_relation := h8.2.2.2.2.2.2 }

theorem fifteen_e_two_same_history_preserves
    (K S L N M V : Nat) (q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h : Nat)
    (hs : FifteenETwoSameHistoryFrame K S L N M V q j I H G F E A P C a b c d e f g h) :
    FirstGrowingEighthFrame L N M V 0 I H G F E A P C ∧
      FifteenTwoGrowingFrame K S L q j I a b c d e f g h :=
  ⟨hs.previous_chain,hs.previous_incoming⟩

#print axioms refine_fifteen_e_two_same_history
#print axioms fifteen_e_two_same_history_preserves

end Actual196FirstGrowingFifteenETwoCoupling
