import P196.Actual196C2BOneHNineOuterSeventhCoupling
import P196.Actual196C2BOneHNineZeroReturnEighthScalar

/-!
Continue the SAME full H9 maps at index7. The previous complete record
remains a field. The selected zero-return case is derived conditionally;
all other outer port cases remain. No age or width premise is added.
The three private folded utilities retain their exact H9-core attribution.
-/
namespace Actual196C2BOneHNineZeroReturnEighthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneHNineOuterSeventhCoupling
open Actual196C2BOneHNineZeroReturnEighthScalar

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

structure HNineZeroReturnEighthFrame
    (L M : Nat) (R H U Q P F A E D S : Nat → Nat) : Prop where
  return_zero : F 7=0
  outer_nine : A 7=9
  outer_reverse_eight_zero : DecimalDigits.carry A (M-8)=0
  second_outer_nine : E 7=9
  second_outer_next_reverse :
    DecimalDigits.carry E (M-8)=DecimalDigits.carry E (M-7)
  two_port_sum :
    1≤DecimalDigits.carry E (M-7)+DecimalDigits.carry D (M-7)
  third_and_final_cases :
    ((DecimalDigits.carry E (M-7)=0 ∧
      DecimalDigits.carry D (M-7)=1 ∧ D 7=18 ∧
      S 7=16+DecimalDigits.carry D (M-8)) ∨
     (DecimalDigits.carry E (M-7)=1 ∧ D 7=9 ∧
      DecimalDigits.carry D (M-8)=DecimalDigits.carry D (M-7) ∧
      ((DecimalDigits.carry D (M-7)=0 ∧ S 7=18) ∨
       (DecimalDigits.carry D (M-7)=1 ∧ S 7=9))))
  inner_eighth : H 7=1
  first_eighth : U 7=7
  first_reverse_eight_zero : DecimalDigits.carry U (L-8)=0
  second_eighth : Q 7=14
  second_reverse_eight_one : DecimalDigits.carry Q (L-8)=1
  third_eighth : P 7=10
  third_reverse_eight_zero : DecimalDigits.carry P (L-8)=0
  parent_eighth : R 7=11

structure HNineOuterEighthRestriction
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat) : Prop where
  previous : HNineOuterSeventhRestriction T K L M s k R H U Q P F A E D S
  zero_return :
    DecimalDigits.carry P (L-7)=1 →
    DecimalDigits.carry F (L-7)=0 →
    DecimalDigits.carry A (M-7)=0 →
      HNineZeroReturnEighthFrame L M R H U Q P F A E D S
  no_seventh_two : S 6≠2

private theorem zero_return_values
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat)
    (old : HNineOuterSeventhRestriction T K L M s k R H U Q P F A E D S)
    (hc : DecimalDigits.carry P (L-7)=1)
    (hd : DecimalDigits.carry F (L-7)=0)
    (ha : DecimalDigits.carry A (M-7)=0) :
    HNineZeroReturnEighthFrame L M R H U Q P F A E D S := by
  have r := old.previous
  have h := r.previous
  have hT := h.width_R
  have hK : 10≤K := by have hw:=h.width_RH; omega
  have hL : 11≤L := by have hw:=h.width_HU; omega
  have hM : 12≤M := by have hw:=h.width_FA; omega
  have e8bit := DecimalDigits.carry_bounded E M h.e_admissible.2.2.1 (M-8) (by omega)
  have d8bit := DecimalDigits.carry_bounded D M h.d_admissible.2.2.1 (M-8) (by omega)
  have e7bit := DecimalDigits.carry_bounded E M h.e_admissible.2.2.1 (M-7) (by omega)
  have hF6 : F 6=9 := by rw [r.return_seventh,hc]
  have hFl6 : DecimalDigits.carry F 6=0 := by
    change (F 5+DecimalDigits.carry F 5)/10=0
    rw [r.return_sixth,h.f_low_five] <;> decide
  have hFl7 : DecimalDigits.carry F 7=0 := by
    change (F 6+DecimalDigits.carry F 6)/10=0
    rw [hF6,hFl6] <;> decide
  have hAl7 : DecimalDigits.carry A 7=1 := r.outer_lower_seven.trans hc
  have ae6 := nongrowing_emission A M 6 h.a_admissible (by omega) h.nongrow_A
  rw [h.map_AE 6 (by omega),old.first_outer_lower_six,
    r.outer_seventh,hc,hd,ha] at ae6
  have hE6 : E 6=0 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] using ae6
  have hEl7 : DecimalDigits.carry E 7=0 := by
    change (E 6+DecimalDigits.carry E 6)/10=0
    rw [hE6,old.second_outer_lower_six] <;> decide
  have ed6 := nongrowing_emission E M 6 h.e_admissible (by omega) h.nongrow_E
  rw [h.map_ED 6 (by omega),hE6,old.second_outer_lower_six] at ed6
  have hD6 : D 6≤2 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.zero_add,Nat.reduceMod] at ed6
    omega
  have hDl7 : DecimalDigits.carry D 7=0 := by
    change (D 6+DecimalDigits.carry D 6)/10=0
    rw [old.third_outer_lower_six]
    omega
  have fb7 := reverse_frame F L 7 h.f_admissible (by omega)
  rw [hd] at fb7
  have hF7bound : F 7≤9 := by
    simp only [SevenColumn.carry] at fb7
    omega
  have fa7 := growing_emission F L 7 h.f_admissible (by omega) (by omega) h.grow_F
  rw [h.map_FA 7 (by omega),hFl7,hF6,hd] at fa7
  have ab7 := reverse_frame A M 7 h.a_admissible (by omega)
  rw [ha] at ab7
  have ae7 := nongrowing_emission A M 7 h.a_admissible (by omega) h.nongrow_A
  rw [h.map_AE 7 (by omega),hAl7] at ae7
  have eb7 := reverse_frame E M 7 h.e_admissible (by omega)
  have ed7 := nongrowing_emission E M 7 h.e_admissible (by omega) h.nongrow_E
  rw [h.map_ED 7 (by omega),hEl7] at ed7
  have db7 := reverse_frame D M 7 h.d_admissible (by omega)
  have ds7 := nongrowing_emission D M 7 h.d_admissible (by omega) h.nongrow_D
  rw [h.map_DS 7 (by omega),hDl7] at ds7
  have tail := zero_return_outer_eighth
    (F 7) (A 7) (E 7) (D 7) (S 7)
    (DecimalDigits.carry A (M-8))
    (DecimalDigits.carry E (M-8)) (DecimalDigits.carry D (M-8))
    (DecimalDigits.carry E (M-7)) (DecimalDigits.carry D (M-7))
    hF7bound (by omega) (by omega)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using fa7)
    (by simpa only [SevenColumn.carry] using ab7)
    (by simpa only [SevenColumn.lowDigit] using ae7)
    (by simpa only [SevenColumn.carry] using eb7)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using ed7)
    (by simpa only [SevenColumn.carry] using db7)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using ds7)
  rcases tail with ⟨hf0,hA9,ha8,hE9,he8,hsum,htail⟩

  have u8bit := DecimalDigits.carry_bounded U L h.u_admissible.2.2.1 (L-8) (by omega)
  have q8bit := DecimalDigits.carry_bounded Q L h.q_admissible.2.2.1 (L-8) (by omega)
  have p8bit := DecimalDigits.carry_bounded P L h.p_admissible.2.2.1 (L-8) (by omega)
  have u6bit := DecimalDigits.carry_bounded U L h.u_admissible.2.2.1 6 (by omega)
  have q6bit := DecimalDigits.carry_bounded Q L h.q_admissible.2.2.1 6 (by omega)
  have p6bit := DecimalDigits.carry_bounded P L h.p_admissible.2.2.1 6 (by omega)
  have hUl7 : DecimalDigits.carry U 7=0 := by
    change (U 6+DecimalDigits.carry U 6)/10=0
    rw [r.first_seventh]
    omega
  have hQl7 : DecimalDigits.carry Q 7=1 := by
    change (Q 6+DecimalDigits.carry Q 6)/10=1
    rw [r.second_seventh]
    omega
  have hPl7 : DecimalDigits.carry P 7=0 := by
    change (P 6+DecimalDigits.carry P 6)/10=0
    rw [r.third_seventh]
    omega
  have hu7 := growing_emission H K 7 h.h_admissible (by omega) (by omega) h.grow_H
  rw [h.map_HU 7 (by omega),r.inner_lower_seven,
    r.inner_seventh,r.inner_reverse_seven] at hu7
  have ub7 := reverse_frame U L 7 h.u_admissible (by omega)
  rw [r.first_reverse_seven] at ub7
  have uq7 := nongrowing_emission U L 7 h.u_admissible (by omega) h.nongrow_U
  rw [h.map_UQ 7 (by omega),hUl7] at uq7
  have qb7 := reverse_frame Q L 7 h.q_admissible (by omega)
  rw [r.second_reverse_seven] at qb7
  have qp7 := nongrowing_emission Q L 7 h.q_admissible (by omega) h.nongrow_Q
  rw [h.map_QP 7 (by omega),hQl7] at qp7
  have pb7 := reverse_frame P L 7 h.p_admissible (by omega)
  rw [hc] at pb7
  have pf7 := nongrowing_emission P L 7 h.p_admissible (by omega) h.nongrow_P
  rw [h.map_PF 7 (by omega),hPl7] at pf7
  have inner := zero_return_inner_eighth
    (H 7) (U 7) (Q 7) (P 7) (F 7)
    (DecimalDigits.carry U (L-8)) (DecimalDigits.carry Q (L-8))
    (DecimalDigits.carry P (L-8))
    r.inner_eighth_cases (by omega) (by omega) (by omega)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using hu7)
    (by simpa only [SevenColumn.carry] using ub7)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using uq7)
    (by simpa only [SevenColumn.carry] using qb7)
    (by simpa only [SevenColumn.lowDigit] using qp7)
    (by simpa only [SevenColumn.carry] using pb7)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using pf7) hf0
  rcases inner with ⟨hH7,hU7,hu8,hQ7,hq8,hP7,hp8⟩
  have rh7 := growing_emission R T 7 h.r_admissible (by omega) (by omega) h.grow_R
  rw [h.map_RH 7 (by omega),r.parent_lower_seven,
    r.parent_seventh,r.parent_reverse_seven] at rh7
  have hR7 : R 7=11 := by
    have hrange := r.parent_eighth_cases
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at rh7
    omega
  exact ⟨hf0,hA9,ha8,hE9,he8,hsum,htail,hH7,hU7,hu8,hQ7,hq8,hP7,hp8,hR7⟩

theorem hnine_outer_eighth_restriction
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat)
    (old : HNineOuterSeventhRestriction T K L M s k R H U Q P F A E D S) :
    HNineOuterEighthRestriction T K L M s k R H U Q P F A E D S := by
  have hzero := zero_return_values T K L M s k R H U Q P F A E D S old
  refine ⟨old,hzero,?_⟩
  intro htwo
  have h := old.previous.previous
  have hzbit := DecimalDigits.carry_bounded D M h.d_admissible.2.2.1 (M-7) (by omega)
  have hselect := seventh_two_selects_zero_return
    (DecimalDigits.carry P (L-7)) (DecimalDigits.carry F (L-7))
    (DecimalDigits.carry A (M-7))
    (DecimalDigits.carry E (M-6)) (DecimalDigits.carry D (M-6))
    (DecimalDigits.carry E (M-7)) (DecimalDigits.carry D (M-7))
    (S 5) (S 6) (by omega) old.final_seventh_cases htwo
  rcases hselect with ⟨hc,hd,ha,_hb,_hg,he,hz,_hv⟩
  have hout := hzero hc hd ha
  have hsum := hout.two_port_sum
  rw [he,hz] at hsum
  omega

#print axioms hnine_outer_eighth_restriction

end Actual196C2BOneHNineZeroReturnEighthCoupling
