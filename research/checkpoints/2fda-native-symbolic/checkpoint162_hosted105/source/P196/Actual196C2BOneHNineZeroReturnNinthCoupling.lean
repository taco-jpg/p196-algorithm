import P196.Actual196C2BOneHNineZeroReturnEighthCoupling
import P196.Actual196C2BOneHNineZeroReturnNinthScalar

/-!
Continue the SAME full H9 maps at index8 under the three retained
zero-return ports. The complete previous record is retained, and all
other port cases remain. No new width, age or original entrance premise.
The three private folded utilities are exact attributed H9 copies.
-/
namespace Actual196C2BOneHNineZeroReturnNinthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneHNineZeroReturnEighthCoupling
open Actual196C2BOneHNineZeroReturnNinthScalar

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

structure HNineZeroReturnNinthFrame
    (K : Nat) (R H U Q P : Nat → Nat) : Prop where
  inner_reverse_eight_zero : DecimalDigits.carry H (K-8)=0
  inner_ninth_lower : 3≤H 8
  inner_ninth_upper : H 8≤6
  first_ninth : U 8=H 8+1
  first_ninth_lower : 4≤U 8
  first_ninth_upper : U 8≤7
  second_ninth_lower : 9≤Q 8
  second_ninth_upper : Q 8≤14
  third_ninth_upper : P 8≤9
  parent_ninth_cases :
    (1≤R 8 ∧ R 8≤4) ∨ (10≤R 8 ∧ R 8≤13)
  inner_lower_nine_zero : DecimalDigits.carry H 9=0

structure HNineOuterNinthRestriction
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat) : Prop where
  previous : HNineOuterEighthRestriction T K L M s k R H U Q P F A E D S
  zero_return_ninth :
    DecimalDigits.carry P (L-7)=1 →
    DecimalDigits.carry F (L-7)=0 →
    DecimalDigits.carry A (M-7)=0 →
      HNineZeroReturnNinthFrame K R H U Q P

private theorem zero_return_ninth_values
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat)
    (old : HNineOuterEighthRestriction T K L M s k R H U Q P F A E D S)
    (hc : DecimalDigits.carry P (L-7)=1)
    (hd : DecimalDigits.carry F (L-7)=0)
    (ha : DecimalDigits.carry A (M-7)=0) :
    HNineZeroReturnNinthFrame K R H U Q P := by
  have old7 := old.previous
  have old6 := old7.previous
  have h := old6.previous
  have z := old.zero_return hc hd ha
  have hT := h.width_R
  have hK : 10≤K := by have hw:=h.width_RH; omega
  have hL : 11≤L := by have hw:=h.width_HU; omega

  have hRl8 : DecimalDigits.carry R 8=1 := by
    change (R 7+DecimalDigits.carry R 7)/10=1
    rw [z.parent_eighth,old6.parent_lower_seven] <;> decide
  have hHl8 : DecimalDigits.carry H 8=0 := by
    change (H 7+DecimalDigits.carry H 7)/10=0
    rw [z.inner_eighth,old6.inner_lower_seven] <;> decide
  have u7bit := DecimalDigits.carry_bounded U L h.u_admissible.2.2.1 7 (by omega)
  have q7bit := DecimalDigits.carry_bounded Q L h.q_admissible.2.2.1 7 (by omega)
  have hUl8 : DecimalDigits.carry U 8=0 := by
    change (U 7+DecimalDigits.carry U 7)/10=0
    rw [z.first_eighth]
    omega
  have hQl8 : DecimalDigits.carry Q 8=1 := by
    change (Q 7+DecimalDigits.carry Q 7)/10=1
    rw [z.second_eighth]
    omega

  have rr8bit := DecimalDigits.carry_bounded R T h.r_admissible.2.2.1 (T-8) (by omega)
  have rr9bit := DecimalDigits.carry_bounded R T h.r_admissible.2.2.1 (T-9) (by omega)
  have hr8bit := DecimalDigits.carry_bounded H K h.h_admissible.2.2.1 (K-8) (by omega)
  have hr9bit := DecimalDigits.carry_bounded H K h.h_admissible.2.2.1 (K-9) (by omega)
  have ur9bit := DecimalDigits.carry_bounded U L h.u_admissible.2.2.1 (L-9) (by omega)
  have qr9bit := DecimalDigits.carry_bounded Q L h.q_admissible.2.2.1 (L-9) (by omega)
  have r8bound := h.r_admissible.2.2.1 8 (by omega)

  have rb8 := reverse_frame R T 8 h.r_admissible (by omega)
  have hb8 := reverse_frame H K 8 h.h_admissible (by omega)
  have ub8 := reverse_frame U L 8 h.u_admissible (by omega)
  rw [z.first_reverse_eight_zero] at ub8
  have qb8 := reverse_frame Q L 8 h.q_admissible (by omega)
  rw [z.second_reverse_eight_one] at qb8
  have pb8 := reverse_frame P L 8 h.p_admissible (by omega)
  rw [z.third_reverse_eight_zero] at pb8

  have rh8 := growing_emission R T 8 h.r_admissible (by omega) (by omega) h.grow_R
  rw [h.map_RH 8 (by omega),hRl8,z.parent_eighth] at rh8
  have hu8 := growing_emission H K 8 h.h_admissible (by omega) (by omega) h.grow_H
  rw [h.map_HU 8 (by omega),hHl8,z.inner_eighth] at hu8
  have uq8 := nongrowing_emission U L 8 h.u_admissible (by omega) h.nongrow_U
  rw [h.map_UQ 8 (by omega),hUl8] at uq8
  have qp8 := nongrowing_emission Q L 8 h.q_admissible (by omega) h.nongrow_Q
  rw [h.map_QP 8 (by omega),hQl8] at qp8

  have scalar := hnine_zero_return_ninth_ranges
    (R 8) (H 8) (U 8) (Q 8) (P 8)
    (DecimalDigits.carry R (T-8)) (DecimalDigits.carry R (T-9))
    (DecimalDigits.carry H (K-8)) (DecimalDigits.carry H (K-9))
    (DecimalDigits.carry U (L-9)) (DecimalDigits.carry Q (L-9))
    (DecimalDigits.carry P (L-9))
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by simpa only [SevenColumn.carry] using rb8)
    (by simpa only [SevenColumn.carry] using hb8)
    (by simpa only [SevenColumn.carry] using ub8)
    (by simpa only [SevenColumn.carry] using qb8)
    (by simpa only [SevenColumn.carry] using pb8)
    (by simpa only [SevenColumn.lowDigit] using rh8)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using hu8)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using uq8)
    (by simpa only [SevenColumn.lowDigit] using qp8)
  rcases scalar with ⟨hr8,hHl,hHu,hU,hUl,hUu,hQl,hQu,hP,hR⟩
  have hHl9 : DecimalDigits.carry H 9=0 := by
    change (H 8+DecimalDigits.carry H 8)/10=0
    rw [hHl8]
    omega
  exact ⟨hr8,hHl,hHu,hU,hUl,hUu,hQl,hQu,hP,hR,hHl9⟩

theorem hnine_outer_ninth_restriction
    (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat)
    (old : HNineOuterEighthRestriction T K L M s k R H U Q P F A E D S) :
    HNineOuterNinthRestriction T K L M s k R H U Q P F A E D S := by
  exact ⟨old,zero_return_ninth_values T K L M s k R H U Q P F A E D S old⟩

#print axioms hnine_outer_ninth_restriction

end Actual196C2BOneHNineZeroReturnNinthCoupling
