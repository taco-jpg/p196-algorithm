import P196.Actual196C2BOneInnerNineSeventhCoupling
import P196.Actual196C2BOneHNineOuterSeventhScalar

/-!
Continue the SAME H9 outer chain without choosing a new predecessor.
Both private folded utilities are exact copies from the current H9 core;
their accepted SixthCoupling provenance is reused with zero new credit.
The new tail application is at F -> A, start6. All other ports remain distinct.
-/
namespace Actual196C2BOneHNineOuterSeventhCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneHNineOuterSeventhScalar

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

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

structure HNineOuterSeventhRestriction
    (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat) : Prop where
  previous : HNineSeventhEighthRestriction T K L M s k R H U Q P F A E D S
  second_outer_sixth : E 5=11
  third_outer_sixth : D 5=3+DecimalDigits.carry E (M-6)
  final_sixth :
    S 5=7+2*DecimalDigits.carry E (M-6)+DecimalDigits.carry D (M-6)
  sixth_reverse_sum :
    DecimalDigits.carry E (M-6)+DecimalDigits.carry D (M-6)≤1
  final_sixth_cases : S 5=7 ∨ S 5=8 ∨ S 5=9
  wrapped_return_reverse :
    DecimalDigits.carry P (L-7)=1 →
      DecimalDigits.carry F (L-7)=1 →
        DecimalDigits.carry A (M-7)=0
  first_outer_lower_six : DecimalDigits.carry A 6=0
  second_outer_lower_six : DecimalDigits.carry E 6=1
  third_outer_lower_six : DecimalDigits.carry D 6=0
  final_seventh_cases :
    HNineOuterSeventhCases
      (DecimalDigits.carry P (L-7)) (DecimalDigits.carry F (L-7))
      (DecimalDigits.carry A (M-7))
      (DecimalDigits.carry E (M-6)) (DecimalDigits.carry D (M-6))
      (DecimalDigits.carry E (M-7)) (DecimalDigits.carry D (M-7))
      (S 5) (S 6)

theorem hnine_outer_seventh_restriction
    (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat)
    (old : HNineSeventhEighthRestriction T K L M s k R H U Q P F A E D S) :
    HNineOuterSeventhRestriction T K L M s k R H U Q P F A E D S := by
  have h := old.previous
  have hT := h.width_R
  have hK : 10≤K := by have hw:=h.width_RH; omega
  have hL : 11≤L := by have hw:=h.width_HU; omega
  have hM : 12≤M := by have hw:=h.width_FA; omega
  have p7bit := DecimalDigits.carry_bounded P L h.p_admissible.2.2.1 (L-7) (by omega)
  have f7bit := DecimalDigits.carry_bounded F L h.f_admissible.2.2.1 (L-7) (by omega)
  have a7bit := DecimalDigits.carry_bounded A M h.a_admissible.2.2.1 (M-7) (by omega)
  have e6bit := DecimalDigits.carry_bounded E M h.e_admissible.2.2.1 (M-6) (by omega)
  have d6bit := DecimalDigits.carry_bounded D M h.d_admissible.2.2.1 (M-6) (by omega)
  have e7bit := DecimalDigits.carry_bounded E M h.e_admissible.2.2.1 (M-7) (by omega)
  have d7bit := DecimalDigits.carry_bounded D M h.d_admissible.2.2.1 (M-7) (by omega)

  have ae5 := nongrowing_emission A M 5 h.a_admissible (by omega) h.nongrow_A
  rw [h.map_AE 5 (by omega),old.outer_sixth,h.a_low_five,old.outer_reverse_six] at ae5
  change E 5=11 at ae5
  have ed5 := nongrowing_emission E M 5 h.e_admissible (by omega) h.nongrow_E
  rw [h.map_ED 5 (by omega),h.e_low_five] at ed5
  have ds5 := nongrowing_emission D M 5 h.d_admissible (by omega) h.nongrow_D
  rw [h.map_DS 5 (by omega),h.d_low_five] at ds5
  have hsix := outer_sixth_small_columns
    (DecimalDigits.carry E (M-6)) (DecimalDigits.carry D (M-6))
    (E 5) (D 5) (S 5) (by omega) (by omega) ae5
    (by simpa only [SevenColumn.lowDigit] using ed5)
    (by simpa only [SevenColumn.lowDigit] using ds5)
    h.sixth_output_cases
  have hAl6 : DecimalDigits.carry A 6=0 := by
    change (A 5+DecimalDigits.carry A 5)/10=0
    rw [old.outer_sixth,h.a_low_five] <;> decide
  have hEl6 : DecimalDigits.carry E 6=1 := by
    change (E 5+DecimalDigits.carry E 5)/10=1
    rw [ae5,h.e_low_five] <;> decide
  have hDl6 : DecimalDigits.carry D 6=0 := by
    change (D 5+DecimalDigits.carry D 5)/10=0
    rw [hsix.1,h.d_low_five]
    omega
  have hFl6 : DecimalDigits.carry F 6=0 := by
    change (F 5+DecimalDigits.carry F 5)/10=0
    rw [old.return_sixth,h.f_low_five] <;> decide

  have hwrapped :
      DecimalDigits.carry P (L-7)=1 →
        DecimalDigits.carry F (L-7)=1 →
          DecimalDigits.carry A (M-7)=0 := by
    intro hc hd
    have hF6 : F 6=9 := by
      rw [old.return_seventh,hc] <;> decide
    have hFl7 : DecimalDigits.carry F 7=0 := by
      change (F 6+DecimalDigits.carry F 6)/10=0
      rw [hF6,hFl6] <;> decide
    have hz :=
      P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
        F A L M 6 h.f_admissible h.a_admissible h.width_FA.symm
        (by omega) h.grow_F h.map_FA hF6 hFl7 hd
    simpa only [Nat.reduceAdd] using hz

  have ae6 := nongrowing_emission A M 6 h.a_admissible (by omega) h.nongrow_A
  rw [h.map_AE 6 (by omega),hAl6,old.outer_seventh] at ae6
  have eb6 := reverse_frame E M 6 h.e_admissible (by omega)
  have ed6 := nongrowing_emission E M 6 h.e_admissible (by omega) h.nongrow_E
  rw [h.map_ED 6 (by omega),hEl6] at ed6
  have db6 := reverse_frame D M 6 h.d_admissible (by omega)
  have ds6 := nongrowing_emission D M 6 h.d_admissible (by omega) h.nongrow_D
  rw [h.map_DS 6 (by omega),hDl6] at ds6
  have hcases := outer_seventh_correlated_cases
    (DecimalDigits.carry P (L-7)) (DecimalDigits.carry F (L-7))
    (DecimalDigits.carry A (M-7))
    (DecimalDigits.carry E (M-6)) (DecimalDigits.carry D (M-6))
    (DecimalDigits.carry E (M-7)) (DecimalDigits.carry D (M-7))
    (E 6) (D 6) (S 5) (S 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hsix.2.2.1 hsix.2.1 old.outer_seventh_boundary hwrapped
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using ae6)
    (by simpa only [SevenColumn.carry] using eb6)
    (by simpa only [SevenColumn.lowDigit] using ed6)
    (by simpa only [SevenColumn.carry] using db6)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using ds6)
  exact ⟨old,ae5,hsix.1,hsix.2.1,hsix.2.2.1,hsix.2.2.2,
    hwrapped,hAl6,hEl6,hDl6,hcases⟩

#print axioms hnine_outer_seventh_restriction

end Actual196C2BOneHNineOuterSeventhCoupling
