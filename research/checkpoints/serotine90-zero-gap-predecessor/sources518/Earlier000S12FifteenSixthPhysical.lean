import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
A sixth-column bound for the SAME two nongrowing rows used by the B4=15
S12 history. The accepted folded transition and emission supply all equations. -/
namespace P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

def FifteenSixthTailPorts (r c : Nat → Nat) (L : Nat) : Prop :=
  c 5 ≤ 4 ∧ r 5 ≤ 9 ∧
  r 5 = 2 * c 5 + carry c (L - 6) ∧
  r 5 + carry r (L - 6) ≤ 9 ∧
  2 * c 5 + carry c (L - 6) + carry r (L - 6) ≤ 9 ∧
  carry c 6 = 0 ∧ carry r 6 = 0

private theorem sixth_active (L : Nat) (hL : 6 ≤ L) : 5 < L := by omega

private theorem zero_quotient_bound (x y : Nat)
    (h : (x + y) / 10 = 0) : x + y ≤ 9 := by omega

private theorem sixth_scalar (c r b d : Nat)
    (hC : c + b ≤ 9) (hR : r + d ≤ 9)
    (hEmit : r = c % 10 + (c + b) % 10) :
    c ≤ 4 ∧ r ≤ 9 ∧ r = 2 * c + b ∧
    r + d ≤ 9 ∧ 2 * c + b + d ≤ 9 := by
  have hc : c < 10 := by omega
  have hcb : c + b < 10 := by omega
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hcb] at hEmit
  refine ⟨?_, ?_, ?_, hR, ?_⟩ <;> omega

private theorem div_zero_of_four (x : Nat) (hx : x ≤ 4) :
    (x + 0) / 10 = 0 := by omega

private theorem div_zero_of_nine (x : Nat) (hx : x ≤ 9) :
    (x + 0) / 10 = 0 := by omega

theorem nongrowing_sixth_zero_reverse_bound
    (r c : Nat → Nat) (L : Nat)
    (haR : Admissible L r) (haC : Admissible L c) (hL : 6 ≤ L)
    (hFlatC : carry c L = 0)
    (hMap : ∀ i, i < L → nextColumns c L i = r i)
    (hLowR5 : carry r 5 = 0) (hLowC5 : carry c 5 = 0)
    (hBackR5 : carry r (L - 5) = 0)
    (hBackC5 : carry c (L - 5) = 0) :
    FifteenSixthTailPorts r c L := by
  have hi := sixth_active L hL
  have hStepC := folded_carry_transition c L 5 hi haC.2.2.2.1
  have hStepR := folded_carry_transition r L 5 hi haR.2.2.2.1
  have hQuotC : (c 5 + carry c (L - 6)) / 10 = 0 := by
    simpa only [hBackC5, Nat.sub_sub, Nat.reduceAdd] using hStepC.2.symm
  have hQuotR : (r 5 + carry r (L - 6)) / 10 = 0 := by
    simpa only [hBackR5, Nat.sub_sub, Nat.reduceAdd] using hStepR.2.symm
  have hEmit : r 5 = (c 5) % 10 + (c 5 + carry c (L - 6)) % 10 := by
    simpa only [hMap 5 hi, hLowC5, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd]
      using folded_emission_no_overflow c L 5 hi haC.2.2.2.1 hFlatC
  have hScalar := sixth_scalar (c 5) (r 5)
    (carry c (L - 6)) (carry r (L - 6))
    (zero_quotient_bound _ _ hQuotC) (zero_quotient_bound _ _ hQuotR) hEmit
  have hLowC6 : carry c 6 = 0 := by
    change (c 5 + carry c 5) / 10 = 0
    rw [hLowC5]
    exact div_zero_of_four _ hScalar.1
  have hLowR6 : carry r 6 = 0 := by
    change (r 5 + carry r 5) / 10 = 0
    rw [hLowR5]
    exact div_zero_of_nine _ hScalar.2.1
  exact ⟨hScalar.1, hScalar.2.1, hScalar.2.2.1,
    hScalar.2.2.2.1, hScalar.2.2.2.2, hLowC6, hLowR6⟩

#print axioms nongrowing_sixth_zero_reverse_bound
end P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical
