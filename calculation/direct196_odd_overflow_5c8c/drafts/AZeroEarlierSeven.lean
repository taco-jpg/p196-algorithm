import P196.Foundations.LychrelDigitSums

/-!
A second same-row delayed-output bound for the actual A history.
After source9 with incoming low carry1, overflow output7 forces
source16, so the next actual delayed digit is6 or7.
-/
namespace Direct196Overflow.AZeroEarlierSeven
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem middle_scalar (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcarry : b = (a + c) / 10)
    (he : 7 = (a + 1) % 10 + (9 + b) % 10) :
    a = 16 := by
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he hcarry
    omega

/-- Both outputs and reflected carries belong to the SAME complete row. -/
theorem overflow_seven_next_lower (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : 1 ≤ i) (hfit : i + 1 < L)
    (hc : DecimalDigits.carry q L = 1)
    (hprev : q (i - 1) = 9)
    (hlo : DecimalDigits.carry q i = 1)
    (hout : nextColumns q L i = 7) :
    q i = 16 ∧ 6 ≤ nextColumns q L (i + 1) := by
  have hqi := ha.2.2.1 i (by omega)
  have hb := carry_bounded q L ha.2.2.1 (L - i) (by omega)
  have hbnext := carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  have hdprev := folded_delay_update q L (i - 1) (by omega) ha.2.2.2.1
  have hdprev' : extended q L (L - i) =
      (9 + DecimalDigits.carry q (L - i)) % 10 := by
    simpa only [show i - 1 + 1 = i by omega,
      show L - 1 - (i - 1) = L - i by omega,hprev] using hdprev
  have he := folded_emission_overflow q L i (by omega) hc
  rw [hout,hlo,hdprev'] at he
  have hp := (folded_carry_transition q L i (by omega) ha.2.2.2.1).2
  have hvalue : q i = 16 :=
    middle_scalar (q i) (DecimalDigits.carry q (L - i))
      (DecimalDigits.carry q (L - 1 - i)) hqi hb hbnext hp he
  have hdnext := folded_delay_update q L i (by omega) ha.2.2.2.1
  rw [hvalue] at hdnext
  have hdelay : 6 ≤ (16 + DecimalDigits.carry q (L - 1 - i)) % 10 := by
    omega
  have he_next := folded_emission_overflow q L (i + 1) hfit hc
  rw [hdnext] at he_next
  refine ⟨hvalue,?_⟩
  calc
    6 ≤ (16 + DecimalDigits.carry q (L - 1 - i)) % 10 := hdelay
    _ ≤ (q (i + 1) + DecimalDigits.carry q (i + 1)) % 10 +
        (16 + DecimalDigits.carry q (L - 1 - i)) % 10 := Nat.le_add_left _ _
    _ = nextColumns q L (i + 1) := he_next.symm

#print axioms overflow_seven_next_lower
end Direct196Overflow.AZeroEarlierSeven
