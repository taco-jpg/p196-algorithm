import P196.Foundations.LychrelDigitSums

/-!
A local constraint on one complete admissible row and its actual carry
stream. An overflowing output2 immediately after source9, with low carry1,
forces source11 and bounds the next emitted coefficient by11.
-/
namespace Direct196Overflow.AZeroEarlierMiddle

open DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem middle_scalar (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcarry : b = (a + c) / 10)
    (he : 2 = (a + 1) % 10 + (9 + b) % 10) :
    a = 11 := by
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with hzero | hone
  · rw [hzero] at he
    omega
  · rw [hone] at he hcarry
    omega

/-- Both reflected ports and both output coefficients belong to the same
actual overflowing step. No free input carry or history assumption is used. -/
theorem overflow_two_next_bound (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : 1 ≤ i) (hfit : i + 1 < L)
    (hc : DecimalDigits.carry q L = 1)
    (hprev : q (i - 1) = 9)
    (hlo : DecimalDigits.carry q i = 1)
    (hout : nextColumns q L i = 2) :
    q i = 11 ∧ nextColumns q L (i + 1) ≤ 11 := by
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
  have hvalue : q i = 11 :=
    middle_scalar (q i) (DecimalDigits.carry q (L - i))
      (DecimalDigits.carry q (L - 1 - i)) hqi hb hbnext hp he
  have hdnext := folded_delay_update q L i (by omega) ha.2.2.2.1
  rw [hvalue] at hdnext
  have hdelay : (11 + DecimalDigits.carry q (L - 1 - i)) % 10 ≤ 2 := by
    omega
  have he_next := folded_emission_overflow q L (i + 1) hfit hc
  rw [hdnext] at he_next
  have hlow : (q (i + 1) + DecimalDigits.carry q (i + 1)) % 10 ≤ 9 := by
    have hmod := Nat.mod_lt
      (q (i + 1) + DecimalDigits.carry q (i + 1)) (by decide : 0 < 10)
    omega
  refine ⟨hvalue,?_⟩
  calc
    nextColumns q L (i + 1) =
        (q (i + 1) + DecimalDigits.carry q (i + 1)) % 10 +
          (11 + DecimalDigits.carry q (L - 1 - i)) % 10 := he_next
    _ ≤ 9 + 2 := Nat.add_le_add hlow hdelay
    _ = 11 := rfl

#print axioms overflow_two_next_bound

end Direct196Overflow.AZeroEarlierMiddle
