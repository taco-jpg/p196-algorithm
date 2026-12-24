import P196.Direct196Overflow.AZeroEarlierMiddle
import P196.Direct196Overflow.AZeroEarlierSeven

/-! Exact continuation of the two surviving local A histories. -/
namespace Direct196Overflow.AZeroSurvivingMiddle
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem eleven_nine_scalar (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcarry : b = (a + c) / 10)
    (he : 9 = (a + 1) % 10 + (11 + b) % 10) :
    (a = 7 ∧ b = 0) ∨ (a = 16 ∧ b = 1) := by
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with hzero | hone
  · rw [hzero] at he hcarry
    exact Or.inl ⟨by omega,hzero⟩
  · rw [hone] at he hcarry
    exact Or.inr ⟨by omega,hone⟩

private theorem sixteen_seven_scalar (a b c : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcarry : b = (a + c) / 10)
    (he : 7 = (a + 1) % 10 + (16 + b) % 10) :
    (a = 0 ∧ b = 0) ∨ (a = 9 ∧ b = 1 ∧ c = 1) := by
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with hzero | hone
  · rw [hzero] at he hcarry
    exact Or.inl ⟨by omega,hzero⟩
  · rw [hone] at he hcarry
    exact Or.inr ⟨by omega,hone,by omega⟩

/-- Actual output2,9 after source9 fixes source11,7 or11,16
and the corresponding reflected carry of the SAME complete row. -/
theorem overflow_two_nine_source_cases (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : 1 ≤ i) (hfit : i + 1 < L)
    (hc : DecimalDigits.carry q L = 1)
    (hprev : q (i - 1) = 9)
    (hlo : DecimalDigits.carry q i = 1)
    (hfirst : nextColumns q L i = 2)
    (hsecond : nextColumns q L (i + 1) = 9) :
    q i = 11 ∧
      ((q (i + 1) = 7 ∧ DecimalDigits.carry q (L - (i + 1)) = 0) ∨
       (q (i + 1) = 16 ∧ DecimalDigits.carry q (L - (i + 1)) = 1)) := by
  have hqi := (AZeroEarlierMiddle.overflow_two_next_bound
    q L i ha hi hfit hc hprev hlo hfirst).1
  have hlow : DecimalDigits.carry q (i + 1) = 1 := by
    change (q i + DecimalDigits.carry q i) / 10 = 1
    rw [hqi,hlo]
  have hd := folded_delay_update q L i (by omega) ha.2.2.2.1
  rw [hqi] at hd
  have he := folded_emission_overflow q L (i + 1) hfit hc
  rw [hsecond,hlow,hd,
    show L - 1 - i = L - (i + 1) by omega] at he
  have hp := (folded_carry_transition q L (i + 1) hfit ha.2.2.2.1).2
  have hqj := ha.2.2.1 (i + 1) hfit
  have hb := carry_bounded q L ha.2.2.1 (L - (i + 1)) (by omega)
  have hbnext := carry_bounded q L ha.2.2.1 (L - 1 - (i + 1)) (by omega)
  exact ⟨hqi,eleven_nine_scalar (q (i + 1))
    (DecimalDigits.carry q (L - (i + 1)))
    (DecimalDigits.carry q (L - 1 - (i + 1))) hqj hb hbnext hp he⟩

/-- Actual output7,7 after source9 fixes source16,0 or16,9.
The9 alternative also retains the next actual reflected carry1. -/
theorem overflow_seven_seven_source_cases (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : 1 ≤ i) (hfit : i + 1 < L)
    (hc : DecimalDigits.carry q L = 1)
    (hprev : q (i - 1) = 9)
    (hlo : DecimalDigits.carry q i = 1)
    (hfirst : nextColumns q L i = 7)
    (hsecond : nextColumns q L (i + 1) = 7) :
    q i = 16 ∧
      ((q (i + 1) = 0 ∧ DecimalDigits.carry q (L - (i + 1)) = 0) ∨
       (q (i + 1) = 9 ∧ DecimalDigits.carry q (L - (i + 1)) = 1 ∧
        DecimalDigits.carry q (L - 1 - (i + 1)) = 1)) := by
  have hqi := (AZeroEarlierSeven.overflow_seven_next_lower
    q L i ha hi hfit hc hprev hlo hfirst).1
  have hlow : DecimalDigits.carry q (i + 1) = 1 := by
    change (q i + DecimalDigits.carry q i) / 10 = 1
    rw [hqi,hlo]
  have hd := folded_delay_update q L i (by omega) ha.2.2.2.1
  rw [hqi] at hd
  have he := folded_emission_overflow q L (i + 1) hfit hc
  rw [hsecond,hlow,hd,
    show L - 1 - i = L - (i + 1) by omega] at he
  have hp := (folded_carry_transition q L (i + 1) hfit ha.2.2.2.1).2
  have hqj := ha.2.2.1 (i + 1) hfit
  have hb := carry_bounded q L ha.2.2.1 (L - (i + 1)) (by omega)
  have hbnext := carry_bounded q L ha.2.2.1 (L - 1 - (i + 1)) (by omega)
  exact ⟨hqi,sixteen_seven_scalar (q (i + 1))
    (DecimalDigits.carry q (L - (i + 1)))
    (DecimalDigits.carry q (L - 1 - (i + 1))) hqj hb hbnext hp he⟩

#print axioms overflow_two_nine_source_cases
#print axioms overflow_seven_seven_source_cases
end Direct196Overflow.AZeroSurvivingMiddle
