import P196.RenewalSourceObstructions.SecondDivisors.SignedOuter
import P196.RenewalSourceObstructions.SourceRigidity.Canonical

/-! Identification of the scalar proof data with the actual guarded source. -/

namespace PaperX07SecondDivisors

open X07GuardBridge PaperX07Rigidity Lychrel196

theorem canonical_delta_source (h q : Nat) (e : CanonicalExit h q)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q))) :
    e.δ = paddedReverse h (10 ^ h - q) - (10 ^ h - q) := by
  obtain ⟨hh, _, _, _, _, _, _, hfirst⟩ := actual_exit_data h q hg hexit hn
  have hsame := Nat.mul_left_cancel (repunit_pos h hh) (e.first_step.symm.trans hfirst)
  omega

theorem canonical_delta_lower (h q : Nat) (e : CanonicalExit h q)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q))) :
    e.δ % 10 = 5 → 4 * 10 ^ h < 10 * e.δ := by
  intro hf
  have hδ := canonical_delta_source h q e hg hexit hn
  obtain ⟨_, _, hA, hless, _, _, _, _⟩ := actual_exit_data h q hg hexit hn
  rw [hδ] at hf ⊢
  exact source_delta_lower h (10 ^ h - q) hA hless hf

theorem second_factor_quotient_pos (h q k Q : Nat) (hg : Guarded h q)
    (hfactor : step (step ((10 ^ h - 1) * q)) = (10 ^ k - 1) * Q) : 0 < Q := by
  obtain ⟨hm, hmh, _, _⟩ := guarded_digit_bounds h q hg
  have hN : 0 < (10 ^ h - 1) * q := Nat.mul_pos (repunit_pos h (by omega)) hg.1
  by_cases hQ : Q = 0
  · rw [hQ, Nat.mul_zero] at hfactor
    simp only [step] at hfactor
    omega
  · omega

end PaperX07SecondDivisors
