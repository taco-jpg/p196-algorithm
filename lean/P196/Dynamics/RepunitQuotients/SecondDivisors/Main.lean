import P196.Dynamics.RepunitQuotients.SecondDivisors.Scalar
import P196.Dynamics.RepunitQuotients.SecondDivisors.Width
import P196.Dynamics.RepunitQuotients.SecondDivisors.Inputs
import P196.Dynamics.RepunitQuotients.SecondDivisors.Source
import P196.Dynamics.RepunitQuotients.SecondDivisors.FirstExit

/-!
# Complete larger-repunit divisor census at the first two X07 exit sums

The target quotient is unrestricted. Every hypothesis in the public census
concerns the actual source guard, its exit and ordinary decimal additions.
-/

namespace PaperX07SecondDivisors

open X07GuardBridge PaperX07Rigidity Lychrel196

set_option maxHeartbeats 2000000 in
/-- Every unrestricted larger-repunit factor at the second sum is the unique exceptional case. -/
theorem second_factor_classification (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q))) (hk : h < k)
    (hfactor : step (step ((10 ^ h - 1) * q)) = (10 ^ k - 1) * Q) :
    h = 3 ∧ k = 4 ∧ Q = 555 ∧ ExceptionalInput q ∧
      step ((10 ^ h - 1) * q) = 1494504 ∧
      step (step ((10 ^ h - 1) * q)) = 5549445 := by
  obtain ⟨e⟩ := canonical_exit h q hg hexit hn
  have hQ0 := second_factor_quotient_pos h q k Q hg hfactor
  have hp : 10 ^ h * 10 ^ (k - h) = 10 ^ k := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hret : step (step ((10 ^ h - 1) * q)) = (10 ^ h * 10 ^ (k - h) - 1) * Q := by
    rwa [hp]
  obtain ⟨hz, hj, hδ5, hQeq, hCeq, hh9⟩ := second_factor_scale h q (k - h) Q e
    (by omega) hQ0 hret (canonical_delta_lower h q e hg hexit hn)
  have hh3 := second_factor_width h q e hz hδ5 hCeq hh9
  have hk4 : k = 4 := by omega
  subst h
  subst k
  have hQ555 : Q = 555 := by
    change 9 * Q = 4995 at hQeq
    omega
  have hδ := canonical_delta_source 3 q e hg hexit hn
  rw [hδ] at hδ5
  obtain ⟨_, _, hA, hless, _, _, _, _⟩ := actual_exit_data 3 q hg hexit hn
  have hδ495 := width_three_delta (1000 - q) hA hless hδ5
  have hInputs := width_three_inputs q hg hδ495
  have hvalues := exceptional_inputs_realize q hInputs
  exact ⟨rfl, rfl, hQ555, hInputs, hvalues.2.2.2⟩

/-- The complete unrestricted divisor census after an arbitrary nonpalindromic guard exit. -/
theorem larger_second_repunit_divisor_iff (h q k : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q))) (hk : h < k) :
    (10 ^ k - 1) ∣ step (step ((10 ^ h - 1) * q)) ↔
      h = 3 ∧ k = 4 ∧ ExceptionalInput q := by
  constructor
  · rintro ⟨Q, hfactor⟩
    have hs := second_factor_classification h q k Q hg hexit hn hk hfactor
    exact ⟨hs.1, hs.2.1, hs.2.2.2.1⟩
  · rintro ⟨rfl, rfl, hInputs⟩
    have hs := exceptional_inputs_realize q hInputs
    refine ⟨555, ?_⟩
    rw [hs.2.2.2.2]

/-- Every exceptional input realizes both displayed sums and the exact larger factor. -/
theorem exceptional_inputs_complete (q : Nat) (hq : ExceptionalInput q) :
    Guarded 3 q ∧ 1000 ≤ quotientStep q ∧
      ¬ Palindrome (step ((10 ^ 3 - 1) * q)) ∧
      step ((10 ^ 3 - 1) * q) = 1494504 ∧
      step (step ((10 ^ 3 - 1) * q)) = (10 ^ 4 - 1) * 555 := by
  have hs := exceptional_inputs_realize q hq
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.trans exceptional_second_factorization⟩

#print axioms first_factor_classification
#print axioms larger_first_repunit_divisor_iff
#print axioms second_factor_classification
#print axioms larger_second_repunit_divisor_iff
#print axioms exceptional_inputs_complete

end PaperX07SecondDivisors
