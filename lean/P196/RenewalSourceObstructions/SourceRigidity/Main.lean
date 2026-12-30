import P196.RenewalSourceObstructions.SourceRigidity.Scale
import P196.RenewalSourceObstructions.SourceRigidity.UElimination
import P196.RenewalSourceObstructions.SourceRigidity.Minimality

/-!
# Universal classification of actual three-addition X07 returns

All hypotheses concern the ordinary decimal orbit and its source/target guards.
No coefficient templates, padded-reversal identities, or scalar carry equations
are assumed. The first exit is required to be nonpalindromic; the stronger paper
condition that every term through the return is nonpalindromic implies this.
-/

namespace PaperX07Rigidity

open X07GuardBridge Lychrel196

set_option maxHeartbeats 2000000 in
/-- The full necessary classification, including the canonical palindromic inner word. -/
theorem three_addition_classification (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    let A := 10 ^ h - q
    let δ := paddedReverse h A - A
    3 ≤ h ∧ k = h + 1 ∧ Q = 11 * 10 ^ (h - 1) ∧ δ % 10 = 5 ∧
      ∃ x, 0 < x ∧ 10 ^ (h - 2) ≤ x ∧ x < 10 ^ (h - 1) ∧ Palindrome x ∧
        x + paddedReverse (h - 1) (δ / 10) = 10 ^ (h - 1) + δ / 10 := by
  obtain ⟨e⟩ := canonical_exit h q hg hexit hn
  have hp : 10 ^ h * 10 ^ (k - h) = 10 ^ k := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hguard : Q < 10 ^ h * 10 ^ (k - h) := by rw [hp]; exact hQ.2.1
  have hret : step (step (step ((10 ^ h - 1) * q))) =
      (10 ^ h * 10 ^ (k - h) - 1) * Q := by
    simpa only [orbit, hp] using hreturn
  have hz := UElimination.valuation_zero_of_source_return h q (k - h) Q e
    (by omega) hQ.1 hguard hQ.2.2 hret
  rw [e.second_step] at hret
  obtain ⟨hh3, hj1, hQfinal, x, hx0, hxlo, hxhi, hc, hpal⟩ :=
    zero_scale_return_data e hz (k - h) Q (by omega) hQ.1 hguard hQ.2.2 hret
  obtain ⟨hf, hell, _, _, _, _, _⟩ :=
    zero_scale_head e hz (k - h) Q (by omega) hQ.1 hguard hQ.2.2 hret
  have hCP := e.C_balance
  rw [hz, Nat.sub_zero, e.C_split, hell] at hCP
  have hinner := V_inner_difference h e.δ (paddedReverse h e.δ) e.P e.c
    (by omega) hf rfl e.P_balance hCP
  have hH : 10 ^ h = 10 * 10 ^ (h - 1) := by
    simpa only [Nat.pow_one] using ten_power_split h 1 (by omega)
  have hword : x + paddedReverse (h - 1) (e.δ / 10) = 10 ^ (h - 1) + e.δ / 10 := by
    rw [hc] at hinner
    omega
  obtain ⟨hh, _, _, _, _, _, _, hfirst⟩ := actual_exit_data h q hg hexit hn
  have hsame := Nat.mul_left_cancel (repunit_pos h hh) (e.first_step.symm.trans hfirst)
  have hδ : e.δ = paddedReverse h (10 ^ h - q) - (10 ^ h - q) := by omega
  rw [hδ] at hf hword
  exact ⟨hh3, by omega, hQfinal, hf, x, hx0, hxlo, hxhi, hpal, hword⟩

/-- Every actual three-addition guarded return has the unique exponent and quotient in the paper. -/
theorem three_addition_rigidity (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    3 ≤ h ∧ k = h + 1 ∧ Q = 11 * 10 ^ (h - 1) := by
  obtain ⟨hh, hk, hQ, _⟩ := three_addition_classification h q k Q hg hexit hn hk hQ hreturn
  exact ⟨hh, hk, hQ⟩

/-- In particular the exit difference must end in five, a necessary test used later in the paper. -/
theorem three_addition_exit_digit (h q k Q : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q)
    (hreturn : orbit ((10 ^ h - 1) * q) 3 = (10 ^ k - 1) * Q) :
    (paddedReverse h (10 ^ h - q) - (10 ^ h - q)) % 10 = 5 := by
  exact (three_addition_classification h q k Q hg hexit hn hk hQ hreturn).2.2.2.1

/-- Any positive-length guarded return from a nonpalindromic exit needs at least three additions. -/
theorem return_length_at_least_three (h q k Q t : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q) (ht : 0 < t)
    (hreturn : orbit ((10 ^ h - 1) * q) t = (10 ^ k - 1) * Q) : 3 ≤ t := by
  by_cases hle : 3 ≤ t
  · exact hle
  · exact False.elim (Minimality.no_guard_return_before_three h q k Q t hg hexit hn hk hQ
      (by omega) (by omega) hreturn)

/-- Complete classification of returns using at most three actual additions. -/
theorem shortest_return_classification (h q k Q t : Nat)
    (hg : Guarded h q) (hexit : 10 ^ h ≤ quotientStep q)
    (hn : ¬ Palindrome (step ((10 ^ h - 1) * q)))
    (hk : h < k) (hQ : Guarded k Q) (ht : 0 < t) (ht3 : t ≤ 3)
    (hreturn : orbit ((10 ^ h - 1) * q) t = (10 ^ k - 1) * Q) :
    t = 3 ∧ 3 ≤ h ∧ k = h + 1 ∧ Q = 11 * 10 ^ (h - 1) := by
  have htLower := return_length_at_least_three h q k Q t hg hexit hn hk hQ ht hreturn
  have htEq : t = 3 := by omega
  rw [htEq] at hreturn
  exact ⟨htEq, three_addition_rigidity h q k Q hg hexit hn hk hQ hreturn⟩

#print axioms three_addition_classification
#print axioms three_addition_rigidity
#print axioms three_addition_exit_digit
#print axioms return_length_at_least_three
#print axioms shortest_return_classification

end PaperX07Rigidity
