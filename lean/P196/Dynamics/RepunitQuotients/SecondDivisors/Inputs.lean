import P196.Dynamics.RepunitQuotients.SecondDivisors.SignedOuter

/-! The exact exceptional width-three inputs, after the all-width argument forces that width. -/

namespace PaperX07SecondDivisors

open X07GuardBridge PaperX07Rigidity Lychrel196

def ExceptionalInput (q : Nat) : Prop :=
  q = 965 ∨ q = 884 ∨ q = 713 ∨ q = 632 ∨ q = 551

theorem width_three_delta (A : Nat) (hA : A < 1000)
    (hless : A < paddedReverse 3 A) (hf : (paddedReverse 3 A - A) % 10 = 5) :
    paddedReverse 3 A - A = 495 := by
  have hD : ((paddedReverse 3 A - A : Nat) : Int) = difference 3 A := by
    unfold difference
    omega
  obtain ⟨v, hv, he, _, _⟩ := positive_difference_outer 1 A 5 hA
    (by change 0 < difference 3 A; unfold difference; omega) (by decide) (by decide)
    (by change difference 3 A % 10 = (5 : Int); omega)
  have hE : difference 1 v = 0 := by
    unfold difference
    rw [reverse_one, Nat.mod_eq_of_lt hv]
    omega
  rw [hE] at he
  change difference 3 A = (495 : Int) at he
  omega

/-- The five cases follow from the actual three digits and the source charge, without a width census. -/
theorem width_three_inputs (q : Nat) (hg : Guarded 3 q)
    (hδ : paddedReverse 3 (1000 - q) - (1000 - q) = 495) : ExceptionalInput q := by
  have hq0 := hg.1
  have hqH : q < 1000 := hg.2.1
  have hq9 := hg.2.2
  have hA : 1000 - q < 10 ^ (1 + 2) := by omega
  obtain ⟨a, v, b, ha, hv, hb, hword, hD⟩ := outer_digits 1 (1000 - q) hA
  have hE : difference 1 v = 0 := by
    unfold difference
    rw [reverse_one, Nat.mod_eq_of_lt hv]
    omega
  rw [hE] at hD
  simp only [Int.mul_zero, Int.add_zero] at hD
  have hD495 : difference 3 (1000 - q) = 495 := by
    unfold difference
    omega
  change difference 3 (1000 - q) = ((a : Int) - (b : Int)) * 99 at hD
  have hab : (a : Int) - (b : Int) = 5 := by omega
  change 1000 - q = a + 10 * (v + 10 * b) at hword
  change v < 10 at hv
  simp only [Nat.mul_add] at hword
  unfold ExceptionalInput
  have hbCases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every listed quotient is an actual nonpalindromic exit with the exceptional second sum. -/
theorem exceptional_inputs_realize (q : Nat) (hq : ExceptionalInput q) :
    Guarded 3 q ∧ 1000 ≤ quotientStep q ∧
      ¬ Palindrome (step ((10 ^ 3 - 1) * q)) ∧
      step ((10 ^ 3 - 1) * q) = 1494504 ∧
      step (step ((10 ^ 3 - 1) * q)) = 5549445 := by
  have hs : Guarded 3 q ∧ ¬ Palindrome (step ((10 ^ 3 - 1) * q)) ∧
      step ((10 ^ 3 - 1) * q) = 1494504 ∧ step (step ((10 ^ 3 - 1) * q)) = 5549445 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> unfold Guarded Palindrome <;> decide
  have hF := guarded_step 3 q hs.1
  rw [hs.2.2.1] at hF
  change 1494504 = 999 * quotientStep q at hF
  exact ⟨hs.1, by omega, hs.2⟩

theorem exceptional_second_factorization : 5549445 = (10 ^ 4 - 1) * 555 := by decide

theorem exceptional_quotient_charge : 555 % 9 = 6 := by decide

end PaperX07SecondDivisors
