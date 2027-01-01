import P196.Foundations.LychrelDigitSums

/-!
# Odd digit mass excludes every actual reverse-and-add palindrome

The existing exact predecessor and digit-mass alternatives imply a
uniform parity obstruction, including true overflow and zero. A
hypothetical all-time odd carry count extracts a positive-step
Lychrel witness. No such witness is asserted here.
-/

namespace DecimalMass

open Lychrel196 DecimalDigits

theorem palindrome_step_digitSum_even (n : Nat)
    (hp : Palindrome (step n)) : digitSum (step n) % 2 = 0 := by
  rcases palindrome_step_digitSum_all n hp with h | h <;> omega

theorem exceptional_digitSum_multiple_four (n : Nat)
    (h : 11 * digitSum (step n) = 4 * digitSum n) :
    digitSum (step n) % 4 = 0 := by
  omega

theorem nonpalindrome_of_odd_digitSum_step (n : Nat)
    (h : digitSum (step n) % 2 = 1) : ¬ Palindrome (step n) := by
  intro hp
  have he := palindrome_step_digitSum_even n hp
  omega

theorem odd_carryCount_iff_odd_digitSum_step (d : Nat → Nat) (L : Nat)
    (hd : ∀ i, i < L → d i ≤ 9)
    (hlead : L = 0 ∨ 0 < d (L - 1)) :
    carryCount (columnSum d L) L % 2 = 1 ↔
      digitSum (step (value d L)) % 2 = 1 := by
  have hb := digitSum_step_balance d L hd hlead
  omega

theorem step_isLychrel_of_odd_digitSum_orbit (n : Nat)
    (hs : ∀ k, digitSum (orbit n (k + 1)) % 2 = 1) :
    IsLychrel (step n) := by
  intro k
  rw [orbit_from_step]
  change ¬ Palindrome (step (orbit n k))
  apply nonpalindrome_of_odd_digitSum_step
  exact hs k

theorem existence_of_odd_digitSum_orbit
    (h : ∃ n, 0 < n ∧ ∀ k, digitSum (orbit n (k + 1)) % 2 = 1) :
    DecimalLychrelExistence := by
  obtain ⟨n, _, hs⟩ := h
  exact ⟨step n, step_isLychrel_of_odd_digitSum_orbit n hs⟩

#print axioms palindrome_step_digitSum_even
#print axioms exceptional_digitSum_multiple_four
#print axioms nonpalindrome_of_odd_digitSum_step
#print axioms odd_carryCount_iff_odd_digitSum_step
#print axioms step_isLychrel_of_odd_digitSum_orbit
#print axioms existence_of_odd_digitSum_orbit

end DecimalMass
