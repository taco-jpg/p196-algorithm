import P196.DigitCarry.Normalization.CarryCentralizer.Words

/-! The zero-preserving decimal digit-permutation classes discussed in Q09,
connected directly to ordinary numeric reverse-and-add. -/
namespace P196.PaperCarryCentralizer
open Agent120.Neutral

def digitMap (π : Nat → Nat) (n : Nat) : Nat := val 10 ((digits 10 n).map π)
def reversedDigitMap (π : Nat → Nat) (n : Nat) : Nat := revNat 10 (digitMap π n)

private theorem single_digits (n : Nat) (hn : 0 < n) (hlt : n < 10) :
    digits 10 n = [n] := by
  have hc : Canonical 10 [n] := by
    constructor
    · intro d hd; simpa using (List.mem_singleton.mp hd ▸ hlt)
    · simpa using (show n ≠ 0 by omega)
  simpa [val] using digits_val 10 (by decide) [n] hc

theorem reverse_single_digit (n : Nat) (hn : n < 10) : revNat 10 n = n := by
  by_cases hz : n = 0
  · subst n; rfl
  · simp [revNat, single_digits n (by omega) hn, val]

theorem step_single_digit (n : Nat) (hn : n < 10) : step 10 n = 2 * n := by
  simp only [step, reverse_single_digit n hn]
  omega

theorem digitMap_single (π : Nat → Nat) (h0 : π 0 = 0) (n : Nat)
    (hn : n < 10) : digitMap π n = π n := by
  by_cases hz : n = 0
  · subst n; simpa [digitMap, digits, digitsAux, val] using h0.symm
  · simp [digitMap, single_digits n (by omega) hn, val]

private theorem single_commutation (π : Nat → Nat) (h0 : π 0 = 0)
    (hb : ∀ d, d < 10 → π d < 10)
    (hcomm : ∀ n, 0 < n → step 10 (digitMap π n) = digitMap π (step 10 n))
    (d : Nat) (hd : 0 < d) (hlt : d < 10) :
    2 * π d = digitMap π (2 * d) := by
  have h := hcomm d hd
  rwa [digitMap_single π h0 d hlt, step_single_digit (π d) (hb d hlt),
    step_single_digit d hlt] at h

/-- Any zero-preserving digit permutation commuting with actual decimal
reverse-and-add is the identity. In fact only π(1)>0 and digit bounds are needed. -/
theorem ordinary_digit_map_identity (π : Nat → Nat) (h0 : π 0 = 0)
    (hb : ∀ d, d < 10 → π d < 10) (h1 : 0 < π 1)
    (hcomm : ∀ n, 0 < n → step 10 (digitMap π n) = digitMap π (step 10 n)) :
    ∀ d, d < 10 → π d = d := by
  have e1 := single_commutation π h0 hb hcomm 1 (by decide) (by decide)
  have e2 := single_commutation π h0 hb hcomm 2 (by decide) (by decide)
  have e3 := single_commutation π h0 hb hcomm 3 (by decide) (by decide)
  have e4 := single_commutation π h0 hb hcomm 4 (by decide) (by decide)
  have e5 := single_commutation π h0 hb hcomm 5 (by decide) (by decide)
  have e6 := single_commutation π h0 hb hcomm 6 (by decide) (by decide)
  have e7 := single_commutation π h0 hb hcomm 7 (by decide) (by decide)
  have e8 := single_commutation π h0 hb hcomm 8 (by decide) (by decide)
  have e9 := single_commutation π h0 hb hcomm 9 (by decide) (by decide)
  simp [digitMap, digits, digitsAux, val, h0] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hb8 := hb 8 (by decide)
  have all : π 1 = 1 ∧ π 2 = 2 ∧ π 3 = 3 ∧ π 4 = 4 ∧ π 5 = 5 ∧
      π 6 = 6 ∧ π 7 = 7 ∧ π 8 = 8 ∧ π 9 = 9 := by omega
  intro d hd
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨
      d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem reversed_single_commutation (π : Nat → Nat) (h0 : π 0 = 0)
    (hb : ∀ d, d < 10 → π d < 10)
    (hcomm : ∀ n, 0 < n →
      step 10 (reversedDigitMap π n) = reversedDigitMap π (step 10 n))
    (d : Nat) (hd : 0 < d) (hlt : d < 10) :
    2 * π d = reversedDigitMap π (2 * d) := by
  have h := hcomm d hd
  unfold reversedDigitMap at h ⊢
  rwa [digitMap_single π h0 d hlt, reverse_single_digit (π d) (hb d hlt),
    step_single_digit (π d) (hb d hlt), step_single_digit d hlt] at h

/-- Composing any such digit permutation with reversal never commutes with
ordinary reverse-and-add, even if only positive inputs are required. -/
theorem no_reversed_digit_map (π : Nat → Nat) (h0 : π 0 = 0)
    (hb : ∀ d, d < 10 → π d < 10) (h1 : 0 < π 1) :
    ¬ ∀ n, 0 < n →
      step 10 (reversedDigitMap π n) = reversedDigitMap π (step 10 n) := by
  intro hcomm
  have e1 := reversed_single_commutation π h0 hb hcomm 1 (by decide) (by decide)
  have e2 := reversed_single_commutation π h0 hb hcomm 2 (by decide) (by decide)
  have e4 := reversed_single_commutation π h0 hb hcomm 4 (by decide) (by decide)
  have e5 := reversed_single_commutation π h0 hb hcomm 5 (by decide) (by decide)
  have es (n : Nat) (hn : n < 10) : reversedDigitMap π n = π n := by
    unfold reversedDigitMap
    rw [digitMap_single π h0 n hn, reverse_single_digit (π n) (hb n hn)]
  change 2 * π 1 = reversedDigitMap π 2 at e1
  change 2 * π 2 = reversedDigitMap π 4 at e2
  change 2 * π 4 = reversedDigitMap π 8 at e4
  rw [es 2 (by decide)] at e1
  rw [es 4 (by decide)] at e2
  rw [es 8 (by decide)] at e4
  have hb8 := hb 8 (by decide)
  have hp1 : π 1 = 1 := by omega
  simp [reversedDigitMap, digitMap, digits, digitsAux, val, revNat, h0, hp1] at e5
  omega

/-- The source's simplest direct failure of reversal to commute. -/
theorem reversal_counterexample :
    step 10 (revNat 10 19) = 110 ∧ revNat 10 (step 10 19) = 11 := by decide

/-- A surjective digit map that preserves nonzero leading digits fixes zero. -/
theorem zero_of_canonical_permutation (π : Nat → Nat)
    (hsurj : ∀ d, d < 10 → ∃ e, e < 10 ∧ π e = d)
    (hcanonical : ∀ d, 0 < d → d < 10 → 0 < π d) : π 0 = 0 := by
  obtain ⟨e, he, hz⟩ := hsurj 0 (by decide)
  by_cases h0 : e = 0
  · simpa [h0] using hz
  · have hp := hcanonical e (by omega) he
    omega

/-- Complete classification for canonical decimal digit permutations. -/
theorem canonical_permutation_identity (π : Nat → Nat)
    (hb : ∀ d, d < 10 → π d < 10)
    (hsurj : ∀ d, d < 10 → ∃ e, e < 10 ∧ π e = d)
    (hcanonical : ∀ d, 0 < d → d < 10 → 0 < π d)
    (hcomm : ∀ n, 0 < n → step 10 (digitMap π n) = digitMap π (step 10 n)) :
    ∀ d, d < 10 → π d = d :=
  ordinary_digit_map_identity π (zero_of_canonical_permutation π hsurj hcanonical)
    hb (hcanonical 1 (by decide) (by decide)) hcomm

theorem no_reversed_canonical_permutation (π : Nat → Nat)
    (hb : ∀ d, d < 10 → π d < 10)
    (hsurj : ∀ d, d < 10 → ∃ e, e < 10 ∧ π e = d)
    (hcanonical : ∀ d, 0 < d → d < 10 → 0 < π d) :
    ¬ ∀ n, 0 < n →
      step 10 (reversedDigitMap π n) = reversedDigitMap π (step 10 n) :=
  no_reversed_digit_map π (zero_of_canonical_permutation π hsurj hcanonical)
    hb (hcanonical 1 (by decide) (by decide))

private theorem zero_word_value (k : Nat) : val 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val, ih]

theorem reverse_power_ten (k : Nat) : revNat 10 (10 ^ k) = 1 := by
  let D := List.replicate k 0 ++ [1]
  have hc : Canonical 10 D := by
    constructor
    · intro d hd
      simp only [D, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
      rcases hd with ⟨_, rfl⟩ | rfl <;> decide
    · simp [D]
  have hv : val 10 D = 10 ^ k := by
    simp [D, val_append, zero_word_value, val]
  have hd := digits_val 10 (by decide) D hc
  rw [hv] at hd
  simp [revNat, hd, D, List.reverse_append, val, zero_word_value]

/-- Every positive decimal-place shift fails to commute, already at n=1. -/
theorem power_ten_scaling_fails (k : Nat) (hk : 1 ≤ k) :
    step 10 (10 ^ k) ≠ 10 ^ k * step 10 1 := by
  have hp : 1 < 10 ^ k := by
    have hh := Nat.pow_lt_pow_of_lt (a := 10) (by decide) (show 0 < k by omega)
    simpa using hh
  rw [step, reverse_power_ten, step_single_digit 1 (by decide)]
  omega

theorem nines_complement_counterexample :
    step 10 4 = 8 ∧ 99 - step 10 5 = 89 := by decide

end P196.PaperCarryCentralizer
