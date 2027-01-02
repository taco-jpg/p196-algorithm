import P196.Foundations.LychrelDigitSums

/-! A general exact alias used by the odd-outer Pal4 defect relay.
This file proves the arithmetic alias, not the complete variable-stock
five-clock relay or decimal Lychrel existence. -/
namespace PalLeadingAlias
open Lychrel196 DecimalDigits

def trailing (d : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then 0 else d (i - 1)

def leading (d : Nat → Nat) (m i : Nat) : Nat :=
  if i = 0 then d 0 - 1 else if i = m then 1 else d i

theorem value_trailing (d : Nat → Nat) (m : Nat) :
    value (trailing d) (m + 1) = 10 * value d m := by
  rw [value_shift]
  have heq : value (fun i => trailing d (i + 1)) m = value d m := by
    apply value_congr
    intro i _
    simp [trailing]
  rw [heq]
  simp [trailing]

theorem value_leading (d : Nat → Nat) (m : Nat)
    (hm : 0 < m) (hu : 0 < d 0) :
    value (leading d m) (m + 1) = 10 ^ m + value d m - 1 := by
  have hs : value (leading d m) m + 1 = value d m := by
    cases m with
    | zero => omega
    | succ k =>
      simp only [value_shift]
      have heq : value (fun i => leading d (k + 1) (i + 1)) k =
          value (fun i => d (i + 1)) k := by
        apply value_congr
        intro i hi
        have hn : i + 1 ≠ k + 1 := by omega
        simp [leading, hn]
      rw [heq]
      simp only [leading, ↓reduceIte]
      omega
  have hl : leading d m m = 1 := by
    simp [leading, Nat.ne_of_gt hm]
  rw [value, hl]
  omega

/-- A palindrome with an occupied units place has two exact
same-next representatives: decrease its units then prepend 1,
or append a 0. The true width of both representatives is m+1. -/
theorem same_step_words (d : Nat → Nat) (m : Nat)
    (hm : 0 < m) (hu : 0 < d 0)
    (hd : ∀ i, i < m → d i ≤ 9)
    (hp : ∀ i, i < m → d i = d (m - 1 - i)) :
    step (value (leading d m) (m + 1)) =
      step (value (trailing d) (m + 1)) := by
  have h0 : d 0 = d (m - 1) := by
    simpa using hp 0 hm
  have hbl : ∀ i, i < m + 1 → leading d m i ≤ 9 := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      have h := hd 0 hm
      simp only [leading, ↓reduceIte]
      omega
    · by_cases ht : i = m
      · simp [leading, hz, ht, Nat.ne_of_gt hm]
      · simpa [leading, hz, ht] using hd i (by omega)
  have hbt : ∀ i, i < m + 1 → trailing d i ≤ 9 := by
    intro i hi
    by_cases hz : i = 0
    · simp [trailing, hz]
    · simpa [trailing, hz] using hd (i - 1) (by omega)
  have hll : m + 1 = 0 ∨ 0 < leading d m (m + 1 - 1) := by
    right
    simp [leading, Nat.ne_of_gt hm]
  have hlt : m + 1 = 0 ∨ 0 < trailing d (m + 1 - 1) := by
    right
    simpa [trailing, Nat.ne_of_gt hm, ← h0] using hu
  change value (leading d m) (m+1) +
      reverse10 (value (leading d m) (m+1)) =
    value (trailing d) (m+1) +
      reverse10 (value (trailing d) (m+1))
  rw [reverse10_value _ _ hbl hll, reverse10_value _ _ hbt hlt]
  rw [← value_add, ← value_add]
  apply value_congr
  intro i hi
  have hidx : m + 1 - 1 - i = m - i := by omega
  simp only [reflected, hidx]
  by_cases hz : i = 0
  · subst i
    simp only [Nat.sub_zero, leading, trailing, ↓reduceIte,
      Nat.ne_of_gt hm, if_false, if_true, ← h0]
    omega
  · by_cases ht : i = m
    · subst i
      simp only [Nat.sub_self, leading, trailing, ↓reduceIte,
        Nat.ne_of_gt hm, if_false, if_true, ← h0]
      omega
    · have hlt' : i < m := by omega
      have hj0 : m-i ≠ 0 := by omega
      have hjm : m-i ≠ m := by omega
      have h1 := hp i hlt'
      have h2 := hp (m-i) (by omega)
      have e1 : m - 1 - i = m - i - 1 := by omega
      have e2 : m - 1 - (m-i) = i - 1 := by omega
      rw [e1] at h1
      rw [e2] at h2
      simp only [leading, trailing, hz, ht, hj0, hjm, if_false]
      omega

theorem same_step_numeric (d : Nat → Nat) (m : Nat)
    (hm : 0 < m) (hu : 0 < d 0)
    (hd : ∀ i, i < m → d i ≤ 9)
    (hp : ∀ i, i < m → d i = d (m - 1 - i)) :
    step (10 ^ m + value d m - 1) = step (10 * value d m) := by
  rw [← value_leading d m hm hu, ← value_trailing d m]
  exact same_step_words d m hm hu hd hp

#print axioms value_trailing
#print axioms value_leading
#print axioms same_step_words
#print axioms same_step_numeric

end PalLeadingAlias
