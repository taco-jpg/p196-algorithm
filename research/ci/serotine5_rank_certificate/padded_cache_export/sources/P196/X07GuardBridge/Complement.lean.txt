import P196.Foundations.LychrelDigitSums

/-! Exact one-step palindrome criterion for canonical complementary halves.
This is used at the boundary of the X07 guard; it is not an infinite-orbit claim. -/

namespace X07GuardBridge

open DecimalDigits

/-- Opposite positions within the low half have column sums adding to eighteen. -/
theorem complement_column_pair (d : Nat → Nat) (h : Nat)
    (hcomp : ∀ i, i < h → d i + d (h + i) = 9)
    (i : Nat) (hi : i < h) :
    columnSum d (2 * h) i + columnSum d (2 * h) (h - 1 - i) = 18 := by
  have hj : h - 1 - i < h := by omega
  have h0 := hcomp i hi
  have h1 := hcomp (h - 1 - i) hj
  have e0 : 2 * h - 1 - i = h + (h - 1 - i) := by omega
  have e1 : 2 * h - 1 - (h - 1 - i) = h + i := by omega
  simp only [columnSum, reflected, e0, e1]
  omega

/-- An actual addition from complementary halves is palindromic exactly when
the low half is symmetric. The growing-output alternative is impossible. -/
theorem complement_halves_step_palindrome_iff (d : Nat → Nat) (h : Nat)
    (hh : 0 < h) (hd : ∀ i, i < 2 * h → d i ≤ 9)
    (hlead : 0 < d (2 * h - 1))
    (hcomp : ∀ i, i < h → d i + d (h + i) = 9) :
    Lychrel196.Palindrome (Lychrel196.step (value d (2 * h))) ↔
      ∀ i, i < h → d i = d (h - 1 - i) := by
  rw [step_palindrome_iff d (2 * h) (by omega) hd hlead]
  constructor
  · intro hp
    rcases hp with hsmall | ⟨_, hbig⟩
    · intro i hi
      have hj : h - 1 - i < h := by omega
      have hc := complement_column_pair d h hcomp i hi
      have ha := hsmall i (by omega)
      have hb := hsmall (h - 1 - i) (by omega)
      have hs : columnSum d (2 * h) i = 9 := by omega
      have hhcomp := hcomp (h - 1 - i) hj
      have he : 2 * h - 1 - i = h + (h - 1 - i) := by omega
      simp only [columnSum, reflected, he] at hs
      omega
    · have hc := complement_column_pair d h hcomp 0 (by omega)
      have ha := hbig 0 (by omega)
      have hb := hbig (h - 1 - 0) (by omega)
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  · intro hs
    left
    have low : ∀ i, i < h → columnSum d (2 * h) i = 9 := by
      intro i hi
      have hj : h - 1 - i < h := by omega
      have hc := hcomp (h - 1 - i) hj
      have he : 2 * h - 1 - i = h + (h - 1 - i) := by omega
      simp only [columnSum, reflected, he]
      rw [hs i hi]
      exact hc
    intro i hi
    by_cases hil : i < h
    · rw [low i hil]
      omega
    · rw [columnSum_symmetric d (2 * h) i hi,
        low (2 * h - 1 - i) (by omega)]
      omega

/-- A mirrored pair of nines forbids a palindromic next ordinary addition. -/
theorem step_nonpal_of_mirrored_nines (d : Nat → Nat) (L i : Nat)
    (hL : 0 < L) (hd : ∀ j, j < L → d j ≤ 9)
    (hlead : 0 < d (L - 1)) (hi : i < L)
    (ha : d i = 9) (hb : d (L - 1 - i) = 9) :
    ¬ Lychrel196.Palindrome (Lychrel196.step (value d L)) := by
  intro hp
  have hc : columnSum d L i = 18 := by simp [columnSum, reflected, ha, hb]
  rcases (step_palindrome_iff d L hL hd hlead).mp hp with hs | ⟨_, hg⟩
  · have := hs i hi
    omega
  · have := hg i hi
    omega

end X07GuardBridge
