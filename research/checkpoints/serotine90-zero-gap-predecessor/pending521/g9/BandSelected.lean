import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
A head10 followed by coefficients9/10 has a growing image bounded by2.
Numeric palindrome extraction reuses the existing Foundation theorem.
No earliest-hit assumption is hidden in the earlier-palindrome conclusion. -/
namespace P196.Direct196Nongrowth.Earlier000NineTenLowImage
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem nine_ten_carries
    (q : Nat → Nat) (L : Nat) (hHead : q 0 = 10)
    (hBand : ∀ i, i < L → q i = 9 ∨ q i = 10) :
    ∀ i, i ≤ L → 0 < i → carry q i = 1 := by
  intro i
  induction i with
  | zero =>
      intro _ hPositive
      omega
  | succ i ih =>
      intro hEnd _hPositive
      by_cases hZero : i = 0
      · subst i
        change (q 0 + 0) / 10 = 1
        rw [hHead]
      · have hPrev : carry q i = 1 := ih (by omega) (by omega)
        have hValue := hBand i (by omega)
        change (q i + carry q i) / 10 = 1
        rw [hPrev]
        rcases hValue with h9 | h10
        · rw [h9]
        · rw [h10]

theorem nine_ten_growing_image_small
    (q : Nat → Nat) (L : Nat) (hL : 0 < L) (hHead : q 0 = 10)
    (hBand : ∀ i, i < L → q i = 9 ∨ q i = 10) :
    (∀ i, i ≤ L → 0 < i → carry q i = 1) ∧
    (∀ i, i < L → output q i ≤ 1) ∧
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    (∀ i, i < L + 1 → nextColumns q L i ≤ 2) ∧
    BadWord (L + 1) (nextColumns q L) := by
  have hCarries := nine_ten_carries q L hHead hBand
  have hEnd : carry q L = 1 := hCarries L (Nat.le_refl L) hL
  have hOutput : ∀ i, i < L → output q i ≤ 1 := by
    intro i hi
    by_cases hZero : i = 0
    · subst i
      have hOut : output q 0 = 0 := by
        change (q 0 + 0) % 10 = 0
        rw [hHead]
      simpa only [hOut] using (Nat.zero_le 1)
    · have hCarry : carry q i = 1 := hCarries i (by omega) (by omega)
      rcases hBand i hi with h9 | h10
      · have hOut : output q i = 0 := by
          change (q i + carry q i) % 10 = 0
          rw [hCarry, h9]
        simpa only [hOut] using (Nat.zero_le 1)
      · have hOut : output q i = 1 := by
          change (q i + carry q i) % 10 = 1
          rw [hCarry, h10]
        simpa only [hOut] using (Nat.le_refl 1)
  have hExtended : ∀ i, extended q L i ≤ 1 := by
    intro i
    by_cases hi : i < L
    · simpa only [extended, hi, if_true] using hOutput i hi
    · simpa only [extended, hi, if_false, hEnd] using (Nat.le_refl 1)
  have hWidth : nextWidth q L = L + 1 := by
    simp only [nextWidth, hEnd, Nat.one_ne_zero, if_false]
  have hNext : ∀ i, i < L + 1 → nextColumns q L i ≤ 2 := by
    intro i _hi
    simp only [nextColumns, hEnd, Nat.one_ne_zero, if_false, columnSum, reflected]
    exact Nat.add_le_add (hExtended i) (hExtended (L + 1 - 1 - i))
  refine ⟨hCarries, hOutput, hEnd, hWidth, hNext, ?_⟩
  exact Or.inl (fun i hi => Nat.le_trans (hNext i hi) (by decide))

theorem canonical_nine_ten_palindrome_after_two
    (n L : Nat) (d : Nat → Nat) (hcan : Canonical n d L)
    (hHead : columnSum d L 0 = 10)
    (hBand : ∀ i, i < L → columnSum d L i = 9 ∨ columnSum d L i = 10) :
    Palindrome (orbit n 2) := by
  let q := columnSum d L
  have hSmall := nine_ten_growing_image_small q L hcan.1 hHead hBand
  have hWidth : nextWidth q L = L + 1 := hSmall.2.2.2.1
  have hNext : ∀ i, i < L + 1 → nextColumns q L i ≤ 2 := hSmall.2.2.2.2.1
  have hPair : iterPairs q L 1 = (L + 1, nextColumns q L) := by
    simp only [iterPairs, hWidth]
  have hLow : ∀ i, i < (iterPairs q L 1).1 → (iterPairs q L 1).2 i ≤ 9 := by
    intro i hi
    have hiNext : i < L + 1 := by simpa only [hPair] using hi
    have hBound : nextColumns q L i ≤ 9 :=
      Nat.le_trans (hNext i hiNext) (by decide)
    simpa only [hPair] using hBound
  exact iterPairs_low_palindrome n d q L 1 hcan (fun _ _ => rfl) hLow

theorem actual_nine_ten_earlier_palindrome
    (T W : Nat) (g : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hHead : columnSum g W 0 = 10)
    (hBand : ∀ i, i < W → columnSum g W i = 9 ∨ columnSum g W i = 10) :
    Palindrome (orbit 196 (T - 1)) := by
  have hPal := canonical_nine_ten_palindrome_after_two
    (orbit 196 (T - 3)) W g hg hHead hBand
  have hIndex : T - 3 + 2 = T - 1 := by omega
  rw [← LychrelCertificates.orbit_add, hIndex] at hPal
  exact hPal


#print axioms nine_ten_growing_image_small
#print axioms canonical_nine_ten_palindrome_after_two
#print axioms actual_nine_ten_earlier_palindrome
end P196.Direct196Nongrowth.Earlier000NineTenLowImage
