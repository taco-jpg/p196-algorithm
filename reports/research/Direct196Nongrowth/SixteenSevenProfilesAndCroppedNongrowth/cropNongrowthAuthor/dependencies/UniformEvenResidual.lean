import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Uniform midpoint contraction and a boundary-corrected residual. The cropped output has outer value U_r+1; no original guard or orbit realization is transported implicitly. -/
namespace P196.Direct196Nongrowth.UniformEvenResidual

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Crop (p : Nat → Nat) (r : Nat) : Nat → Nat :=
  fun i => p (r + i)

def CorrectedResidual (p u : Nat → Nat) (N r : Nat) : Prop :=
  let M := N - 2 * r
  0 < M ∧ M < N ∧ Admissible M (Crop p r) ∧
    carry (Crop p r) M = 1 ∧
    nextColumns (Crop p r) M 0 = u r + 1 ∧
    nextColumns (Crop p r) M 0 ≠ u r ∧
    (∀ i, 0 < i → i < M → nextColumns (Crop p r) M i = u (r + i))

def EvenResidual (p u : Nat → Nat) (N j r : Nat) : Prop :=
  (r = j + 1 ∨ r = j + 2) ∧
    u r ≤ 8 ∧ carry u r = 1 ∧ backCarry u (N + 1) r = 0 ∧
    carry u (r + 1) = 0 ∧ p (r - 1) = 9 ∧ p r = u r + 10 ∧
    carry p r = 0 ∧ backCarry p N r = 1 ∧ carry p (r + 1) = 1 ∧
    2 * r < N ∧ CorrectedResidual p u N r

private theorem admissible_crop
    (p : Nat → Nat) (N r : Nat) (hp : Admissible N p)
    (hRoom : 2 * r < N) (hPositive : 0 < p r) :
    Admissible (N - 2 * r) (Crop p r) := by
  refine ⟨by omega, hPositive, ?_, ?_, ?_⟩
  · intro i hi
    exact hp.2.2.1 (r + i) (by omega)
  · intro i hi
    have h := hp.2.2.2.1 (r + i) (by omega)
    have hIndex : N - 1 - (r + i) = r + (N - 2 * r - 1 - i) := by omega
    simpa only [Crop, hIndex] using h
  · intro i hi hMiddle
    have hIndex : r + i = N - 1 - (r + i) := by omega
    exact hp.2.2.2.2 (r + i) (by omega) hIndex

private theorem carry_crop_of_zero
    (p : Nat → Nat) (r : Nat) (hZero : carry p r = 0) :
    ∀ i, carry (Crop p r) i = carry p (r + i) := by
  intro i
  induction i with
  | zero => exact hZero.symm
  | succ i ih =>
      change (p (r + i) + carry (Crop p r) i) / 10 =
        (p (r + i) + carry p (r + i)) / 10
      rw [ih]

theorem first_small_return_before_midpoint
    (p u : Nat → Nat) (N r : Nat)
    (hp : Admissible N p) (hu : Admissible (N + 1) u)
    (hRoom : 1 < r ∧ r < N)
    (hOuter : p 0 = 10) (hOne : u 1 = 7)
    (hBefore : ∀ k, 1 < k → k < r → 9 ≤ u k)
    (hSmall : u r ≤ 8)
    (hPorts : p r = u r + 10 ∧ p (r - 1) = 9) :
    2 * r < N := by
  rcases hPorts with ⟨hMatch, hPrevious⟩
  have hU := hu.2.2.2.1 r (by omega)
  change u r = u (N - r) at hU
  have hP := hp.2.2.2.1 r hRoom.2
  apply Classical.byContradiction
  intro hNot
  have hN : N ≤ 2 * r := by omega
  have hPositive : 0 < N - r := by omega
  have hAtMost : N - r ≤ r := by omega
  by_cases hMiddle : N - r = r
  · have hIndex : N - 1 - r = r - 1 := by omega
    rw [hIndex, hPrevious] at hP
    omega
  · have hLess : N - r < r := by omega
    by_cases hFirst : N - r = 1
    · have hIndex : N - 1 - r = 0 := by omega
      rw [hIndex, hOuter] at hP
      rw [hFirst, hOne] at hU
      omega
    · have hLow := hBefore (N - r) (by omega) hLess
      omega

#print axioms first_small_return_before_midpoint

theorem cropped_growing_return
    (p u : Nat → Nat) (N r : Nat) (hp : Admissible N p)
    (hRoom : 0 < r ∧ 2 * r < N) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hAt : p r = u r + 10 ∧ u r ≤ 8)
    (hLow : carry p r = 0) :
    CorrectedResidual p u N r := by
  let M := N - 2 * r
  let q := Crop p r
  have hM : 0 < M := by dsimp [M]; omega
  have hSmaller : M < N := by dsimp [M]; omega
  have hq : Admissible M q :=
    admissible_crop p N r hp hRoom.2 (by omega)
  have hGrowQ : carry q M = 1 :=
    OverflowNormalizationNine.outer_large_overflow q M hq (by
      change 10 ≤ p r
      omega)
  have hLowOne : carry q 1 = 1 := by
    change (p r + 0) / 10 = 1
    rw [hAt.1]
    omega
  have hBoundary : nextColumns q M 0 = u r + 1 := by
    have h := next_column_overflow_outer q M hM hGrowQ
    change nextColumns q M 0 + 10 * carry q 1 = p r + 1 at h
    rw [hLowOne, hAt.1] at h
    omega
  have hCarry (i : Nat) : carry q i = carry p (r + i) :=
    carry_crop_of_zero p r hLow i
  have hOutput (i : Nat) : output q i = output p (r + i) := by
    change (p (r + i) + carry q i) % 10 =
      (p (r + i) + carry p (r + i)) % 10
    rw [hCarry i]
  have hInterior : ∀ i, 0 < i → i < M →
      nextColumns q M i = u (r + i) := by
    intro i hi0 hi
    have hMirror : M - i < M := by omega
    have hOriginal : r + i < N := by dsimp [M] at hi; omega
    have hOriginalMirror : N - (r + i) < N := by omega
    have hIndex : r + (M - i) = N - (r + i) := by dsimp [M]; omega
    have h : nextColumns q M i = nextColumns p N (r + i) := by
      simp only [nextColumns, hGrowQ, hGrow, Nat.one_ne_zero, if_false,
        columnSum, reflected, Nat.add_sub_cancel]
      simp only [extended, hi, hMirror, hOriginal, hOriginalMirror, if_true]
      rw [hOutput i, hOutput (M - i), hIndex]
    exact h.trans (hMap (r + i) (by omega))
  change 0 < M ∧ M < N ∧ Admissible M q ∧ carry q M = 1 ∧
    nextColumns q M 0 = u r + 1 ∧ nextColumns q M 0 ≠ u r ∧
    (∀ i, 0 < i → i < M → nextColumns q M i = u (r + i))
  exact ⟨hM, hSmaller, hq, hGrowQ, hBoundary, by omega, hInterior⟩

#print axioms cropped_growing_return

end P196.Direct196Nongrowth.UniformEvenResidual
