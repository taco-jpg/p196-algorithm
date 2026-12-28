import P196.Direct196Nongrowth.UniformEvenResidual

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.UniformEvenResidual

example
    (p u : Nat → Nat) (N r : Nat)
    (hp : Admissible N p) (hu : Admissible (N + 1) u)
    (hRoom : 1 < r ∧ r < N)
    (hOuter : p 0 = 10) (hOne : u 1 = 7)
    (hBefore : ∀ k, 1 < k → k < r → 9 ≤ u k)
    (hSmall : u r ≤ 8)
    (hPorts : p r = u r + 10 ∧ p (r - 1) = 9) :
    2 * r < N := by
  exact P196.Direct196Nongrowth.UniformEvenResidual.first_small_return_before_midpoint p u N r hp hu hRoom hOuter hOne hBefore hSmall hPorts

#print axioms P196.Direct196Nongrowth.UniformEvenResidual.first_small_return_before_midpoint

example
    (p u : Nat → Nat) (N r : Nat) (hp : Admissible N p)
    (hRoom : 0 < r ∧ 2 * r < N) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hAt : p r = u r + 10 ∧ u r ≤ 8)
    (hLow : carry p r = 0) :
    CorrectedResidual p u N r := by
  exact P196.Direct196Nongrowth.UniformEvenResidual.cropped_growing_return p u N r hp hRoom hGrow hMap hAt hLow

#print axioms P196.Direct196Nongrowth.UniformEvenResidual.cropped_growing_return

