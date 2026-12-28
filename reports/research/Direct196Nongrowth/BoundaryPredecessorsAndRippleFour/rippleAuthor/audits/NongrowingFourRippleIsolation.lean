import P196.Direct196Nongrowth.NongrowingFourRippleIsolation

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.CorrectedGrowthImage
open P196.Direct196Nongrowth.NongrowingFourRippleIsolation
set_option autoImplicit false
set_option Elab.async false

example
    (u w : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hRoom : r < L)
    (hUZero : carry u L = 0) (hLow : carry u r = 1)
    (hSmall : u r ≤ 8)
    (hImage : GrowthImageTransport (nextColumns u L) w L r K) :
    FourRippleIsolation u w L r K := by
  exact nongrowing_four_ripple_isolation u w L r K
    hu hRoom hUZero hLow hSmall hImage

#print axioms P196.Direct196Nongrowth.NongrowingFourRippleIsolation.nongrowing_four_ripple_isolation
