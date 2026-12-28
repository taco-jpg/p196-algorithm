import P196.Direct196Nongrowth.EvenResidualGrowthRippleFour

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.UniformEvenResidual
open P196.Direct196Nongrowth.CorrectedGrowthImage
open P196.Direct196Nongrowth.CorrectedSecondClock
open P196.Direct196Nongrowth.EvenResidualGrowthImage
open P196.Direct196Nongrowth.NongrowingFourRippleIsolation
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
set_option autoImplicit false
set_option Elab.async false

example
    (a u : Nat → Nat) (N j r : Nat)
    (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0)
    (hEven : EvenResidual a u N j r)
    (hCrop : CroppedNongrowingOutput a u N r) :
    ((EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧
      let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1)) ∧
    (let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      let w := nextColumns v (M + 1)
      carry w (M + 1) = 1 →
        GrowthImageTransport (nextColumns u (N + 1)) w (N + 1) r (M + 1) ∧
        CroppedGrowthPhases u w N j r (M + 1))) ∧
    (let M := N - 2 * r
      let v := nextColumns (Crop a r) M
      let w := nextColumns v (M + 1)
      carry w (M + 1) = 1 →
        FourRippleIsolation u w (N + 1) r (M + 1)) := by
  exact P196.Direct196Nongrowth.EvenResidualGrowthRippleFour.even_residual_growth_ripple_four a u N j r hu hUZero hEven hCrop

#print axioms P196.Direct196Nongrowth.EvenResidualGrowthRippleFour.even_residual_growth_ripple_four
