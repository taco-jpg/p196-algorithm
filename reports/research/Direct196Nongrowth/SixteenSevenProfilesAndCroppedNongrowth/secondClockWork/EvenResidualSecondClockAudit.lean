import P196.Direct196Nongrowth.EvenResidualSecondClock
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.UniformEvenResidual
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open P196.Direct196Nongrowth.CorrectedSecondClock
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open P196.Direct196Nongrowth.EvenResidualSecondClock

example
    (a u : Nat → Nat) (N j r : Nat)
    (hu : Admissible (N + 1) u) (hUZero : carry u (N + 1) = 0)
    (hEven : EvenResidual a u N j r)
    (hCrop : CroppedNongrowingOutput a u N r) :
    EvenResidual a u N j r ∧ CroppedNongrowingOutput a u N r ∧
    let M := N - 2 * r
    let v := nextColumns (Crop a r) M
    SecondClockSplit u (nextColumns v (M + 1)) (N + 1) r (M + 1) := by
  exact even_residual_second_clock a u N j r hu hUZero hEven hCrop

#print axioms P196.Direct196Nongrowth.EvenResidualSecondClock.even_residual_second_clock
