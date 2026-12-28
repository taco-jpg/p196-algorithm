import P196.Direct196Nongrowth.CorrectedSecondClock
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.CorrectedSecondClock
set_option autoImplicit false

example
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hv : Admissible K v)
    (hRoom : r < L) (hUZero : carry u L = 0)
    (hLow : carry u r = 1) (hSmall : u r ≤ 8)
    (hBoundary : v 0 = nextColumns u L r + 1) :
    SecondClockSplit u v L r K := by
  exact corrected_second_clock u v L r K hu hv hRoom hUZero hLow hSmall hBoundary

#print axioms P196.Direct196Nongrowth.CorrectedSecondClock.corrected_second_clock
