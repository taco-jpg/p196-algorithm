import P196.DigitCarry.Flux.MovingCorridorFlux.Physical
import P196.DigitCarry.Flux.MovingCorridorFlux.Cyclic

/-! A kernel-checked ordinary-decimal example showing why moved-cut mass cannot be omitted. -/
namespace MovingCorridorFlux.BoundaryExample

open Agent120.Neutral

private def P := coeffField (pairs (digits 10 19))
private def Q := coeffField (pairs (digits 10 (step 10 19)))
private def A := lowCarryField 10 (pairs (digits 10 19))
private def B := highCarryField 10 (pairs (digits 10 19))

/-- The ordinary step is 19 -> 110, including its canonical zero units digit. -/
theorem ordinary_step : step 10 19 = 110 := by decide +kernel

/-- Dropping the two moved-cut terms gives a false residue even in this small genuine step. -/
theorem moving_terms_required :
    window Q 0 2 % 9 ≠
      (window P 1 2 + window P 0 1 + A 1 - A 2 + B 1 - B 0) % 9 := by
  decide +kernel

/-- The complete formula retains the entering outer coefficient and gives the correct residue. -/
theorem complete_moving_identity :
    window Q 0 2 % 9 =
      (window P 1 2 + window P 0 1 + A 1 - A 2 + B 1 - B 0 +
       window Q 2 2 - window Q 1 0) % 9 := by
  decide +kernel

end MovingCorridorFlux.BoundaryExample

#print axioms MovingCorridorFlux.BoundaryExample.moving_terms_required
#print axioms MovingCorridorFlux.BoundaryExample.complete_moving_identity
