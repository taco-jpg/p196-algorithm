import P196.Orbit196.NongrowthWindows.Incoming.ThreeStepExteriorActualClock

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourThreeIncomingActualClock

set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : b 0 = 2) (hN : b (W - 1) = 3)
    (h1 : b 1 = 2) (hR1 : b (W - 2) = 2)
    (h2 : b 2 = 5) (hR2 : b (W - 3) = 4) : False := by
  exact @Direct196Nongrowth.KFourThreeIncomingActualClock.actual_clock_exterior_obstruction k W b hk hb h0 hN h1 hR1 h2 hR2

#print axioms Direct196Nongrowth.KFourThreeIncomingActualClock.actual_clock_exterior_obstruction

example
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (hB0 : columnSum b W 0 = 5)
    (hB1 : columnSum b W 1 = 4)
    (hB2 : columnSum b W 2 = 9) :
    ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5) := by
  exact @Direct196Nongrowth.KFourThreeIncomingActualClock.actual_clock_sum549_not_low225 k W b hk hb hB0 hB1 hB2

#print axioms Direct196Nongrowth.KFourThreeIncomingActualClock.actual_clock_sum549_not_low225

