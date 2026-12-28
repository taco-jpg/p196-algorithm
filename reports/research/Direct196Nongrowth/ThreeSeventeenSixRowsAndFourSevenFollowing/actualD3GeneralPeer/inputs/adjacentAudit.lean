import P196.Direct196Nongrowth.PreviousLargeSevenGuardObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

example : ∀ (s v : Nat → Nat) (L i : Nat)
    (hs : Admissible L s) (hRoom : 0<i ∧ i<L)
    (hPrevious : 9≤s (i-1)) (hSeven : s i=7)
    (hPreviousGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i-1))
      (carry s (i-1)+backCarry s L ((i-1)+1))
      (carry v (i-1)+backCarry v L ((i-1)+1)))
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+backCarry s L (i+1))
      (carry v i+backCarry v L (i+1))), False := by
  intro s v L i hs hRoom hPrevious hSeven hPreviousGuard hGuard
  exact P196.Direct196Nongrowth.PreviousLargeSevenGuardObstruction.previous_large_seven_guard_impossible s v L i hs hRoom hPrevious hSeven hPreviousGuard hGuard

#print axioms P196.Direct196Nongrowth.PreviousLargeSevenGuardObstruction.previous_large_seven_guard_impossible
