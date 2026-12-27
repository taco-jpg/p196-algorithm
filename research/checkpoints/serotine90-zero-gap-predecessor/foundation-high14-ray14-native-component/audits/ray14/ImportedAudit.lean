import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N + 1) k)
    (hGrow : carry m N = 1)
    (hMap : ∀ r, r < N → nextColumns m N r = k r)
    (hi : i < N)
    (hM : m i = 9) (hK : k i = 9)
    (hLow : carry m i = 0)
    (hBackM : backCarry m N i = 1)
    (hBackK : backCarry k (N + 1) i = 1)  : False := by
  exact P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible m k N i hm hk hGrow hMap hi hM hK hLow hBackM hBackK

#print axioms P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible
