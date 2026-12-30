import P196.Orbit196.NongrowthWindows.NineZero.GrowingMatchedRay
set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hi : i<N) (hGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hKNine : k i=9) (hLow : carry m i=1)
    (hMBack : backCarry m N i=0) (hKBack : backCarry k (N+1) i=0) : False := by
  exact P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible m k N i hm hk hi hGrow hMK hMNine hKNine hLow hMBack hKBack

#print axioms P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
