import P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay
set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hNext : i+1<N) (hGrow : carry m N=1)
    (hMK : ∀ r, r<N+1 → nextColumns m N r=k r)
    (hMNine : m i=9) (hMLowNext : carry m (i+1)=1)
    (hMBack : backCarry m N i=0)
    (hKBackNext : backCarry k (N+1) (i+1)=0) : False  := by
  exact P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible m k N i hm hk hNext hGrow hMK hMNine hMLowNext hMBack hKBackNext

#print axioms P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible
