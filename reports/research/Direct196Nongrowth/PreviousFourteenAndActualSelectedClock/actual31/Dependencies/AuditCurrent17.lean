import P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (m k j : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hRoom : 0<i ∧ i<N)
    (hMGrow : carry m N=1) (hKNG : carry k (N+1)=0)
    (hMK : nextColumns m N i=k i)
    (hKJ : nextColumns k (N+1) i=j i)
    (hPrevious : m (i-1)=9)
    (hLow : carry m i=1 ∧ carry k i=0)
    (hBackPrevious : backCarry m N (i-1)=0)
    (hBack : backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0) : False := by
  exact P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks.growing_previous_nine_mixed_zero_backs_impossible
    m k j N i hm hk hj hRoom hMGrow hKNG hMK hKJ hPrevious hLow hBackPrevious hBack

#print axioms P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks.growing_previous_nine_mixed_zero_backs_impossible
