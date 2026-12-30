import P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap

example
    (f a e : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hPrevious : f (i-1)=9 ∧ a (i-1)=13)
    (hLow : carry f i=0 ∧ carry a i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=1)
    (hSmall : f i≤9) :
    carry f (i+1)=0 ∧ a i=f i+9 ∧ carry a (i+1)=1 ∧
    e i=f i+3+backCarry a (N+1) i ∧
    (backCarry e (N+2) i=0 → f i≤5) ∧
    (backCarry e (N+2) i=1 → 5≤f i) := by
  exact P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing.two_growing_nine_thirteen_small_profiles f a e N i hf ha he hRoom hFG hAG hFA hAE hPrevious hLow hBackPrevious hSmall

#print axioms P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing.two_growing_nine_thirteen_small_profiles
