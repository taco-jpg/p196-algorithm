import P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (a e d : Nat → Nat) (N i : Nat)
    (ha : Admissible N a) (he : Admissible (N+1) e)
    (hi0 : 0<i) (hi : i<N)
    (hAG : carry a N=1) (hEG : carry e (N+1)=1)
    (hAE : nextColumns a N i=e i) (hED : nextColumns e (N+1) i=d i)
    (hPrev : (a (i-1)=7 ∧ e (i-1)=10) ∨
      (a (i-1)=8 ∧ e (i-1)=11))
    (hLow : carry a i=0 ∧ carry e i=1)
    (hBackPrev : backCarry a N (i-1)=0 ∧ backCarry e (N+1) (i-1)=1) :
    (a (i-1)=7 ∧ e (i-1)=10 ∧ d i≤9) ∨
    (a (i-1)=8 ∧ e (i-1)=11 ∧ d i≤11)  := by
  exact P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement.two_growing_seven_eight_following_bound a e d N i ha he hi0 hi hAG hEG hAE hED hPrev hLow hBackPrev

#print axioms P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement.two_growing_seven_eight_following_bound

example
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0)
    (hBound : d i≤9) : False  := by
  exact P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement.bounded_one_zero_zero_impossible d u r N i hd hu hr hi hDNG hUNG hDU hUR hLow hBack hBound

#print axioms P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement.bounded_one_zero_zero_impossible

example
    (d u r q : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1)
    (hBound : d i≤11) :
    d i=9 ∧ u i=9 ∧ r i=18 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=1 ∧
    backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧
    ((q i=17 ∧ backCarry r N (i+1)=0) ∨
      (q i=18 ∧ backCarry r N (i+1)=1))  := by
  exact P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement.bounded_one_zero_one_ports d u r q N i hd hu hr hi hDNG hUNG hRNG hDU hUR hRQ hLow hBack hBound

#print axioms P196.Direct196Nongrowth.TwoThreeFourFollowingRefinement.bounded_one_zero_one_ports

