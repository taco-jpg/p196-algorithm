import P196.Direct196Nongrowth.SevenFourFollowingCorridor

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0) :
    10≤d i ∧ d i≤12 ∧ carry d (i+1)=1 ∧
    u i≤4 ∧ carry u (i+1)=0 ∧ r i≤9 ∧
    u i+20=2*d i+backCarry d N (i+1) ∧
    r i=2*u i+backCarry u N (i+1)  := by
  exact P196.Direct196Nongrowth.SevenFourFollowingCorridor.two_nongrowing_one_zero_zero_bounds d u r N i hd hu hr hi hDNG hUNG hDU hUR hLow hBack

#print axioms P196.Direct196Nongrowth.SevenFourFollowingCorridor.two_nongrowing_one_zero_zero_bounds

example
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a) (he : Admissible (N+2) e)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1) (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=1 ∧ a (i-1)=8 ∧ e (i-1)=16)
    (hLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1)
    (hD : 10≤d i ∧ d i≤12) :
    4≤a i ∧ a i≤6 ∧ a i+6=d i ∧ e i=d i+2 ∧
    backCarry a (N+1) i=0 ∧ carry a (i+1)=0 ∧
    backCarry e (N+2) i=1 ∧ carry e (i+1)=1 ∧
    carry f (i+1)=backCarry f N i ∧
    f i+1=a i+9*backCarry f N i ∧
    ((3≤f i ∧ f i≤5 ∧ backCarry f N i=0 ∧ carry f (i+1)=0) ∨
     (12≤f i ∧ f i≤14 ∧ backCarry f N i=1 ∧ carry f (i+1)=1))  := by
  exact P196.Direct196Nongrowth.SevenFourFollowingCorridor.three_growing_one_eight_sixteen_corridor f a e d N i hf ha he hi0 hi hFG hAG hEG hFA hAE hED hPrevious hLow hBackPrevious hD

#print axioms P196.Direct196Nongrowth.SevenFourFollowingCorridor.three_growing_one_eight_sixteen_corridor

