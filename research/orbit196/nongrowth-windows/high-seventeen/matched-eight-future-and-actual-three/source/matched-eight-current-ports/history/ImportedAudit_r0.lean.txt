import P196.Direct196Nongrowth.MatchedEightCurrentPorts

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f a e d u r : Nat → Nat) (N i h : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hu : Admissible (N+3) u) (hr : Admissible (N+3) r)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hDNG : carry d (N+3)=0) (hUNG : carry u (N+3)=0)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hDU : nextColumns d (N+3) i=u i)
    (hUR : nextColumns u (N+3) i=r i)
    (hPrev : f (i-1)=8+9*h ∧ a (i-1)=11 ∧ e (i-1)=6)
    (hGrowLow : carry f i=h ∧ carry a i=1 ∧ carry e i=0)
    (hGrowBackPrevious : backCarry f N (i-1)=h ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=0)
    (hLow : carry d i=1 ∧ carry u i=0)
    (hBack : backCarry d (N+3) i=0 ∧ backCarry u (N+3) i=0) :
    e i=3 ∧ d i=9 ∧ u i=9 ∧ r i=18 ∧
    carry e (i+1)=0 ∧ backCarry e (N+2) i=0 ∧
    carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
    backCarry d (N+3) (i+1)=0 ∧
    backCarry u (N+3) (i+1)=0 ∧ backCarry r (N+3) i=1 := by
  exact P196.Direct196Nongrowth.MatchedEightCurrentPorts.matched_eight_current_ports f a e d u r N i h hf ha he hd hu hr hi0 hi hFG hAG hEG hDNG hUNG hFA hAE hED hDU hUR hPrev hGrowLow hGrowBackPrevious hLow hBack

#print axioms P196.Direct196Nongrowth.MatchedEightCurrentPorts.matched_eight_current_ports
