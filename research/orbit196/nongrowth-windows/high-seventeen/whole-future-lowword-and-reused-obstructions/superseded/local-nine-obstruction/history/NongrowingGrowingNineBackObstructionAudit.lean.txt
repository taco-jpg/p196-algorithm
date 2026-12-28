import P196.Direct196Nongrowth.NongrowingGrowingNineBackObstruction
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_nongrowing_growing_nine_back_impossible
    (r q s : Nat → Nat) (N i : Nat)
    (hr : Admissible N r) (hq : Admissible N q)
    (hs : Admissible (N+1) s)
    (hRoom : 0<i ∧ i<N)
    (hRNG : carry r N=0) (hQGrow : carry q N=1)
    (hRQ : nextColumns r N i=q i)
    (hQS : nextColumns q N i=s i)
    (hRLow : carry r i=0) (hRBack : backCarry r N i=1)
    (hQPrev : q (i-1)=9) (hQLow : carry q i=1)
    (hQBackPrev : backCarry q N (i-1)=1)
    (hQBack : backCarry q N i=1)
    (hSBack : backCarry s (N+1) i=1) : False  := by
  exact P196.Direct196Nongrowth.NongrowingGrowingNineBackObstruction.nongrowing_growing_nine_back_impossible r q s N i hr hq hs hRoom hRNG hQGrow hRQ hQS hRLow hRBack hQPrev hQLow hQBackPrev hQBack hSBack

#print axioms P196.Direct196Nongrowth.NongrowingGrowingNineBackObstruction.nongrowing_growing_nine_back_impossible
