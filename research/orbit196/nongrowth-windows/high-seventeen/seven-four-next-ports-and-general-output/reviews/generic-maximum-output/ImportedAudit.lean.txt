import P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_nongrowing_maximum_one_back_nine_impossible
    (q s v : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hNext : i+1<N) (hQGrow : carry q N=1)
    (hQS : ∀ r, r<N → nextColumns q N r=s r)
    (hQNine : q i=9) (hQBack : backCarry q N i=1)
    (hQLowNext : carry q (i+1)=0)
    (hSNG : carry s (N+1)=0)
    (hSV : nextColumns s (N+1) i=v i)
    (hMaximum : v i+18=2*s i) :
    False  := by
  exact P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction.nongrowing_maximum_one_back_nine_impossible q s v N i hq hs hNext hQGrow hQS hQNine hQBack hQLowNext hSNG hSV hMaximum

#print axioms P196.Direct196Nongrowth.GrowingNineMaximumOutputObstruction.nongrowing_maximum_one_back_nine_impossible
