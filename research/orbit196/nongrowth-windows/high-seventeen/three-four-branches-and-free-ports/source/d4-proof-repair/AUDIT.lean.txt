import P196.Direct196Nongrowth.ElevenFourSmallFuture

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap

example
    (d u r q s : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hRoom : 0<i ∧ i+1<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQG : carry q L=1)
    (hDUP : nextColumns d L (i-1)=u (i-1))
    (hDU : nextColumns d L i=u i)
    (hDUN : nextColumns d L (i+1)=u (i+1))
    (hURP : nextColumns u L (i-1)=r (i-1))
    (hUR : nextColumns u L i=r i)
    (hURN : nextColumns u L (i+1)=r (i+1))
    (hRQP : nextColumns r L (i-1)=q (i-1))
    (hRQ : nextColumns r L i=q i)
    (hRQN : nextColumns r L (i+1)=q (i+1))
    (hQS : nextColumns q L i=s i)
    (hQSN : nextColumns q L (i+1)=s (i+1))
    (hD : d (i-1)=11 ∧ d i=4 ∧ d (i+1)≤4)
    (hPreviousLow : carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1) :
    (2≤d (i+1) ∧ u i=9 ∧ r i=18 ∧ q i=17 ∧ s i=9 ∧
      backCarry u L i=0 ∧ backCarry u L (i+1)=0 ∧ backCarry r L (i+1)=1) ∨
    s i=8 ∨ (q (i-1)=12 ∧ s i=2) ∨ s i=3 ∨ s (i+1)=18 := by
  exact P196.Direct196Nongrowth.ElevenFourSmallFuture.eleven_four_small_future_cases d u r q s L i hd hu hr hq hRoom hDNG hUNG hRNG hQG hDUP hDU hDUN hURP hUR hURN hRQP hRQ hRQN hQS hQSN hD hPreviousLow

#print axioms P196.Direct196Nongrowth.ElevenFourSmallFuture.eleven_four_small_future_cases

example
    (q s : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hs : Admissible (L+1) s)
    (hRoom : 2≤i ∧ i<L) (hGrow : carry q L=1)
    (hMapPrev : nextColumns q L (i-1)=s (i-1))
    (hTwelve : q (i-1)=12) (hLarge : 17≤q (i-2)) :
    carry s i=1 := by
  exact P196.Direct196Nongrowth.ElevenFourSmallFuture.twelve_after_large_growing_lower_one q s L i hq hs hRoom hGrow hMapPrev hTwelve hLarge

#print axioms P196.Direct196Nongrowth.ElevenFourSmallFuture.twelve_after_large_growing_lower_one

