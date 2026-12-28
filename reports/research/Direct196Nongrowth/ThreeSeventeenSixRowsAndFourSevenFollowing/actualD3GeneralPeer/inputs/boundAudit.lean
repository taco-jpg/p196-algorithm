import P196.Direct196Nongrowth.ElevenThreeEighteenFuture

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
    (hQS : nextColumns q L i=s i)
    (hD : d (i-1)=11 ∧ d i=3 ∧ d (i+1)=18)
    (hPreviousLow : carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1) :
    u (i-1)=2 ∧ u i=8 ∧ 16≤u (i+1) ∧ u (i+1)≤17 ∧
    r (i-1)=4 ∧ r i=17 ∧ 12≤r (i+1) ∧ r (i+1)≤15 ∧
    q (i-1)=10 ∧ q i=15 ∧ s i=7 := by
  exact P196.Direct196Nongrowth.ElevenThreeEighteenFuture.eleven_three_eighteen_forces_seven d u r q s L i hd hu hr hq hRoom hDNG hUNG hRNG hQG hDUP hDU hDUN hURP hUR hURN hRQP hRQ hQS hD hPreviousLow

#print axioms P196.Direct196Nongrowth.ElevenThreeEighteenFuture.eleven_three_eighteen_forces_seven

example
    (q s : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hRoom : 2≤i ∧ i<L) (hGrow : carry q L=1)
    (hMapPrev : nextColumns q L (i-1)=s (i-1))
    (hTen : q (i-1)=10) (hLarge : 17≤q (i-2)) :
    9≤s (i-1) := by
  exact P196.Direct196Nongrowth.ElevenThreeEighteenFuture.ten_after_large_growing_previous_ge_nine q s L i hq hRoom hGrow hMapPrev hTen hLarge

#print axioms P196.Direct196Nongrowth.ElevenThreeEighteenFuture.ten_after_large_growing_previous_ge_nine

