import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1)
    (hZero : f (i+1)=0)
    (u r q s : Nat → Nat)
    (hd : Admissible (L+3) d) (hu : Admissible (L+3) u)
    (hr : Admissible (L+3) r) (hq : Admissible (L+3) q)
    (hDNG : carry d (L+3)=0) (hUNG : carry u (L+3)=0)
    (hRNG : carry r (L+3)=0) (hQG : carry q (L+3)=1)
    (hDU : ∀ j, j<L+3 → nextColumns d (L+3) j=u j)
    (hUR : ∀ j, j<L+3 → nextColumns u (L+3) j=r j)
    (hRQ : ∀ j, j<L+3 → nextColumns r (L+3) j=q j)
    (hQS : ∀ j, j<L+3 → nextColumns q (L+3) j=s j)
    (hQPrev : q i=17)
    (hFutureLow : carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
      carry r (i+1)=1 ∧ carry q (i+1)=1)
    (hFutureBack : backCarry u (L+3) (i+1)=0 ∧
      backCarry r (L+3) (i+1)=0)
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3) :
    a (i+3)=d (i+3) ∧ 9≤d (i+3) ∧
    ((a (i+3)=9 ∧ e (i+3)=9 ∧ d (i+3)=9 ∧
      carry a (i+4)=0 ∧ carry e (i+4)=1) ∨
     (10≤a (i+3) ∧ a (i+3)≤18 ∧ e (i+3)+10=a (i+3) ∧
      d (i+3)=e (i+3)+10 ∧ carry a (i+4)=1 ∧ carry e (i+4)=0)) := by
  exact P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingSuccessorInverse.three_growing_zero_following_successor_inverse_ports
