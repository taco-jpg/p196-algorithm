import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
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
    (hResidue : s (i+1)%5≠2 ∧ s (i+1)%5≠3)
    (v : Nat → Nat)
    (hs : Admissible (L+4) s) (hv : Admissible (L+4) v)
    (hSNG : carry s (L+4)=0)
    (hSV : ∀ j, j<L+4 → nextColumns s (L+4) j=v j)
    (hSPrev : s i=16)
    (hExtraLow : carry s (i+1)=1 ∧ carry s i=1 ∧ carry v i=1)
    (hGuardPrev : 2*(carry s i+backCarry s (L+4) (i+1))+
      (carry v i+backCarry v (L+4) (i+1))≤5)
    (hNextResidue : s (i+2)%5≠2 ∧ s (i+2)%5≠3)
    (hQEleven : q (i+1)=11)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hDSeventeen : d (i+3)=17) :
    i+4<L ∧
    (a (i+3)=17 ∧ e (i+3)=7 ∧ u (i+3)=14 ∧ r (i+3)=8 ∧
      q (i+3)=16 ∧ s (i+3)=16 ∧ v (i+3)=14) ∧
    ((f (i+2)=9 ∧ f (i+3)=8 ∧ carry f (i+3)=0 ∧
      backCarry f L (i+2)=0 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+2)=18 ∧ carry f (i+3)=1 ∧ backCarry f L (i+2)=1 ∧
      ((f (i+3)=8 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
       (f (i+3)=17 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)))) ∧
    ((f (i+4)=4 ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
     (f (i+4)=13 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    (a (i+4)=12 ∧ e (i+4)=11 ∧ d (i+4)=9 ∧ u (i+4)=9 ∧
      r (i+4)=9 ∧ q (i+4)=18 ∧ s (i+4)=16 ∧
      v (i+4)=13+backCarry s (L+4) (i+5)) ∧
    (carry a (i+4)=1 ∧ carry e (i+4)=0 ∧
      carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
      carry q (i+4)=1 ∧ carry s (i+4)=1 ∧ carry v (i+4)=1) ∧
    (backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=1 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=0 ∧
      backCarry r (L+3) (i+4)=0 ∧ backCarry q (L+3) (i+4)=1 ∧
      backCarry s (L+4) (i+4)=1 ∧ backCarry v (L+4) (i+4)=1) ∧
    (carry a (i+5)=1 ∧ carry e (i+5)=1 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧ carry r (i+5)=0 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=1 ∧ carry v (i+5)=1 ∧
      backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) ↔
      2*backCarry s (L+4) (i+5)+backCarry v (L+4) (i+5)≤2) := by
  exact P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext.three_growing_zero_following_b_seventeen_next
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSeventeen

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSeventeenNext.three_growing_zero_following_b_seventeen_next
