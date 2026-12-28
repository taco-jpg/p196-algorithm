import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4))) :
    ((d (i+3)=12 ∨ d (i+3)=13) ∧
    (f (i+2)=9 → f (i+3)=3 ∨ f (i+3)=4) ∧
    s (i+1)=9 ∧ s (i+2)=9 ∧
    carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
    backCarry s (L+4) (i+1)=0 ∧ backCarry s (L+4) (i+2)=0 ∧
    backCarry s (L+4) (i+3)=0 ∧ v (i+2)=9 ∧
    carry v (i+2)=1 ∧ carry v (i+3)=1 ∧ s (i+3)≤9 ∧
    v (i+3)+10*carry s (i+4)=
      2*s (i+3)+1+backCarry s (L+4) (i+4) ∧
    ((s (i+3)%5=1 ∧ backCarry s (L+4) (i+4)=1) →
      backCarry v (L+4) (i+4)=0) ∧
    (((s (i+3)=0 ∨ s (i+3)=1) ∧
      1≤v (i+3) ∧ v (i+3)≤4 ∧
      carry s (i+4)=0 ∧ carry v (i+4)=0 ∧
      backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=4 ∧ (v (i+3)=9 ∨ v (i+3)=10) ∧
      carry s (i+4)=0 ∧ carry v (i+4)=1 ∧
      ((backCarry s (L+4) (i+4)=0 ∧
        backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4)) ∨
       (backCarry s (L+4) (i+4)=1 ∧ backCarry v (L+4) (i+3)=1))) ∨
     ((s (i+3)=5 ∨ s (i+3)=6) ∧
      11≤v (i+3) ∧ v (i+3)≤14 ∧
      carry s (i+4)=0 ∧ carry v (i+4)=1 ∧
      backCarry v (L+4) (i+3)=1) ∨
     (s (i+3)=9 ∧ v (i+3)=9 ∧
      carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
      backCarry s (L+4) (i+4)=0 ∧
      backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4)))) ∧
    (s (i+3)=9 ∧ v (i+3)=9 ∧
    carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
    backCarry s (L+4) (i+4)=0 ∧
    backCarry v (L+4) (i+3)=backCarry v (L+4) (i+4) ∧
    carry d (i+4)=1 ∧ backCarry d (L+3) (i+4)=1 ∧
    carry u (i+4)=0 ∧ backCarry u (L+3) (i+4)=0 ∧
    carry r (i+4)=1 ∧
    ((d (i+3)=12 ∧ u (i+3)=5 ∧ r (i+3)=10 ∧ q (i+3)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧ carry q (i+4)=0 ∧
      backCarry q (L+3) (i+3)=0 ∧
      (f (i+2)=9 → f (i+3)=3)) ∨
     (d (i+3)=13 ∧ u (i+3)=7 ∧ r (i+3)=14 ∧ q (i+3)=10 ∧
      backCarry r (L+3) (i+4)=1 ∧ carry q (i+4)=1 ∧
      backCarry q (L+3) (i+3)=1 ∧
      (f (i+2)=9 → f (i+3)=4)))) := by
  exact P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated.three_growing_zero_following_a9_v_nine_correlated
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineCorrelated.three_growing_zero_following_a9_v_nine_correlated
