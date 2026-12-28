import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation
set_option autoImplicit false
set_option Elab.async false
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
    (hNextResidue : s (i+2)%5≠2 ∧ s (i+2)%5≠3) :
    d (i+2)=9 ∧ carry v (i+1)=1 ∧
    (2*(carry s (i+1)+backCarry s (L+4) (i+2))+
      (carry v (i+1)+backCarry v (L+4) (i+2))≤5) ∧
    a (i+3)=d (i+3) ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ a (i+3)=f (i+3)+9) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    ((r (i+1)=4 ∧ q (i+1)=10 ∧ s (i+1)=9 ∧ r (i+2)=18 ∧
      q (i+2)=17 ∧ s (i+2)=9 ∧ (v (i+1)=0 ∨ v (i+1)=9) ∧
      backCarry u (L+3) (i+3)=0 ∧ backCarry r (L+3) (i+3)=1 ∧
      (d (i+3)=9 ∨ (12≤d (i+3) ∧ d (i+3)≤14)) ∧
      (f (i+2)=9 → f (i+3)=0 ∨ (3≤f (i+3) ∧ f (i+3)≤5))) ∨
     (r (i+1)=5 ∧ q (i+1)=11 ∧ s (i+1)=10 ∧ r (i+2)=9 ∧
      q (i+2)=18 ∧ s (i+2)=11 ∧ v (i+1)=2 ∧
      backCarry u (L+3) (i+3)=1 ∧ backCarry r (L+3) (i+3)=0 ∧
      (d (i+3)=9 ∨ (14≤d (i+3) ∧ d (i+3)≤17)) ∧
      (f (i+2)=9 → f (i+3)=0 ∨ (5≤f (i+3) ∧ f (i+3)≤8)))) :=
  P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero
      u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS
      hQPrev hFutureLow hFutureBack hResidue
      v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue
#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingJointContinuation.three_growing_zero_following_joint_continuation
