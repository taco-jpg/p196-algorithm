import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing

/-!
SOURCE_ONLY_UNCOMPILED full imported audit.
The named frame has exactly60 arguments. The returned D_H14 and guardH inlets
are retained in the first full type, then fully applied in the61/62 examples.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example (f a e d : Nat → Nat) (L i : Nat)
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
    (hDSixteen : d (i+3)=16)
    (hQAtT : q (i+3)=14) :
  ((((a (i+3)=d (i+3) ∧
    ((f (i+2)=9 ∧ backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      i+3<L ∧ d (i+3)=f (i+3)+9 ∧
      (f (i+3)=6 ∨ f (i+3)=7 ∨ f (i+3)=8) ∧
      carry f (i+4)=0 ∧ i+4<L) ∨
     (f (i+2)=18 ∧ backCarry f L (i+2)=1 ∧ carry f (i+3)=1)) ∧
    (carry s (i+2)=1 ∧ carry s (i+3)=1 ∧
      backCarry s (L+4) (i+1)=1 ∧ backCarry s (L+4) (i+2)=1 ∧
      v (i+2)=3+backCarry s (L+4) (i+3) ∧ 3≤v (i+2) ∧ v (i+2)≤4 ∧
      carry v (i+2)=0 ∧ carry v (i+3)=0 ∧
      backCarry v (L+4) (i+1)=0 ∧ backCarry v (L+4) (i+2)=0) ∧
    (carry d (i+3)=0 ∧ carry u (i+3)=0 ∧ carry r (i+3)=0 ∧ carry q (i+3)=1 ∧
      backCarry d (L+3) (i+3)=1 ∧ backCarry u (L+3) (i+3)=1 ∧
      backCarry r (L+3) (i+3)=0 ∧ backCarry q (L+3) (i+2)=1) ∧
    ((d (i+3)=15 ∨ d (i+3)=16 ∨ d (i+3)=17) ∧
      carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
      u (i+3)+20=2*d (i+3)+backCarry d (L+3) (i+4) ∧
      r (i+3)+20=2*u (i+3)+backCarry u (L+3) (i+4) ∧
      q (i+3)=2*r (i+3)+backCarry r (L+3) (i+4) ∧
      backCarry q (L+3) (i+3)=carry q (i+4) ∧
      s (i+3)+9*carry q (i+4)=q (i+3)+9 ∧
      (q (i+3)=9 → backCarry q (L+3) (i+4)=1)) ∧
    ((d (i+3)=15 ∧ u (i+3)=10 ∧
      ((r (i+3)=0 ∧ ((q (i+3)=0 ∧ s (i+3)=9) ∨ (q (i+3)=1 ∧ s (i+3)=10))) ∨
       (r (i+3)=1 ∧ q (i+3)=2 ∧ s (i+3)=11))) ∨
     (d (i+3)=15 ∧ u (i+3)=11 ∧
      ((r (i+3)=2 ∧ q (i+3)=5 ∧ s (i+3)=14) ∨
       (r (i+3)=3 ∧ ((q (i+3)=6 ∧ s (i+3)=15) ∨ (q (i+3)=7 ∧ s (i+3)=16))))) ∨
     (d (i+3)=16 ∧ u (i+3)=12 ∧
      ((r (i+3)=4 ∧ q (i+3)=9 ∧ s (i+3)=9) ∨
       (r (i+3)=5 ∧ ((q (i+3)=10 ∧ s (i+3)=10) ∨ (q (i+3)=11 ∧ s (i+3)=11))))) ∨
     (d (i+3)=16 ∧ u (i+3)=13 ∧ r (i+3)=7 ∧
      ((q (i+3)=14 ∧ s (i+3)=14) ∨ (q (i+3)=15 ∧ s (i+3)=15))) ∨
     (d (i+3)=17 ∧ u (i+3)=14 ∧ r (i+3)=8 ∧ q (i+3)=16 ∧ s (i+3)=16)) ∧
    (carry s (i+4)=1 ∧
    v (i+3)+10*(1+backCarry s (L+4) (i+3))=2*s (i+3)+1+backCarry s (L+4) (i+4) ∧
    ((s (i+3)=9 ∧ backCarry s (L+4) (i+3)=0 ∧ backCarry s (L+4) (i+4)=0 ∧
      v (i+3)=9 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=1 ∧
      backCarry v (L+4) (i+4)=1) ∨
     (s (i+3)=9 ∧ backCarry s (L+4) (i+3)=1 ∧ backCarry s (L+4) (i+4)=1 ∧
      v (i+3)=0 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     ((s (i+3)=10 ∨ s (i+3)=11) ∧ backCarry s (L+4) (i+3)=1 ∧
      1≤v (i+3) ∧ v (i+3)≤4 ∧ carry v (i+4)=0 ∧ backCarry v (L+4) (i+3)=0) ∨
     (s (i+3)=14 ∧ backCarry s (L+4) (i+3)=1 ∧
      v (i+3)=9+backCarry s (L+4) (i+4) ∧
      carry v (i+4)=backCarry s (L+4) (i+4) ∧ backCarry v (L+4) (i+3)=1 ∧
      (backCarry s (L+4) (i+4)=0 → backCarry v (L+4) (i+4)=1)) ∨
     ((s (i+3)=15 ∨ s (i+3)=16) ∧ backCarry s (L+4) (i+3)=1 ∧
      11≤v (i+3) ∧ v (i+3)≤14 ∧ carry v (i+4)=1 ∧ backCarry v (L+4) (i+3)=1)))) ∧

    i+4<L ∧
    (a (i+3)=16 ∧ e (i+3)=6) ∧
    ((f (i+3)=7 ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=16 ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    a (i+4)=e (i+4)+2 ∧
    ((f (i+4)+7=a (i+4) ∧ carry f (i+5)=0 ∧ backCarry f L (i+4)=0 ∧ i+5<L) ∨
     (f (i+4)=a (i+4)+2 ∧ carry f (i+5)=1 ∧ backCarry f L (i+4)=1)) ∧
    (carry a (i+4)=1 ∧ carry e (i+4)=0 ∧
     carry d (i+4)=1 ∧ carry u (i+4)=1 ∧ carry r (i+4)=0 ∧
     carry q (i+4)=1 ∧ carry s (i+4)=1) ∧
    ((u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=10 ∧ s (i+3)=10 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      d (i+4)=9 ∧ e (i+4)=12 ∧
      (u (i+4)=9 ∨ u (i+4)=10) ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+1) ∨
     (u (i+3)=12 ∧ r (i+3)=5 ∧ q (i+3)=11 ∧ s (i+3)=11 ∧
      backCarry d (L+3) (i+4)=0 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      ((d (i+4)=7 ∧ e (i+4)=10) ∨ (d (i+4)=8 ∧ e (i+4)=11))) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=14 ∧ s (i+3)=14 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=0 ∧
      ((d (i+4)=14 ∧ e (i+4)=8) ∨
       ((d (i+4)=15 ∨ d (i+4)=16) ∧ e (i+4)=9)) ∧
      9≤u (i+4) ∧ u (i+4)≤14 ∧ r (i+4)≤9 ∧
      4≤s (i+4) ∧ s (i+4)≤14) ∨
     (u (i+3)=13 ∧ r (i+3)=7 ∧ q (i+3)=15 ∧ s (i+3)=15 ∧
      backCarry d (L+3) (i+4)=1 ∧ backCarry u (L+3) (i+4)=1 ∧
      backCarry r (L+3) (i+4)=1 ∧
      d (i+4)=16 ∧ e (i+4)=9 ∧ u (i+4)=14 ∧
      (r (i+4)=9 ∨ r (i+4)=10) ∧
      (q (i+4)=0 ∨ q (i+4)=1 ∨ q (i+4)=8 ∨ q (i+4)=9) ∧
      (s (i+4)=5 ∨ s (i+4)=6 ∨ s (i+4)=7 ∨ s (i+4)=14))) ∧
    s (i+4)+10*(carry q (i+5)+1)=
      q (i+4)+q (i+3)+1+backCarry q (L+3) (i+4)) ∧
    (d (i+4)=16 → backCarry d (L+3) (i+5)=0) ∧
    u (i+4)≤13 ∧ r (i+4)≤8 ∧ q (i+4)≤17 ∧ s (i+4)≤13) ∧
    q (i+4)≠9) ∧
  (d (i+4)=14 →
    (i+5≤L ∧
      e (i+4)=8 ∧ a (i+4)=10 ∧ (f (i+4)=3 ∨ f (i+4)=12) ∧
      carry a (i+5)=1 ∧ carry e (i+5)=0 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧
      carry r (i+5)=0 ∧ carry q (i+5)=0 ∧
      backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=0 ∧
      backCarry q (L+3) (i+4)=0 ∧
      9≤u (i+4) ∧ u (i+4)≤10 ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+5 ∧ e (i+5)≤10 ∧
      e (i+5)+10*(carry a (i+6)+1)=
        a (i+5)+11+backCarry a (L+1) (i+5) ∧
      d (i+5)+10*carry e (i+6)=
        e (i+5)+8+backCarry e (L+2) (i+5) ∧
      u (i+5)+10*(carry d (i+6)+backCarry d (L+3) (i+5))=
        2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
      r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
        2*u (i+5)+1+backCarry u (L+3) (i+6) ∧
      q (i+5)+10*(carry r (i+6)+backCarry r (L+3) (i+5))=
        2*r (i+5)+backCarry r (L+3) (i+6) ∧
      s (i+5)+10*carry q (i+6)=
        q (i+5)+q (i+4)+backCarry q (L+3) (i+5)) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
      (q (i+4)=0 ∧ s (i+4)=5 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        d (i+5)=9 ∧ u (i+5)=9 ∧ r (i+5)=0 ∧
        (q (i+5)=0 ∨ q (i+5)=1) ∧ s (i+5)=q (i+5)) ∨
      (q (i+4)=1 ∧ s (i+4)=6 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        d (i+5)=8 ∧ e (i+5)=0 ∧ a (i+5)=9 ∧
        (u (i+5)=17 ∨ u (i+5)=18) ∧
        15≤r (i+5) ∧ r (i+5)≤18 ∧
        10≤q (i+5) ∧ q (i+5)≤17 ∧ s (i+5)+8=q (i+5)) ∨
      (q (i+4)=4 ∧ s (i+4)=9 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        (d (i+5)=14 ∨ d (i+5)=15 ∨ d (i+5)=16)) ∨
      (q (i+4)=5 ∧ s (i+4)=10 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        (d (i+5)=16 ∨ d (i+5)=17 ∨ d (i+5)=18)))) := by
  exact P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing.three_growing_zero_following_b_sixteen_fourteen_following
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT

example (f a e d : Nat → Nat) (L i : Nat)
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
    (hDSixteen : d (i+3)=16)
    (hQAtT : q (i+3)=14)
    (hDH : d (i+4)=14) :
    (i+5≤L ∧
      e (i+4)=8 ∧ a (i+4)=10 ∧ (f (i+4)=3 ∨ f (i+4)=12) ∧
      carry a (i+5)=1 ∧ carry e (i+5)=0 ∧
      carry d (i+5)=1 ∧ carry u (i+5)=1 ∧
      carry r (i+5)=0 ∧ carry q (i+5)=0 ∧
      backCarry a (L+1) (i+4)=1 ∧ backCarry e (L+2) (i+4)=0 ∧
      backCarry q (L+3) (i+4)=0 ∧
      9≤u (i+4) ∧ u (i+4)≤10 ∧ r (i+4)≤2 ∧ q (i+4)≤5 ∧
      s (i+4)=q (i+4)+5 ∧ e (i+5)≤10 ∧
      e (i+5)+10*(carry a (i+6)+1)=
        a (i+5)+11+backCarry a (L+1) (i+5) ∧
      d (i+5)+10*carry e (i+6)=
        e (i+5)+8+backCarry e (L+2) (i+5) ∧
      u (i+5)+10*(carry d (i+6)+backCarry d (L+3) (i+5))=
        2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
      r (i+5)+10*(carry u (i+6)+backCarry u (L+3) (i+5))=
        2*u (i+5)+1+backCarry u (L+3) (i+6) ∧
      q (i+5)+10*(carry r (i+6)+backCarry r (L+3) (i+5))=
        2*r (i+5)+backCarry r (L+3) (i+6) ∧
      s (i+5)+10*carry q (i+6)=
        q (i+5)+q (i+4)+backCarry q (L+3) (i+5)) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)) →
      (q (i+4)=0 ∧ s (i+4)=5 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        d (i+5)=9 ∧ u (i+5)=9 ∧ r (i+5)=0 ∧
        (q (i+5)=0 ∨ q (i+5)=1) ∧ s (i+5)=q (i+5)) ∨
      (q (i+4)=1 ∧ s (i+4)=6 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        d (i+5)=8 ∧ e (i+5)=0 ∧ a (i+5)=9 ∧
        (u (i+5)=17 ∨ u (i+5)=18) ∧
        15≤r (i+5) ∧ r (i+5)≤18 ∧
        10≤q (i+5) ∧ q (i+5)≤17 ∧ s (i+5)+8=q (i+5)) ∨
      (q (i+4)=4 ∧ s (i+4)=9 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        (d (i+5)=14 ∨ d (i+5)=15 ∨ d (i+5)=16)) ∨
      (q (i+4)=5 ∧ s (i+4)=10 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        (d (i+5)=16 ∨ d (i+5)=17 ∨ d (i+5)=18))) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing.three_growing_zero_following_b_sixteen_fourteen_following
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT).2 hDH

example (f a e d : Nat → Nat) (L i : Nat)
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
    (hDSixteen : d (i+3)=16)
    (hQAtT : q (i+3)=14)
    (hDH : d (i+4)=14)
    (hGuardH : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5))) :
      (q (i+4)=0 ∧ s (i+4)=5 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        d (i+5)=9 ∧ u (i+5)=9 ∧ r (i+5)=0 ∧
        (q (i+5)=0 ∨ q (i+5)=1) ∧ s (i+5)=q (i+5)) ∨
      (q (i+4)=1 ∧ s (i+4)=6 ∧
        backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        d (i+5)=8 ∧ e (i+5)=0 ∧ a (i+5)=9 ∧
        (u (i+5)=17 ∨ u (i+5)=18) ∧
        15≤r (i+5) ∧ r (i+5)≤18 ∧
        10≤q (i+5) ∧ q (i+5)≤17 ∧ s (i+5)+8=q (i+5)) ∨
      (q (i+4)=4 ∧ s (i+4)=9 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=0 ∧
        (d (i+5)=14 ∨ d (i+5)=15 ∨ d (i+5)=16)) ∨
      (q (i+4)=5 ∧ s (i+4)=10 ∧
        backCarry d (L+3) (i+5)=1 ∧ backCarry u (L+3) (i+5)=1 ∧
        backCarry r (L+3) (i+5)=1 ∧
        (d (i+5)=16 ∨ d (i+5)=17 ∨ d (i+5)=18)) := by
  exact ((P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing.three_growing_zero_following_b_sixteen_fourteen_following
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hQEleven hFollowingGuard hDSixteen hQAtT).2 hDH).2 hGuardH

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenFollowing.three_growing_zero_following_b_sixteen_fourteen_following
