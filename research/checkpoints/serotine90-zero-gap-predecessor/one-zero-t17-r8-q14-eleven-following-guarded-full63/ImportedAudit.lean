import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing

set_option autoImplicit false
set_option Elab.async false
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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0) :
    (((((((((((((((((i+4<L+2 ∧ e (i+3)≤3 ∧ carry e (i+4)=0 ∧
    backCarry e (L+2) (i+3)=0 ∧
    9≤d (i+4) ∧ d (i+4)≤13 ∧ u (i+4)≤9 ∧ s (i+4)≤9 ∧
    carry d (i+5)=1 ∧ carry u (i+5)=0 ∧
    v (i+4)+10*carry s (i+5)=2*s (i+4)+1+backCarry s (L+4) (i+5) ∧
    ((d (i+3)=12 ∧ carry r (i+5)=0 ∧
      ((d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=9 ∧ u (i+4)=0 ∧ r (i+4)=1 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=2 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=10 ∧ u (i+4)=1 ∧ r (i+4)=3 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=10 ∧ u (i+4)=2 ∧ r (i+4)=5 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=11 ∧ u (i+4)=3 ∧ r (i+4)=6 ∧ q (i+4)=14 ∧ s (i+4)=6) ∨
      (d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=8 ∧ q (i+4)=17 ∧ s (i+4)=9))) ∨
     (d (i+3)=13 ∧ carry r (i+5)=1 ∧
      ((d (i+4)=11 ∧ u (i+4)=4 ∧ r (i+4)=9 ∧ q (i+4)=0 ∧ s (i+4)=1) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=3 ∧ s (i+4)=4) ∨
      (d (i+4)=12 ∧ u (i+4)=5 ∧ r (i+4)=11 ∧ q (i+4)=4 ∧ s (i+4)=5) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=12 ∧ q (i+4)=5 ∧ s (i+4)=6) ∨
      (d (i+4)=12 ∧ u (i+4)=6 ∧ r (i+4)=13 ∧ q (i+4)=8 ∧ s (i+4)=9) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=0) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧ q (i+4)=9 ∧ s (i+4)=1) ∨
      (d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=15 ∧ q (i+4)=12 ∧ s (i+4)=4) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=13 ∧ s (i+4)=5) ∨
      (d (i+4)=13 ∧ u (i+4)=8 ∧ r (i+4)=16 ∧ q (i+4)=14 ∧ s (i+4)=6))))) ∧
    (f 0=18 ∧ a 0=9 ∧ e 0=10) ∧ i+4<L ∧
    (a (i+3)=d (i+3) ∧ e (i+3)+10=d (i+3) ∧
      carry a (i+4)=1 ∧ backCarry a (L+1) (i+3)=1) ∧
    ((f (i+3)+9=d (i+3) ∧ carry f (i+4)=0 ∧ backCarry f L (i+3)=0) ∨
     (f (i+3)=d (i+3) ∧ carry f (i+4)=1 ∧ backCarry f L (i+3)=1)) ∧
    e (i+4)≤9 ∧ carry e (i+5)=0 ∧
    d (i+4)=e (i+4)+e (i+3)+backCarry e (L+2) (i+4) ∧
    e (i+4)+10*(carry a (i+5)+1)=
      a (i+4)+d (i+3)+1+backCarry a (L+1) (i+4) ∧
    a (i+4)+10*carry f (i+5)+9=
      f (i+4)+d (i+3)+backCarry f L (i+4) ∧
    ((d (i+3)=12 ∧
      ((d (i+4)=9 ∧ e (i+4)=7 ∧
        ((a (i+4)=4 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=13 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))) ∨
       (d (i+4)=10 ∧ e (i+4)=8 ∧ a (i+4)=5 ∧
        (f (i+4)=2 ∨ f (i+4)=11)) ∨
       (d (i+4)=11 ∧ e (i+4)=9 ∧ a (i+4)=6 ∧
        (f (i+4)=3 ∨ f (i+4)=12)))) ∨
     (d (i+3)=13 ∧
      ((d (i+4)=11 ∧ e (i+4)=8 ∧
        ((a (i+4)=4 ∧ (f (i+4)=0 ∨ f (i+4)=9)) ∨
         (a (i+4)=13 ∧ (f (i+4)=9 ∨ f (i+4)=18)))) ∨
       ((d (i+4)=12 ∨ d (i+4)=13) ∧ e (i+4)=9 ∧
        ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10)) ∨
         (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+4)=0 ∧
          carry f (i+5)=0 ∧ backCarry f L (i+4)=1 ∧ backCarry f L (i+5)=1))))))) ∧
    (d (i+3)=13 ∧ d (i+4)=13 ∧ u (i+4)=7 ∧ r (i+4)=14 ∧
      q (i+4)=9 ∧ e (i+4)=9) ∧
    (carry s (i+4)=1 ∧ carry v (i+4)=1 ∧
      backCarry s (L+4) (i+4)=0 ∧ backCarry v (L+4) (i+4)=0) ∧
    i+5<L ∧ i+6<L ∧
    (carry d (i+5)=1 ∧ carry u (i+5)=0 ∧ carry r (i+5)=1 ∧
      carry q (i+5)=1 ∧ carry s (i+5)=0 ∧ carry v (i+5)=0) ∧
    (backCarry d (L+3) (i+5)=0 ∧ backCarry u (L+3) (i+5)=0 ∧
      backCarry r (L+3) (i+5)=0 ∧ backCarry q (L+3) (i+5)=s (i+4) ∧
      backCarry e (L+2) (i+5)=1 ∧ backCarry a (L+1) (i+5)=0) ∧
    d (i+5)≤1 ∧ e (i+5)=d (i+5)+10 ∧ a (i+5)=d (i+5)+5 ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry a (i+6)=0 ∧ carry e (i+6)=1) ∧
    (u (i+5)=2*d (i+5)+1+backCarry d (L+3) (i+6) ∧
      r (i+5)=2*u (i+5)+backCarry u (L+3) (i+6) ∧
      q (i+5)+10*carry r (i+6)=2*r (i+5)+1+backCarry r (L+3) (i+6) ∧
      s (i+5)+10*(carry q (i+6)+s (i+4))=q (i+5)+9+1+s (i+4) ∧
      v (i+5)+10*(carry s (i+6)+backCarry s (L+4) (i+5))=
        2*s (i+5)+backCarry s (L+4) (i+6)) ∧
    f (i+5)≤16 ∧
    ((a (i+4)=5 ∧ (f (i+4)=1 ∨ f (i+4)=10) ∧
        ((f (i+5)+1=a (i+5) ∧ carry f (i+6)=0 ∧ backCarry f L (i+5)=0) ∨
         (f (i+5)=a (i+5)+8 ∧ carry f (i+6)=1 ∧ backCarry f L (i+5)=1)) ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ (f (i+5)=4 ∨ f (i+5)=13)) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ (f (i+5)=5 ∨ f (i+5)=14)))) ∨
      (a (i+4)=14 ∧ f (i+4)=9 ∧ carry f (i+5)=0 ∧
        backCarry f L (i+5)=1 ∧ carry f (i+6)=1 ∧
        f (i+5)=a (i+5)+10 ∧
        ((d (i+5)=0 ∧ a (i+5)=5 ∧ f (i+5)=15) ∨
         (d (i+5)=1 ∧ a (i+5)=6 ∧ f (i+5)=16)))) ∧
    ((s (i+4)=0 ∧ v (i+4)=2 ∧
      backCarry s (L+4) (i+5)=1 ∧ backCarry v (L+4) (i+5)=1 ∧
      ((d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=2 ∧ q (i+5)=5 ∧ s (i+5)=15) ∨
        (d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=2 ∧ q (i+5)=6 ∧ s (i+5)=16) ∨
        (d (i+5)=0 ∧ u (i+5)=1 ∧ r (i+5)=3 ∧ q (i+5)=7 ∧ s (i+5)=17) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9 ∧ s (i+5)=9) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧ s (i+5)=9)) ∧
      ((s (i+5)=9 ∧ v (i+5)=9 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0 ∧
         backCarry s (L+4) (i+6)=1 ∧ backCarry v (L+4) (i+6)=1) ∨
       (carry s (i+6)=1 ∧ carry v (i+6)=1 ∧
        ((s (i+5)=15 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
         (s (i+5)=16 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
         (s (i+5)=17 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0))))) ∨
     (s (i+4)=1 ∧ v (i+4)=3 ∧ backCarry s (L+4) (i+5)=0 ∧
      carry s (i+6)=0 ∧
      ((d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=9 ∧ s (i+5)=0) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=4 ∧ q (i+5)=10 ∧ s (i+5)=1) ∨
        (d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=5 ∧ q (i+5)=11 ∧ s (i+5)=2) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=6 ∧ q (i+5)=13 ∧ s (i+5)=4) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=6 ∧ q (i+5)=14 ∧ s (i+5)=5) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=7 ∧ q (i+5)=15 ∧ s (i+5)=6) ∨
        (d (i+5)=1 ∧ u (i+5)=3 ∧ r (i+5)=7 ∧ q (i+5)=16 ∧ s (i+5)=7) ∨
        (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧ s (i+5)=0)) ∧
      v (i+5)=2*s (i+5)+backCarry s (L+4) (i+6) ∧
      ((s (i+5)=0 ∧ (v (i+5)=0 ∨ v (i+5)=1)) ∨
       (s (i+5)=1 ∧ (v (i+5)=2 ∨ v (i+5)=3)) ∨
       (s (i+5)=2 ∧ v (i+5)=4 ∧ backCarry s (L+4) (i+6)=0) ∨
       (s (i+5)=4 ∧ v (i+5)=9 ∧ backCarry s (L+4) (i+6)=1 ∧
         backCarry v (L+4) (i+6)=1) ∨
       (s (i+5)=5 ∧ (v (i+5)=10 ∨ v (i+5)=11)) ∨
       (s (i+5)=6 ∧ (v (i+5)=12 ∨ v (i+5)=13)) ∨
       (s (i+5)=7 ∧ v (i+5)=14 ∧ backCarry s (L+4) (i+6)=0))))) ∧
    (d (i+5)=1 ∧ u (i+5)=4 ∧ r (i+5)=9 ∧ q (i+5)=9 ∧
      s (i+5)=0 ∧ v (i+5)=0 ∧ a (i+5)=6 ∧ e (i+5)=11) ∧
    backCarry v (L+4) (i+5)=0 ∧ i+7<L ∧
    (d (i+6)=9 ∧ u (i+6)=9 ∧ r (i+6)=9 ∧ q (i+6)=9 ∧ s (i+6)=0) ∧
    v (i+6)=backCarry s (L+4) (i+7) ∧ v (i+6)≤1 ∧
    (carry d (i+6)=0 ∧ carry u (i+6)=0 ∧ carry r (i+6)=1 ∧
      carry q (i+6)=1 ∧ carry s (i+6)=0 ∧ carry v (i+6)=0) ∧
    (backCarry d (L+3) (i+6)=1 ∧ backCarry u (L+3) (i+6)=1 ∧
      backCarry r (L+3) (i+6)=0 ∧ backCarry q (L+3) (i+6)=1 ∧
      backCarry s (L+4) (i+6)=0 ∧ backCarry v (L+4) (i+6)=0) ∧
    (carry d (i+7)=0 ∧ carry u (i+7)=0 ∧ carry r (i+7)=1 ∧
      carry q (i+7)=1 ∧ carry s (i+7)=0 ∧ carry v (i+7)=0) ∧
    (backCarry d (L+3) (i+7)=1 ∧ backCarry u (L+3) (i+7)=1 ∧
      backCarry r (L+3) (i+7)=0 ∧ backCarry q (L+3) (i+7)=1) ∧
    (backCarry s (L+4) (i+7)≤1 ∧ backCarry v (L+4) (i+7)≤1) ∧
    ((e (i+6)=7 ∧ a (i+6)=10 ∧ carry e (i+7)=0 ∧
            backCarry e (L+2) (i+6)=0 ∧ carry a (i+7)=1 ∧
            backCarry a (L+1) (i+6)=1) ∨
          (e (i+6)=16 ∧ a (i+6)=9 ∧ carry e (i+7)=1 ∧
            backCarry e (L+2) (i+6)=1 ∧ carry a (i+7)=0 ∧
            backCarry a (L+1) (i+6)=1)) ∧
    ((a (i+4)=5 ∧ (f (i+5)=5 ∨ f (i+5)=14) ∧
            ((f (i+6)+5=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
             (f (i+6)=a (i+6)+4 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1))) ∨
          (a (i+4)=14 ∧ f (i+5)=16 ∧
            ((f (i+6)+7=a (i+6) ∧ carry f (i+7)=0 ∧ backCarry f L (i+6)=0) ∨
             (f (i+6)=a (i+6)+2 ∧ carry f (i+7)=1 ∧ backCarry f L (i+6)=1)))) ∧ f (i+6)≤14) ∧
    (9≤d (i+7) ∧ 9≤u (i+7) ∧ u (i+7)≤14 ∧
      r (i+7)≤9 ∧ 9≤q (i+7) ∧ q (i+7)≤18 ∧ s (i+7)≤9) ∧
    carry q (i+8)=1 ∧
    (backCarry d (L+3) (i+8)≤1 ∧ backCarry u (L+3) (i+8)≤1 ∧
      backCarry r (L+3) (i+8)≤1 ∧ backCarry q (L+3) (i+8)≤1) ∧
    (u (i+7)+10*(carry d (i+8)+1)=
        2*d (i+7)+backCarry d (L+3) (i+8) ∧
      r (i+7)+10*(carry u (i+8)+1)=
        2*u (i+7)+backCarry u (L+3) (i+8) ∧
      q (i+7)+10*carry r (i+8)=
        2*r (i+7)+1+backCarry r (L+3) (i+8) ∧
      s (i+7)+9=q (i+7)) ∧
    (d (i+7)=9 ∨ d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) ∧
    ((d (i+7)=9 ∧ u (i+7)=9 ∧ r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧
       carry d (i+8)=0 ∧ carry u (i+8)=0 ∧ carry r (i+8)=1 ∧
       backCarry d (L+3) (i+8)=1 ∧ backCarry u (L+3) (i+8)=1 ∧
       backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∨
     (d (i+7)=14 ∧ u (i+7)=9 ∧ r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=0 ∧ carry r (i+8)=1 ∧
       backCarry d (L+3) (i+8)=1 ∧ backCarry u (L+3) (i+8)=1 ∧
       backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∨
     (d (i+7)=16 ∧ (u (i+7)=12 ∨ u (i+7)=13) ∧
       4≤r (i+7) ∧ r (i+7)≤7 ∧ 9≤q (i+7) ∧ q (i+7)≤16 ∧ s (i+7)≤7 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0) ∨
     (d (i+7)=17 ∧ u (i+7)=14 ∧
       carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ backCarry d (L+3) (i+8)=0 ∧
       ((r (i+7)=8 ∧ (q (i+7)=17 ∨ q (i+7)=18) ∧
           (s (i+7)=8 ∨ s (i+7)=9) ∧ carry r (i+8)=0 ∧
           backCarry u (L+3) (i+8)=0) ∨
        (r (i+7)=9 ∧ q (i+7)=9 ∧ s (i+7)=0 ∧ carry r (i+8)=1 ∧
           backCarry u (L+3) (i+8)=1 ∧ backCarry r (L+3) (i+8)=0 ∧
           backCarry q (L+3) (i+8)=1))))) ∧
    ((d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) →
      e (i+6)=7 ∧ a (i+6)=10) ∧
    (d (i+7)=14 → e (i+7)=7 ∧ (a (i+7)=6 ∨ a (i+7)=15)) ∧
    ((d (i+7)=16 ∨ d (i+7)=17) → e (i+7)=9 ∧ a (i+7)=8)) ∧
    (d (i+7)=17 → i+8<L ∧ e (i+7)=9 ∧ a (i+7)=8 ∧
    (carry e (i+7)=0 ∧ carry e (i+8)=0 ∧
      backCarry e (L+2) (i+7)=1 ∧ backCarry e (L+2) (i+8)=1) ∧
    (carry a (i+7)=1 ∧ carry a (i+8)=0 ∧ backCarry a (L+1) (i+7)=0) ∧
    ((a (i+4)=5 ∧
      ((f (i+7)=3 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=12 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+7)=5 ∧ carry f (i+8)=0 ∧ backCarry f L (i+7)=0) ∨
       (f (i+7)=14 ∧ carry f (i+8)=1 ∧ backCarry f L (i+7)=1)))) ∧
    (r (i+7)=9 → i+9<L ∧
    ((d (i+8)=5 ∧ e (i+8)=15 ∧ a (i+8)=7) ∨
     (d (i+8)=6 ∧ e (i+8)=16 ∧ a (i+8)=8)) ∧
    (carry e (i+9)=1 ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∧
    (carry d (i+9)=0 ∧ carry u (i+9)=1 ∧ carry q (i+9)=1) ∧
    (11≤u (i+8) ∧ u (i+8)≤14 ∧ 4≤r (i+8) ∧ r (i+8)≤9 ∧
      9≤q (i+8) ∧ q (i+8)≤18 ∧ s (i+8)≤9) ∧
    (backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=1 ∧
      backCarry r (L+3) (i+8)=0 ∧ backCarry q (L+3) (i+8)=1) ∧
    (carry s (i+8)=0 ∧ carry v (i+8)=0 ∧
      backCarry s (L+4) (i+7)=0 ∧ backCarry v (L+4) (i+7)=0 ∧
      v (i+7)=backCarry s (L+4) (i+8) ∧ carry s (i+9)=0) ∧
    (u (i+8)=2*d (i+8)+1+backCarry d (L+3) (i+9) ∧
      r (i+8)+20=2*u (i+8)+1+backCarry u (L+3) (i+9) ∧
      q (i+8)+10*carry r (i+9)=2*r (i+8)+1+backCarry r (L+3) (i+9) ∧
      s (i+8)+9=q (i+8) ∧
      v (i+8)+10*backCarry s (L+4) (i+8)=
        2*s (i+8)+backCarry s (L+4) (i+9)) ∧
    ((a (i+4)=5 ∧
      ((f (i+8)+3=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+6 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1))) ∨
     (a (i+4)=14 ∧
      ((f (i+8)+5=a (i+8) ∧ carry f (i+9)=0 ∧ backCarry f L (i+8)=0) ∨
       (f (i+8)=a (i+8)+4 ∧ carry f (i+9)=1 ∧ backCarry f L (i+8)=1)))) ∧ f (i+8)≤14))) ∧
    (d (i+7)=17 → i+8<L ∧
    (r (i+7)=8 → (s (i+7)=8 ∨ s (i+7)=9) ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) → i+8<L ∧ q (i+7)=18 ∧ s (i+7)=9 ∧ v (i+7)=9 ∧
    (carry s (i+8)=0 ∧ carry v (i+8)=0 ∧
      backCarry s (L+4) (i+7)=1 ∧ backCarry v (L+4) (i+7)=1 ∧
      backCarry s (L+4) (i+8)=1 ∧ backCarry v (L+4) (i+8)=1) ∧
    (carry d (i+8)=1 ∧ carry u (i+8)=1 ∧ carry r (i+8)=0 ∧ carry q (i+8)=1 ∧
      backCarry d (L+3) (i+8)=0 ∧ backCarry u (L+3) (i+8)=0 ∧
      backCarry r (L+3) (i+8)=1) ∧
    (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4 ∨ d (i+8)=9) ∧
    ((d (i+8)=1 ∧ u (i+8)=4 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=1 ∧ u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9) ∨
      (d (i+8)=2 ∧ u (i+8)=5 ∧ r (i+8)=12 ∧ q (i+8)=5 ∧ s (i+8)=14) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=13 ∧ q (i+8)=6 ∧ s (i+8)=15) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=13 ∧ q (i+8)=7 ∧ s (i+8)=16) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=14 ∧ q (i+8)=8 ∧ s (i+8)=17) ∨
      (d (i+8)=2 ∧ u (i+8)=6 ∧ r (i+8)=14 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=17 ∧ q (i+8)=14 ∧ s (i+8)=14) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=17 ∧ q (i+8)=15 ∧ s (i+8)=15) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=18 ∧ q (i+8)=16 ∧ s (i+8)=16) ∨
      (d (i+8)=3 ∧ u (i+8)=8 ∧ r (i+8)=18 ∧ q (i+8)=17 ∧ s (i+8)=17) ∨
      (d (i+8)=4 ∧ u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9) ∨
      (d (i+8)=9 ∧ u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9)) ∧
    ((d (i+8)=9 ∧ e (i+8)=9 ∧ a (i+8)=10 ∧ carry e (i+9)=0 ∧
        carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1) ∨
      ((d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4) ∧
        e (i+8)=d (i+8)+10 ∧ carry e (i+9)=1 ∧
        ((a (i+8)+8=e (i+8) ∧ carry a (i+9)=0 ∧ backCarry a (L+1) (i+8)=0) ∨
         (a (i+8)=e (i+8)+1 ∧ carry a (i+9)=1 ∧ backCarry a (L+1) (i+8)=1)))) ∧
    ((a (i+4)=5 ∧ a (i+8)+10*carry f (i+9)=
          f (i+8)+3+backCarry f L (i+8)) ∨
      (a (i+4)=14 ∧ a (i+8)+10*carry f (i+9)=
          f (i+8)+5+backCarry f L (i+8))) ∧
    ((s (i+8)=9 ∧ v (i+8)=9 ∧ backCarry s (L+4) (i+9)=1 ∧
       backCarry v (L+4) (i+9)=1 ∧ carry s (i+9)=0 ∧ carry v (i+9)=0) ∨
      (s (i+8)=14 ∧ v (i+8)=9 ∧ backCarry s (L+4) (i+9)=1 ∧
       backCarry v (L+4) (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0) ∨
      (s (i+8)=15 ∧ v (i+8)=10+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1) ∨
      (s (i+8)=16 ∧ v (i+8)=12+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1) ∨
      (s (i+8)=17 ∧ v (i+8)=14+backCarry s (L+4) (i+9) ∧
       carry s (i+9)=1 ∧ carry v (i+9)=1)) ∧
    (u (i+8)+10*carry d (i+9)=2*d (i+8)+1+backCarry d (L+3) (i+9) ∧
      r (i+8)+10*carry u (i+9)=2*u (i+8)+1+backCarry u (L+3) (i+9) ∧
      q (i+8)+10*(carry r (i+9)+1)=2*r (i+8)+backCarry r (L+3) (i+9) ∧
      s (i+8)+10*(carry q (i+9)+1)=q (i+8)+18+1+backCarry q (L+3) (i+8) ∧
      v (i+8)+10*(carry s (i+9)+1)=2*s (i+8)+backCarry s (L+4) (i+9)) ∧
    q (i+8)≤17 ∧
    (d (i+8)=9 → u (i+8)=9 ∧ r (i+8)=9 ∧ q (i+8)=9 ∧ s (i+8)=9 ∧ v (i+8)=9 ∧
      carry r (i+9)=0 ∧ backCarry r (L+3) (i+9)=1 ∧ carry q (i+9)=1 ∧
      backCarry q (L+3) (i+8)=1 ∧ backCarry s (L+4) (i+9)=1))))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      d (i+8)≠9 ∧
      (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3 ∨ d (i+8)=4))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      r (i+8)≠9 ∧ (d (i+8)=1 ∨ d (i+8)=2 ∨ d (i+8)=3) ∧
      (d (i+8)=1 → u (i+8)=4 ∧ r (i+8)=10 ∧ q (i+8)=0 ∧ s (i+8)=9))) ∧
    (d (i+7)=17 → r (i+7)=8 → _root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)) →
      q (i+8)=17 → d (i+9)=9 ∧ u (i+9)=9 ∧ r (i+9)=9 ∧ q (i+9)=0 ∧ s (i+9)=8 ∧
      ¬ _root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10)))) ∧
    (d (i+7)=17 → r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 →
    i+9<L ∧
      d (i+9)=12 ∧ u (i+9)=4 ∧ r (i+9)=8 ∧ q (i+9)=18 ∧ s (i+9)=14 ∧
      v (i+9)=9+backCarry s (L+4) (i+10) ∧ e (i+9)=8 ∧
      ((a (i+9)=3 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨
       (a (i+9)=12 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1)) ∧
      (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+9))
        (carry s (i+9)+backCarry s (L+4) (i+10))
        (carry v (i+9)+backCarry v (L+4) (i+10))) ∧
      (carry d (i+9)=0 ∧ carry u (i+9)=0 ∧ carry r (i+9)=1 ∧
        carry q (i+9)=1 ∧ carry s (i+9)=1 ∧ carry v (i+9)=0) ∧
      (backCarry d (L+3) (i+9)=1 ∧ backCarry u (L+3) (i+9)=0 ∧
        backCarry r (L+3) (i+9)=0 ∧ backCarry q (L+3) (i+9)=1 ∧
        backCarry s (L+4) (i+9)=1 ∧ backCarry v (L+4) (i+9)=1) ∧
      (carry d (i+10)=1 ∧ backCarry d (L+3) (i+10)=0 ∧
        carry u (i+10)=0 ∧ backCarry u (L+3) (i+10)=0 ∧
        carry r (i+10)=0 ∧ backCarry r (L+3) (i+10)=1 ∧
        carry q (i+10)=1 ∧ carry s (i+10)=1 ∧
        carry e (i+10)=0 ∧ backCarry e (L+2) (i+9)=0))) ∧
    (d (i+7)=17 → r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    i+10<L ∧
      d (i+10)=9 ∧ u (i+10)=9 ∧ r (i+10)=18 ∧ q (i+10)=16 ∧ s (i+10)=16 ∧
      e (i+10)=10 ∧
      ((a (i+10)=7 ∧ carry a (i+11)=0 ∧ backCarry a (L+1) (i+10)=0) ∨
       (a (i+10)=16 ∧ carry a (i+11)=1 ∧ backCarry a (L+1) (i+10)=1)) ∧
      v (i+10)=13+backCarry s (L+4) (i+11) ∧
      2*backCarry s (L+4) (i+11)+backCarry v (L+4) (i+11)≤2 ∧
      v (i+9)=10 ∧ carry v (i+10)=1 ∧
      (backCarry q (L+3) (i+10)=1 ∧ backCarry s (L+4) (i+10)=1 ∧
        backCarry v (L+4) (i+10)=1 ∧ backCarry e (L+2) (i+10)=1) ∧
      (carry d (i+11)=1 ∧ backCarry d (L+3) (i+11)=0 ∧
        carry u (i+11)=0 ∧ backCarry u (L+3) (i+11)=0 ∧
        carry r (i+11)=1 ∧ backCarry r (L+3) (i+11)=0 ∧
        carry q (i+11)=1 ∧ carry s (i+11)=1 ∧ carry v (i+11)=1 ∧
        carry e (i+11)=1))) ∧
    (d (i+7)=17 →
    r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    i+11<L ∧
      (((d (i+11)=0 ∧ u (i+11)=1 ∧ r (i+11)=3 ∧ q (i+11)=7 ∧ s (i+11)=14) ∨
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6) ∨
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=11 ∧ s (i+11)=9) ∨
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=12 ∧ s (i+11)=10) ∨
    (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13 ∧ s (i+11)=11) ∨
    (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=7 ∧ q (i+11)=16 ∧ s (i+11)=14) ∨
    (d (i+11)=1 ∧ u (i+11)=4 ∧ r (i+11)=9 ∧ q (i+11)=9 ∧ s (i+11)=6)) ∧ (s (i+11)=6 ∨ s (i+11)=9 ∨ s (i+11)=10 ∨ s (i+11)=11 ∨ s (i+11)=14)) ∧
      (e (i+11)=9 ∧ carry e (i+12)=1 ∧ backCarry e (L+2) (i+11)=d (i+11) ∧ backCarry e (L+2) (i+12)=d (i+11)) ∧
      ((a (i+11)=2 ∧ carry a (i+12)=0 ∧ backCarry a (L+1) (i+11)=0) ∨ (a (i+11)=11 ∧ carry a (i+12)=1 ∧ backCarry a (L+1) (i+11)=1)) ∧
      (carry d (i+12)=0 ∧ carry u (i+12)=0) ∧
      (u (i+11)=2*d (i+11)+1+backCarry d (L+3) (i+12) ∧
        r (i+11)=2*u (i+11)+backCarry u (L+3) (i+12)) ∧
      (((r (i+11)=9 ∧ q (i+11)=9) ∨ (r (i+11)≤8 ∧ (q (i+11)=2*r (i+11)+1 ∨ q (i+11)=2*r (i+11)+2))) ∧
    ((r (i+11)=9 ∧ q (i+11)=9 ∧ carry r (i+12)=1 ∧ backCarry r (L+3) (i+12)=0) ∨
      (r (i+11)≤8 ∧ carry r (i+12)=0 ∧ q (i+11)=2*r (i+11)+1+backCarry r (L+3) (i+12)))) ∧
      (((q (i+11)≤8 ∧ s (i+11)=q (i+11)+7) ∨ (q (i+11)=9 ∧ (s (i+11)=6 ∨ s (i+11)=7)) ∨ (10≤q (i+11) ∧ s (i+11)+2=q (i+11))) ∧
    ((q (i+11)≤8 ∧ s (i+11)=q (i+11)+7 ∧ carry q (i+12)=0 ∧ backCarry q (L+3) (i+11)=0) ∨
      (q (i+11)=9 ∧ s (i+11)=6+backCarry q (L+3) (i+11) ∧ carry q (i+12)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+11)) ∨
      (10≤q (i+11) ∧ s (i+11)+2=q (i+11) ∧ carry q (i+12)=1 ∧ backCarry q (L+3) (i+11)=1))) ∧
      ((s (i+11)=6 ∧ v (i+11)=13+backCarry s (L+4) (i+12) ∧ carry s (i+12)=0 ∧ backCarry s (L+4) (i+11)=0) ∨
    (s (i+11)=9 ∧ v (i+11)=9 ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
    (s (i+11)=9 ∧ v (i+11)=0 ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
    (s (i+11)=10 ∧ v (i+11)=1+backCarry s (L+4) (i+12) ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1) ∨
    (s (i+11)=11 ∧ v (i+11)=3+backCarry s (L+4) (i+12) ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1) ∨
    (s (i+11)=14 ∧ v (i+11)=9+backCarry s (L+4) (i+12) ∧ carry s (i+12)=1 ∧ backCarry s (L+4) (i+11)=1)) ∧
      ((v (i+11)≤4 → carry v (i+12)=0 ∧ backCarry v (L+4) (i+11)=0) ∧
    (v (i+11)=9 → carry v (i+12)=1 ∧ backCarry v (L+4) (i+11)=backCarry v (L+4) (i+12)) ∧
    (13≤v (i+11) → carry v (i+12)=1 ∧ backCarry v (L+4) (i+11)=1)) ∧
      (s (i+11)=14 → v (i+11)=9 ∧ backCarry s (L+4) (i+11)=1 ∧
        backCarry v (L+4) (i+11)=0 ∧ carry s (i+12)=1 ∧ carry v (i+12)=1 ∧
        backCarry s (L+4) (i+12)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
      ((s (i+11)=6 ∨ s (i+11)=11) →
        2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2) ∧
      ((e (i+11)+10*carry a (i+12)=
      a (i+11)+7+backCarry a (L+1) (i+11)) ∧
        (d (i+11)+10*carry e (i+12)=
      e (i+11)+1+backCarry e (L+2) (i+11)) ∧
        (u (i+11)+10*carry d (i+12)=
      2*d (i+11)+1+backCarry d (L+3) (i+12)) ∧
        (r (i+11)+10*carry u (i+12)=
      2*u (i+11)+backCarry u (L+3) (i+12)) ∧
        (q (i+11)+10*carry r (i+12)=
      2*r (i+11)+1+backCarry r (L+3) (i+12)) ∧
        (s (i+11)+10*(carry q (i+12)+1)=
      q (i+11)+17+backCarry q (L+3) (i+11)) ∧
        (v (i+11)+10*(carry s (i+12)+backCarry s (L+4) (i+11))=
      2*s (i+11)+1+backCarry s (L+4) (i+12))))) ∧
    (d (i+7)=17 → r (i+7)=8 → (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) → q (i+8)=14 → (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) → (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) → s (i+11)≠14 ∧
      (((d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=11 ∧ s (i+11)=9) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=12 ∧ s (i+11)=10) ∨
        (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13 ∧ s (i+11)=11) ∨
        (d (i+11)=1 ∧ u (i+11)=4 ∧ r (i+11)=9 ∧ q (i+11)=9 ∧ s (i+11)=6)) ∧
        (s (i+11)=6 ∨ s (i+11)=9 ∨ s (i+11)=10 ∨ s (i+11)=11)))) ∧
    (d (i+7)=17 →
    r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    r (i+11)≠9 ∧
      (((d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧ s (i+11)=6) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=11 ∧ s (i+11)=9) ∨
        (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=5 ∧ q (i+11)=12 ∧ s (i+11)=10) ∨
        (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13 ∧ s (i+11)=11)) ∧
        (r (i+11)=4 ∨ r (i+11)=5 ∨ r (i+11)=6) ∧
        (s (i+11)=6 → d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9)))) ∧
    ((d (i+7)=17) →
    (r (i+7)=8) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    (q (i+8)=14) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    (s (i+11)=6) →
    i+12≤L ∧
    (d (i+11)=0 ∧ u (i+11)=2 ∧ r (i+11)=4 ∧ q (i+11)=9 ∧
      s (i+11)=6 ∧ a (i+11)=11 ∧ e (i+11)=9) ∧
    (d (i+12)=11 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧
      s (i+12)=9 ∧ e (i+12)=1 ∧ a (i+12)=9) ∧
    (carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
      carry q (i+12)=1 ∧ carry s (i+12)=0 ∧ carry v (i+12)=1 ∧
      carry e (i+12)=1 ∧ carry a (i+12)=1) ∧
    (backCarry d (L+3) (i+12)=1 ∧ backCarry u (L+3) (i+12)=0 ∧
      backCarry r (L+3) (i+12)=0 ∧ backCarry q (L+3) (i+12)=0 ∧
      backCarry e (L+2) (i+12)=0 ∧ backCarry a (L+1) (i+12)=0) ∧
    (carry d (i+13)=1 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0 ∧
      carry q (i+13)=1 ∧ carry s (i+13)=0 ∧ carry v (i+13)=1 ∧
      carry e (i+13)=0 ∧ carry a (i+13)=1) ∧
    (backCarry d (L+3) (i+13)=0 ∧ backCarry u (L+3) (i+13)=0 ∧
      backCarry r (L+3) (i+13)=1 ∧ backCarry q (L+3) (i+13)=0 ∧
      backCarry a (L+1) (i+13)=0) ∧
    (backCarry e (L+2) (i+13)≤1 ∧ backCarry v (L+4) (i+13)≤1) ∧
    2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
    v (i+11)=13+backCarry s (L+4) (i+12) ∧
    ((backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0 ∧
        v (i+12)=18 ∧ backCarry v (L+4) (i+12)=1 ∧ v (i+11)=13) ∨
      (backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1 ∧
        v (i+12)=9 ∧ backCarry v (L+4) (i+12)=0 ∧
        backCarry v (L+4) (i+13)=0 ∧ v (i+11)=14)) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) ↔ backCarry s (L+4) (i+13)=1) ∧
    ((_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) ↔ v (i+12)=9) ∧
    (e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12) ∧
      d (i+12)+10*carry e (i+13)=e (i+12)+10 ∧
      u (i+12)+10*(carry d (i+13)+1)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
      r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
      q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13) ∧
      s (i+12)+10*carry q (i+13)=q (i+12)+10 ∧
      v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=
        2*s (i+12)+backCarry s (L+4) (i+13)))) ∧
    (d (i+7)=17 →
    r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13)) := by
  exact P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17) :
    r (i+7)=8 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8) :
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))) →
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8)
    (hGuardT : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8)))) :
    q (i+8)=14 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT hGuardT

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8)
    (hGuardT : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))))
    (hQX : q (i+8)=14) :
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))) →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT hGuardT hQX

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8)
    (hGuardT : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))))
    (hQX : q (i+8)=14)
    (hGuardZ : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11)))) :
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))) →
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT hGuardT hQX hGuardZ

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8)
    (hGuardT : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))))
    (hQX : q (i+8)=14)
    (hGuardZ : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))))
    (hGuardK : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12)))) :
    s (i+11)=11 →
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT hGuardT hQX hGuardZ hGuardK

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8)
    (hGuardT : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))))
    (hQX : q (i+8)=14)
    (hGuardZ : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))))
    (hGuardK : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))))
    (hSK11 : s (i+11)=11) :
    (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13))) →
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT hGuardT hQX hGuardZ hGuardK hSK11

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
    (hVNine : v (i+1)=9)
    (hFollowingGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+3))
      (carry s (i+3)+backCarry s (L+4) (i+4))
      (carry v (i+3)+backCarry v (L+4) (i+4)))
    (hSuccessorGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))
      (carry s (i+4)+backCarry s (L+4) (i+5))
      (carry v (i+4)+backCarry v (L+4) (i+5)))
    (hQExceptional : q (i+4)=9)
    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))
      (carry s (i+5)+backCarry s (L+4) (i+6))
      (carry v (i+5)+backCarry v (L+4) (i+6)))
    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)
    (hDT : d (i+7)=17)
    (hRT : r (i+7)=8)
    (hGuardT : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7))
      (carry s (i+7)+backCarry s (L+4) (i+8))
      (carry v (i+7)+backCarry v (L+4) (i+8))))
    (hQX : q (i+8)=14)
    (hGuardZ : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10))
      (carry s (i+10)+backCarry s (L+4) (i+11))
      (carry v (i+10)+backCarry v (L+4) (i+11))))
    (hGuardK : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11))
      (carry s (i+11)+backCarry s (L+4) (i+12))
      (carry v (i+11)+backCarry v (L+4) (i+12))))
    (hSK11 : s (i+11)=11)
    (hGuardM : (_root_.Direct196Nongrowth.DoubleLowGuard (s (i+12))
      (carry s (i+12)+backCarry s (L+4) (i+13))
      (carry v (i+12)+backCarry v (L+4) (i+13)))) :
    i+12≤L ∧
      ((d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=0 ∧ s (i+12)=4) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=0 ∧ q (i+12)=1 ∧ s (i+12)=5) ∨
      (d (i+12)=0 ∧ u (i+12)=0 ∧ r (i+12)=1 ∧ q (i+12)=2 ∧ s (i+12)=6) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=2 ∧ q (i+12)=5 ∧ s (i+12)=9) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=6 ∧ s (i+12)=10) ∨
      (d (i+12)=0 ∧ u (i+12)=1 ∧ r (i+12)=3 ∧ q (i+12)=7 ∧ s (i+12)=11) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=4 ∧ q (i+12)=9 ∧ s (i+12)=4) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=10 ∧ s (i+12)=5) ∨
      (d (i+12)=1 ∧ u (i+12)=2 ∧ r (i+12)=5 ∧ q (i+12)=11 ∧ s (i+12)=6) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=14 ∧ s (i+12)=9) ∨
      (d (i+12)=1 ∧ u (i+12)=3 ∧ r (i+12)=7 ∧ q (i+12)=15 ∧ s (i+12)=10) ∨
      (d (i+12)=2 ∧ u (i+12)=4 ∧ r (i+12)=8 ∧ q (i+12)=16 ∧ s (i+12)=11)) ∧
      e (i+12)=d (i+12)+9 ∧
      ((d (i+12)=0 ∧ ((a (i+12)=7 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=16 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=1 ∧ ((a (i+12)=8 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=17 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1))) ∨
      (d (i+12)=2 ∧ ((a (i+12)=9 ∧ carry a (i+13)=0 ∧ backCarry a (L+1) (i+12)=0) ∨ (a (i+12)=18 ∧ carry a (i+13)=1 ∧ backCarry a (L+1) (i+12)=1)))) ∧
      (carry e (i+12)=1 ∧ backCarry e (L+2) (i+12)=1 ∧
        carry d (i+12)=0 ∧ carry u (i+12)=0 ∧ carry r (i+12)=0 ∧
        backCarry d (L+3) (i+12)=0 ∧ backCarry u (L+3) (i+12)=0 ∧
        backCarry r (L+3) (i+12)=0 ∧ carry q (i+12)=1 ∧
        backCarry q (L+3) (i+11)=1 ∧ carry s (i+12)=1 ∧ carry v (i+12)=0) ∧
      (carry e (i+13)=1 ∧ carry d (i+13)=0 ∧ carry u (i+13)=0 ∧ carry r (i+13)=0) ∧
      (u (i+12)=2*d (i+12)+backCarry d (L+3) (i+13) ∧
        r (i+12)=2*u (i+12)+backCarry u (L+3) (i+13) ∧
        q (i+12)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
      ((q (i+12)≤8 ∧ s (i+12)=q (i+12)+4 ∧ carry q (i+13)=0 ∧ backCarry q (L+3) (i+12)=0) ∨
      (q (i+12)=9 ∧ s (i+12)=3+backCarry q (L+3) (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=backCarry q (L+3) (i+13)) ∨
      (10≤q (i+12) ∧ s (i+12)+5=q (i+12) ∧ carry q (i+13)=1 ∧ backCarry q (L+3) (i+12)=1)) ∧
      ((s (i+12)=4 ∧ v (i+12)=9+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=5 ∧ v (i+12)=11+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=6 ∧ v (i+12)=13+backCarry s (L+4) (i+13) ∧ carry s (i+13)=0 ∧ backCarry s (L+4) (i+12)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=9 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=0 ∧ backCarry s (L+4) (i+13)=0) ∨
      (s (i+12)=9 ∧ v (i+12)=0 ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1 ∧ backCarry s (L+4) (i+13)=1) ∨
      (s (i+12)=10 ∧ v (i+12)=1+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1) ∨
      (s (i+12)=11 ∧ v (i+12)=3+backCarry s (L+4) (i+13) ∧ carry s (i+13)=1 ∧ backCarry s (L+4) (i+12)=1)) ∧
      ((v (i+12)≤8 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=0) ∧
        (v (i+12)=9 → carry v (i+13)=0 ∧ backCarry v (L+4) (i+12)=1 ∧
          backCarry v (L+4) (i+13)=1) ∧
        (10≤v (i+12) → carry v (i+13)=1 ∧ backCarry v (L+4) (i+12)=1)) ∧
      ((s (i+12)=4 ∨ s (i+12)=9) →
        backCarry s (L+4) (i+13)=1 ∨ backCarry v (L+4) (i+13)=1) ∧
      2*backCarry s (L+4) (i+12)+backCarry v (L+4) (i+12)≤2 ∧
      ((e (i+12)+10*carry a (i+13)=a (i+12)+2+backCarry a (L+1) (i+12)) ∧
        (d (i+12)+10*(carry e (i+13)+1)=e (i+12)+11) ∧
        (u (i+12)+10*carry d (i+13)=2*d (i+12)+backCarry d (L+3) (i+13)) ∧
        (r (i+12)+10*carry u (i+13)=2*u (i+12)+backCarry u (L+3) (i+13)) ∧
        (q (i+12)+10*carry r (i+13)=2*r (i+12)+backCarry r (L+3) (i+13)) ∧
        (s (i+12)+10*(carry q (i+13)+1)=q (i+12)+14+backCarry q (L+3) (i+12)) ∧
        (v (i+12)+10*(carry s (i+13)+backCarry s (L+4) (i+12))=2*s (i+12)+1+backCarry s (L+4) (i+13))) ∧
      (d (i+11)=1 ∧ u (i+11)=3 ∧ r (i+11)=6 ∧ q (i+11)=13) := by
  exact (P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero u r q s hd hu hr hq hDNG hUNG hRNG hQG hDU hUR hRQ hQS hQPrev hFutureLow hFutureBack hResidue v hs hv hSNG hSV hSPrev hExtraLow hGuardPrev hNextResidue hVNine hFollowingGuard hSuccessorGuard hQExceptional hNextGuard hSHOne hSKZero).2 hDT hRT hGuardT hQX hGuardZ hGuardK hSK11 hGuardM

#print axioms P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroTSeventeenR8QFourteenElevenFollowing.three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_q_fourteen_eleven_following
