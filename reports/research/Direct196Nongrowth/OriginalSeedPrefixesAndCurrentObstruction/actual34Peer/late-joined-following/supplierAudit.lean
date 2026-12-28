import P196.Direct196Nongrowth.GrowingOneFreeFutureFollowingPorts

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (d u r q s v w : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i) (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i) (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=1)
    (hDURLow : carry d i=1 ∧ carry u i=1 ∧ carry r i=0)
    (hQSVLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hDURBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0)
    (hQWBack : backCarry q N (i-1)=0 ∧ backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1))))))
    (hWholeQS : ∀ j, j<N → nextColumns q N j=s j) :
    ((9≤u i ∧ u i≤14 ∧ r i≤9 ∧
    carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    r i+20=2*u i+1+backCarry u N (i+1) ∧
    ((d i=4 ∧ carry d (i+1)=0 ∧ u i=9+backCarry d N (i+1) ∧
        r i+1=2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=5 ∧ carry d (i+1)=0 ∧ u i=11+backCarry d N (i+1) ∧
        r i=3+2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=6 ∧ carry d (i+1)=0 ∧ u i=13+backCarry d N (i+1) ∧
        r i=7+2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=9 ∧ carry d (i+1)=1 ∧ backCarry d N (i+1)=0 ∧
        u i=9 ∧ r i=0 ∧ backCarry u N (i+1)=1))) ∧
    (1≤s i ∧ s i≤11 ∧ w i≤9 ∧
    (q i=0 ∨ q i=3 ∨ q i=4 ∨ q i=5 ∨ q i=8 ∨ q i=9 ∨
      q i=12 ∨ q i=13 ∨ q i=14 ∨ q i=17 ∨ q i=18) ∧
    (carry q (i+1)=0 → i+1<N) ∧
    ((s i≤10 ∧ carry q (i+1)=backCarry q N i ∧
        q i+1=s i+9*backCarry q N i ∧
        (s i=1 → q i=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0) ∧
        (s i=10 → backCarry q N i=0 → backCarry q N (i+1)=0)) ∨
      (s i=11 ∧ q i=9 ∧ carry q (i+1)=0 ∧
        backCarry q N i=1 ∧ backCarry q N (i+1)=1)) ∧
    ((backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧
        s i=1 ∧ carry s (i+1)=0 ∧ carry v (i+1)=0 ∧
        v i=3+backCarry s (N+1) (i+1) ∧
        w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
      (backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=1 ∧
        ((s i=4 ∧ carry s (i+1)=0 ∧
          ((backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=1 ∧
              v i=9 ∧ carry v (i+1)=0 ∧ w i=9) ∨
           (backCarry s (N+1) (i+1)=1 ∧ v i=10 ∧
              carry v (i+1)=1 ∧ w i=backCarry v (N+1) (i+1)))) ∨
         (s i=5 ∧ carry s (i+1)=0 ∧ carry v (i+1)=1 ∧
            v i=11+backCarry s (N+1) (i+1) ∧
            w i=2+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=6 ∧ carry s (i+1)=0 ∧ carry v (i+1)=1 ∧
            v i=13+backCarry s (N+1) (i+1) ∧
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=9 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=1 ∧
            v i=9 ∧ w i=9))) ∨
      (backCarry s (N+1) i=1 ∧ backCarry v (N+1) i=0 ∧
        ((s i=9 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            backCarry s (N+1) (i+1)=1 ∧ v i=0 ∧
            w i=backCarry v (N+1) (i+1)) ∨
         (s i=10 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            v i=1+backCarry s (N+1) (i+1) ∧
            w i=2+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=11 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            v i=3+backCarry s (N+1) (i+1) ∧
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)))))) ∧
    q i=2*r i+backCarry r N (i+1) ∧
    (d i=5 → backCarry u N (i+1)=1) ∧
    ((d i=4 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=4 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=5 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=8 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=11 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=12 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=13 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=13 ∧ r i=7 ∧ q i=14 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=6 ∧ u i=13 ∧ r i=8 ∧ q i=17 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=14 ∧ r i=9 ∧ q i=18 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=9 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=1 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0))) ∧
    (s i=11 → q i=9 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧
      backCarry q N (i+1)=1 ∧ i+1<N ∧
      backCarry s (N+1) (i+1)=0 ∧ v i=3 ∧
      w i=6+backCarry v (N+1) (i+1) ∧ 6≤w i ∧ w i≤7) := by
  exact P196.Direct196Nongrowth.GrowingOneFreeFutureFollowingPorts.growing_one_eleven_following_reflected_zero
    d u r q s v w N i hd hu hr hq hs hv hw hRoom hDNG hUNG hRNG hQGrow hSNG hVNG hDU hUR hRQ hQS hSV hVW hQPrevious hDURLow hQSVLow hDURBack hQWBack hGuard hWholeQS

#print axioms P196.Direct196Nongrowth.GrowingOneFreeFutureFollowingPorts.growing_one_eleven_following_reflected_zero
