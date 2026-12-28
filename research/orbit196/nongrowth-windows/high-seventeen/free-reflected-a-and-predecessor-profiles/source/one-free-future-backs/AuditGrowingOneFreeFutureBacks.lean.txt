import P196.Direct196Nongrowth.GrowingOneFreeFutureBacks

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_growing_one_free_future_ports

    (q s v w : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i)
    (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=1)
    (hLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hBack : backCarry q N (i-1)=0 ∧ backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1))))))  :
    1≤s i ∧ s i≤11 ∧ w i≤9 ∧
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
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1))))) := by
  exact @P196.Direct196Nongrowth.GrowingOneFreeFutureBacks.growing_one_free_future_ports q s v w N i hq hs hv hw hRoom hQGrow hSNG hVNG hQS hSV hVW hQPrevious hLow hBack hGuard

#print axioms P196.Direct196Nongrowth.GrowingOneFreeFutureBacks.growing_one_free_future_ports
