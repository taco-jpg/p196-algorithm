import P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_growing_two_with_zero_future_backs_impossible
    (q s v w : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i)
    (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=2)
    (hLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hBack : backCarry q N (i-1)=0 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧
      backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1)))))) : False  := by
  exact P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks.growing_two_with_zero_future_backs_impossible q s v w N i hq hs hv hw hRoom hQGrow hSNG hVNG hQS hSV hVW hQPrevious hLow hBack hGuard

#print axioms P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks.growing_two_with_zero_future_backs_impossible
