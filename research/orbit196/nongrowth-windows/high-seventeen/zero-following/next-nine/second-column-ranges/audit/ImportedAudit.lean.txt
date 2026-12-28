import P196.Direct196Nongrowth.HighSeventeenZeroNextNineContinuation

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_high_seventeen_zero_next_nine_continuation_ranges
    (d u r q s v : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s) (hv : Admissible (N+1) v)
    (hi : 0<i) (hRoom : i+1<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQG : carry q N=1) (hSNG : carry s (N+1)=0)
    (hDU : ∀ j, j<N → nextColumns d N j=u j)
    (hUR : ∀ j, j<N → nextColumns u N j=r j)
    (hRQ : ∀ j, j<N → nextColumns r N j=q j)
    (hQS : ∀ j, j<N → nextColumns q N j=s j)
    (hSV : ∀ j, j<N+1 → nextColumns s (N+1) j=v j)
    (hPrev : q (i-1)=17 ∧ s (i-1)=16)
    (hDi : d i=0)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧
      carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hGuardPrev : 2*(carry s (i-1)+backCarry s (N+1) i)+
      (carry v (i-1)+backCarry v (N+1) i)≤5)
    (hResidue : s i%5≠2 ∧ s i%5≠3)
    (hNextNine : d (i+1)=9)
    (hSecondRoom : i+2<N) (hSecondLower : 9≤d (i+2)) :
    (2*(carry s i+backCarry s (N+1) (i+1))+
      (carry v i+backCarry v (N+1) (i+1))≤5) ∧
    ((r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      q (i+1)=16 ∧ s (i+1)=8 ∧
      backCarry u N (i+2)=0 ∧ backCarry r N (i+2)=0 ∧
      10≤d (i+2) ∧ d (i+2)≤12) ∨
     (r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      q (i+1)=17 ∧ s (i+1)=9 ∧
      backCarry u N (i+2)=0 ∧ backCarry r N (i+2)=1 ∧
      (d (i+2)=9 ∨ (12≤d (i+2) ∧ d (i+2)≤14))) ∨
     (r i=5 ∧ q i=11 ∧ s i=10 ∧ r (i+1)=9 ∧
      q (i+1)=18 ∧ s (i+1)=11 ∧
      backCarry u N (i+2)=1 ∧ backCarry r N (i+2)=0 ∧
      (d (i+2)=9 ∨ (14≤d (i+2) ∧ d (i+2)≤17))) ∨
     (r i=5 ∧ q i=12 ∧ s i=11 ∧ r (i+1)=9 ∧
      q (i+1)=9 ∧ (s (i+1)=2 ∨ s (i+1)=3) ∧
      backCarry u N (i+2)=1 ∧ backCarry r N (i+2)=1 ∧
      (d (i+2)=9 ∨ d (i+2)=14 ∨ (17≤d (i+2) ∧ d (i+2)≤18)))) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroNextNineContinuation.high_seventeen_zero_next_nine_continuation_ranges
    d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine hSecondRoom hSecondLower

#print axioms audit_high_seventeen_zero_next_nine_continuation_ranges
