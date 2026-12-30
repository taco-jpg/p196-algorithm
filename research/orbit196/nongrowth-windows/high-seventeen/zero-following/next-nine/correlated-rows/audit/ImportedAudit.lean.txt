import P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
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
    (hNextNine : d (i+1)=9) :
    carry v i=1 ∧
    (v i=0 ∨ v i=2 ∨ v i=3 ∨ v i=9) ∧
    (2*(carry s i+backCarry s (N+1) (i+1))+
      (carry v i+backCarry v (N+1) (i+1))≤5) ∧
    ((r i=4 ∧ q i=10 ∧ s i=9 ∧ r (i+1)=18 ∧
      (q (i+1)=16 ∨ q (i+1)=17) ∧
      (s (i+1)=8 ∨ s (i+1)=9) ∧
      q (i+1)=s (i+1)+8 ∧
      ((s (i+1)=8 ∧ v i=9) ∨
        (s (i+1)=9 ∧ (v i=0 ∨ v i=9)))) ∨
     (r i=5 ∧ q i=11 ∧ s i=10 ∧ r (i+1)=9 ∧
      q (i+1)=18 ∧ s (i+1)=11 ∧ v i=2) ∨
     (r i=5 ∧ q i=12 ∧ s i=11 ∧ r (i+1)=9 ∧
      q (i+1)=9 ∧ (s (i+1)=2 ∨ s (i+1)=3) ∧ v i=3)) := by
  exact P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows.high_seventeen_zero_next_nine_correlated_rows
    d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue hNextNine

#print axioms P196.Direct196Nongrowth.HighSeventeenZeroNextNineRows.high_seventeen_zero_next_nine_correlated_rows
