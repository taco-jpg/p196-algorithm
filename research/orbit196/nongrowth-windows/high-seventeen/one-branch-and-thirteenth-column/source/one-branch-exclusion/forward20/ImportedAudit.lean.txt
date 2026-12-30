import P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts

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
    (hDi : d i=1)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧
      carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hGuardPrev : 2*(carry s (i-1)+backCarry s (N+1) i)+
      (carry v (i-1)+backCarry v (N+1) i)≤5)
    (hResidue : s i%5≠2 ∧ s i%5≠3)  : u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=14 ∧ v i=9 ∧
    backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    backCarry s (N+1) i=1 ∧ backCarry v (N+1) i=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=1 ∧ carry v (i+1)=1 := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.high_seventeen_third_future_ports d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hPrev hDi hLow hBack hGuardPrev hResidue

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.high_seventeen_third_future_ports

example
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0)  : 4≤d i ∧ d i≤7 ∧ 9≤u i ∧ u i≤14 ∧
    (d i=4 → u i=9 ∧ r i=9 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∧
    (d i=7 → u i=14 ∧ backCarry d N (i+1)=0) := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.two_nongrowing_zero_high_zero_bounds d u r N i hd hu hr hi hDNG hUNG hDU hUR hLow hBack

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.two_nongrowing_zero_high_zero_bounds

example
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=1 ∧ a i=10 ∧ e i=0 ∧ backCarry f L i=0 ∧ backCarry a (L+1) i=1) ∨
      (f i=9 ∧ a i=9 ∧ e i=0 ∧ backCarry f L i=1 ∧ backCarry a (L+1) i=0))
    (hNextLow : carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0)
    (hDBounds : 4≤d (i+1) ∧ d (i+1)≤7)  : 3≤a (i+1) ∧ a (i+1)≤6 ∧ a (i+1)+1=d (i+1) ∧
    backCarry a (L+1) (i+1)=0 ∧ carry a (i+2)=0 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    (f i=1 →
      ((2≤f (i+1) ∧ f (i+1)≤5) ∨ (11≤f (i+1) ∧ f (i+1)≤14)) ∧
      f (i+1)+2=d (i+1)+9*backCarry f L (i+1) ∧
      e (i+1)=d (i+1) ∧ backCarry e (L+2) (i+1)=0 ∧ carry e (i+2)=0) ∧
    (f i=9 →
      13≤f (i+1) ∧ f (i+1)≤16 ∧ f (i+1)=d (i+1)+9 ∧
      e (i+1)=d (i+1)+9 ∧ backCarry f L (i+1)=1 ∧
      backCarry e (L+2) (i+1)=1 ∧ carry e (i+2)=1) := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.three_growing_one_nine_next_corridor f a e d L i hf ha he hRoom hFG hAG hEG hFA hAE hED hCurrent hNextLow hDBounds

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.three_growing_one_nine_next_corridor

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
    (hQPrev : q (i-1)=15)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=0 ∧
      carry q i=1 ∧ carry s i=1 ∧ carry v i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)  : s i=9 ∧ v i=9 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    carry s (i+1)=1 ∧ carry v (i+1)=1 ∧
    ((d i=5 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧
      backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧
      backCarry q N i=0 ∧ carry q (i+1)=0) ∨
     (d i=6 ∧ u i=13 ∧ r i=6 ∧ q i=12 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧
      backCarry q N i=1 ∧ carry q (i+1)=1)) := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.third_future_nine_return d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hQPrev hLow hBack

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.third_future_nine_return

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
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=0 ∧
      carry s i=1 ∧ carry v i=1)
    (hBack : backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)
    (hMode :
      (q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧
        backCarry u N i=1 ∧ backCarry r N i=1) ∨
      (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧
        backCarry u N i=0 ∧ backCarry r N i=0))
    (hResidue : s i%5≠2 ∧ s i%5≠3)  : v i=9 ∧ (s i=4 ∨ s i=9) ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry v (i+1)=1 ∧
    (q (i-1)=3 → 7≤d i ∧ d i≤9 ∧
      ((d i=7 ∧ u i=14 ∧ r i=10 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=8 ∧ u i=16 ∧ r i=13 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=8 ∧ u i=17 ∧ r i=15 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=9 ∧ u i=18 ∧ r i=17 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) ∧
    (q (i-1)=12 → 10≤d i ∧ d i≤11 ∧
      ((d i=10 ∧ u i=1 ∧ r i=3 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=11 ∧ u i=2 ∧ r i=5 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=11 ∧ u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.third_future_after_nine_profiles d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hLow hBack hMode hResidue

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.third_future_after_nine_profiles

example
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent : (f i=14 ∧ a i=4 ∧ e i=14) ∨
      (f i=15 ∧ a i=5 ∧ e i=15))
    (hNextLow : carry f (i+1)=1 ∧ carry a (i+1)=0 ∧ carry e (i+1)=1)
    (hBack : backCarry f L i=1 ∧ backCarry a (L+1) i=0 ∧
      backCarry e (L+2) i=1)
    (hDBounds : (f i=14 → 7≤d (i+1) ∧ d (i+1)≤9) ∧
      (f i=15 → 10≤d (i+1) ∧ d (i+1)≤11))  : 7≤a (i+1) ∧ a (i+1)≤9 ∧ 11≤e (i+1) ∧ e (i+1)≤14 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    (f i=14 →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=4 ∨
       f (i+1)=11 ∨ f (i+1)=12 ∨ f (i+1)=13) ∧
      a (i+1)=d (i+1) ∧ e (i+1)=d (i+1)+4 ∧
      f (i+1)+5=d (i+1)+9*backCarry f L (i+1)) ∧
    (f i=15 →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12) ∧
      a (i+1)+2=d (i+1) ∧ e (i+1)=d (i+1)+3 ∧
      f (i+1)+8=d (i+1)+9*backCarry f L (i+1)) := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.three_growing_fourteen_fifteen_next_corridor f a e d L i hf ha he hRoom hFG hAG hEG hFA hAE hED hCurrent hNextLow hBack hDBounds

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.three_growing_fourteen_fifteen_next_corridor

example
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=3 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=0) ∨
      (f i=4 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=0) ∨
      (f i=12 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=1) ∨
      (f i=13 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=1))
    (hNextLow : carry f (i+1)=backCarry f L i ∧
      carry a (i+1)=0 ∧ carry e (i+1)=0)
    (hBack : backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=0)
    (hDBounds : ((f i=3 ∨ f i=12) → 7≤d (i+1) ∧ d (i+1)≤9) ∧
      ((f i=4 ∨ f i=13) → 10≤d (i+1) ∧ d (i+1)≤11))  : 7≤a (i+1) ∧ a (i+1)≤9 ∧ 11≤e (i+1) ∧ e (i+1)≤14 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    ((f i=3 ∨ f i=12) →
      (f (i+1)=4 ∨ f (i+1)=5 ∨ f (i+1)=6 ∨
       f (i+1)=13 ∨ f (i+1)=14 ∨ f (i+1)=15) ∧
      a (i+1)=d (i+1) ∧ e (i+1)=d (i+1)+4 ∧
      f (i+1)+3=d (i+1)+9*backCarry f L (i+1)) ∧
    ((f i=4 ∨ f i=13) →
      (f (i+1)=4 ∨ f (i+1)=5 ∨ f (i+1)=13 ∨ f (i+1)=14) ∧
      a (i+1)+2=d (i+1) ∧ e (i+1)=d (i+1)+3 ∧
      f (i+1)+6=d (i+1)+9*backCarry f L (i+1)) := by
  exact P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.three_growing_one_branch_next_corridor f a e d L i hf ha he hRoom hFG hAG hEG hFA hAE hED hCurrent hNextLow hBack hDBounds

#print axioms P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts.three_growing_one_branch_next_corridor
