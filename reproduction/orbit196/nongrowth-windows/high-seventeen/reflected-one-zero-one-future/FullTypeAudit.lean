import P196.Orbit196.NongrowthWindows.HighSeventeen.ReflectedOneZeroOneFuture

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
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧
      carry s i=1 ∧ carry v i=1)
    (hBack : backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)
    (hMode :
      (q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧
        backCarry u N i=1 ∧ backCarry r N i=1) ∨
      (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧
        backCarry u N i=0 ∧ backCarry r N i=0))
    (hResidue : s i%5≠2 ∧ s i%5≠3)   : v i=9 ∧ (s i=4 ∨ s i=9) ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry v (i+1)=1 ∧
    (q (i-1)=3 → 7≤d i ∧ d i≤8 ∧
      ((d i=7 ∧ u i=15 ∧ r i=10 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=7 ∧ u i=16 ∧ r i=12 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=8 ∧ u i=17 ∧ r i=14 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=8 ∧ u i=18 ∧ r i=17 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) ∧
    (q (i-1)=12 → 9≤d i ∧ d i≤11 ∧
      ((d i=9 ∧ u i=0 ∧ r i=0 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=10 ∧ u i=1 ∧ r i=2 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=10 ∧ u i=2 ∧ r i=4 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=11 ∧ u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) := by
  exact P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture.after_twelve_thirteen_guarded_profiles d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hLow hBack hMode hResidue

#print axioms P196.Direct196Nongrowth.HighSeventeenReflectedOneZeroOneFuture.after_twelve_thirteen_guarded_profiles
