import P196.Direct196Nongrowth.SevenFourTwelveObstruction

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (a h t : Nat)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard a (1+h) t) :
    a≠7 ∧ a≠8 ∧ a≠17 := by
  exact P196.Direct196Nongrowth.SevenFourTwelveObstruction.guard_one_excludes_seven_eight_seventeen a h t hGuard

example
    (d u r q s : Nat → Nat) (N i z : Nat)
    (hd : Admissible N d) (hu : Admissible N u)
    (hr : Admissible N r) (hq : Admissible N q)
    (hi0 : 0<i) (hi : i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hRNG : carry r N=0) (hQG : carry q N=1)
    (hDU : nextColumns d N i=u i)
    (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i)
    (hQS : nextColumns q N i=s i)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q N (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+backCarry s (N+1) (i+1)) z)
    (hD : d i=12) :
    u i=4 ∧ r i=8 ∧ q i=17 ∧ s i=16 ∧
    carry d (i+1)=1 ∧ carry u (i+1)=0 ∧
    carry r (i+1)=0 ∧ carry q (i+1)=1 ∧
    backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧
    backCarry r N (i+1)=0 ∧ backCarry q N i=1 := by
  exact P196.Direct196Nongrowth.SevenFourTwelveObstruction.guarded_twelve_current_ports d u r q s N i z hd hu hr hq hi0 hi hDNG hUNG hRNG hQG hDU hUR hRQ hQS hLow hBack hQPrevious hQBackPrevious hSLow hGuard hD

example
    (f a e d u r q s : Nat → Nat) (N i z : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hu : Admissible (N+3) u) (hr : Admissible (N+3) r)
    (hq : Admissible (N+3) q)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hDNG : carry d (N+3)=0) (hUNG : carry u (N+3)=0)
    (hRNG : carry r (N+3)=0) (hQG : carry q (N+3)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hDU : nextColumns d (N+3) i=u i)
    (hUR : nextColumns u (N+3) i=r i)
    (hRQ : nextColumns r (N+3) i=q i)
    (hQS : nextColumns q (N+3) i=s i)
    (hEDNext : nextColumns e (N+2) (i+1)=d (i+1))
    (hDUNext : nextColumns d (N+3) (i+1)=u (i+1))
    (hURNext : nextColumns u (N+3) (i+1)=r (i+1))
    (hPrevious : f (i-1)=1 ∧ a (i-1)=8 ∧ e (i-1)=16)
    (hGrowLow : carry f i=0 ∧ carry a i=0 ∧ carry e i=1)
    (hGrowBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1)
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d (N+3) i=1 ∧
      backCarry u (N+3) i=0 ∧ backCarry r (N+3) i=0)
    (hQPrevious : q (i-1)=17)
    (hQBackPrevious : backCarry q (N+3) (i-1)=1)
    (hSLow : carry s i=1)
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+backCarry s (N+4) (i+1)) z) :
    d i≠12 ∧ f i≠5 ∧ f i≠14 := by
  exact P196.Direct196Nongrowth.SevenFourTwelveObstruction.seven_four_twelve_and_five_fourteen_impossible f a e d u r q s N i z hf ha he hd hu hr hq hi0 hi hFG hAG hEG hDNG hUNG hRNG hQG hFA hAE hED hDU hUR hRQ hQS hEDNext hDUNext hURNext hPrevious hGrowLow hGrowBackPrevious hLow hBack hQPrevious hQBackPrevious hSLow hGuard

#print axioms P196.Direct196Nongrowth.SevenFourTwelveObstruction.guard_one_excludes_seven_eight_seventeen
#print axioms P196.Direct196Nongrowth.SevenFourTwelveObstruction.guarded_twelve_current_ports
#print axioms P196.Direct196Nongrowth.SevenFourTwelveObstruction.seven_four_twelve_and_five_fourteen_impossible
