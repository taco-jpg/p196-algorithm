import P196.Direct196Nongrowth.SevenFourSevenFollowing

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap

example
    (d u r q s : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hRoom : 0<i ∧ i+1<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQG : carry q L=1)
    (hDU : nextColumns d L i=u i)
    (hUR : nextColumns u L i=r i)
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hPreviousQ : q (i-1)=17) (hTwo : d i=2)
    (hLower : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d L i=0 ∧ backCarry u L i=0 ∧ backCarry r L i=1)
    (hNoEight : s i≠8) :
    backCarry d L (i+1)=1 ∧ 9≤d (i+1) ∧ u i=5 ∧
    r i=10+backCarry u L (i+1) ∧
    q i=1+2*backCarry u L (i+1)+backCarry r L (i+1) ∧
    s i=9+2*backCarry u L (i+1)+backCarry r L (i+1) ∧
    carry q (i+1)=0 ∧ backCarry q L i=0 := by
  exact P196.Direct196Nongrowth.SevenFourSevenFollowing.two_seventeen_not_eight_next_ports d u r q s L i hd hu hr hq hRoom hDNG hUNG hRNG hQG hDU hUR hRQ hQS hPreviousQ hTwo hLower hBack hNoEight

#print axioms P196.Direct196Nongrowth.SevenFourSevenFollowing.two_seventeen_not_eight_next_ports

example
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=7 ∧ a (i-1)=16 ∧ e (i-1)=11)
    (hLower : carry f i=0 ∧ carry a i=1 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=1)
    (hDLower : 9≤d i) :
    carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧
    carry e (i+1)=0 ∧ backCarry e (N+2) i=0 ∧
    ((f i=2 ∧ a i=9 ∧ e i=7 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
     (f i=3 ∧ a i=10 ∧ e i=8 ∧ d i=10 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
     (f i=11 ∧ a i=9 ∧ e i=7 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1) ∨
     (f i=12 ∧ a i=10 ∧ e i=8 ∧ d i=10 ∧ carry f (i+1)=1 ∧ backCarry f N i=1)) := by
  exact P196.Direct196Nongrowth.SevenFourSevenFollowing.three_growing_seven_sixteen_eleven_large_profiles f a e d N i hf ha he hRoom hFG hAG hEG hFA hAE hED hPrevious hLower hBackPrevious hDLower

#print axioms P196.Direct196Nongrowth.SevenFourSevenFollowing.three_growing_seven_sixteen_eleven_large_profiles

