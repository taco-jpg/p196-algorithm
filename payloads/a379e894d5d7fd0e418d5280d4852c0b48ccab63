import P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingReflectedD

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (f a e d : Nat → Nat) (L i : Nat)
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
    (hd : Admissible (L+3) d) :
    backCarry d (L+3) (i+2)=1 := by
  exact P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingReflectedD.three_growing_zero_following_reflected_d_one
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall hZero hd

#print axioms P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingReflectedD.three_growing_zero_following_reflected_d_one
