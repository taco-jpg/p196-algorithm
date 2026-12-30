import P196.Direct196Nongrowth.ThreeTwelveSevenFollowing
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_three_growing_three_twelve_seven_small_profiles
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hFPrev : f (i-1)=3) (hAPrev : a (i-1)=12)
    (hEPrev : e (i-1)=7)
    (hDBack : backCarry d (N+3) i=0) :
    carry f i=0 ∧ carry a i=1 ∧ carry e i=0 ∧
    backCarry a (N+1) i=0 ∧ 8≤d i ∧ d i≤9 ∧
    ((a i=7 ∧ e i=10 ∧ d i=8 ∧
        carry a (i+1)=0 ∧ carry e (i+1)=1 ∧
        backCarry e (N+2) i=1 ∧
        ((f i=4 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
         (f i=13 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))) ∨
     (a i=8 ∧ e i=11 ∧ d i=9 ∧
        carry a (i+1)=0 ∧ carry e (i+1)=1 ∧
        backCarry e (N+2) i=1 ∧ backCarry d (N+3) (i+1)=0 ∧
        ((f i=5 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
         (f i=14 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))) ∨
     (a i=9 ∧ e i=2 ∧ d i=9 ∧
        carry a (i+1)=1 ∧ carry e (i+1)=0 ∧
        backCarry e (N+2) i=0 ∧
        backCarry a (N+1) (i+1)=0 ∧ backCarry d (N+3) (i+1)=0 ∧
        ((f i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
         (f i=15 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))))  := by
  exact P196.Direct196Nongrowth.ThreeTwelveSevenFollowing.three_growing_three_twelve_seven_small_profiles f a e d N i hf ha he hd hi0 hi hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hDBack

#print axioms P196.Direct196Nongrowth.ThreeTwelveSevenFollowing.three_growing_three_twelve_seven_small_profiles
