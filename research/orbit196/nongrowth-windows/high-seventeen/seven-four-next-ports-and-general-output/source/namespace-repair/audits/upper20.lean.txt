import P196.Direct196Nongrowth.SevenFourNineFourteenBounded

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap

example
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : ∀ r, r<N → nextColumns f N r=a r)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=9 ∧ a (i-1)=14 ∧ e (i-1)=10)
    (hLow : carry f i=0 ∧ carry a i=1 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=1 ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=1)
    (hSmall : f i≤9) :
    f i=9 ∧ a i=9 ∧ e i=4 ∧ d i=5 ∧
    carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0 ∧
    backCarry f N i=1 ∧ backCarry f N (i+1)=1 ∧
    backCarry a (N+1) i=0 ∧ backCarry a (N+1) (i+1)=0 ∧
    backCarry e (N+2) i=0 := by
  exact P196.Direct196Nongrowth.SevenFourNineFourteenBounded.three_growing_nine_fourteen_bounded f a e d N i hf ha he hRoom hFG hAG hEG hFA hAE hED hPrevious hLow hBackPrevious hSmall

#print axioms P196.Direct196Nongrowth.SevenFourNineFourteenBounded.three_growing_nine_fourteen_bounded
