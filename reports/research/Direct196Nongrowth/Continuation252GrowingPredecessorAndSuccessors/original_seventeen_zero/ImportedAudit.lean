import P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor
open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

example
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor.growing_seventeen_zero_predecessor f a F A v hf hAF hfg hfa hRoom hSeventeen hZero

#print axioms P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor.growing_seventeen_zero_predecessor
