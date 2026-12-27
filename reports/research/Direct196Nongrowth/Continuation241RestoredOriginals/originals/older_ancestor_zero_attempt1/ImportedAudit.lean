import P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction
set_option autoImplicit false

example
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hTwo : a v=2) (hZero : a (v+2)=0) :
    a (v+1)≠8 ∧ a (v+1)≠17 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction.growing_two_zero_middle_exclusions f a F A v hf hAF hfg hfa hRoom hTwo hZero

example
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A)
    (hCurrent : a v=2+9*carry a (A-v))
    (hMiddle : a (v+1)=8+9*carry a (A-(v+1)))
    (hZero : a (v+2)=0) :
    carry a (A-v)=1 ∧ a v=11 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction.growing_base_two_zero_requires_back_one f a F A v hf ha hAF hfg hfa hRoom hCurrent hMiddle hZero

#print axioms P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction.growing_two_zero_middle_exclusions
#print axioms P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction.growing_base_two_zero_requires_back_one
