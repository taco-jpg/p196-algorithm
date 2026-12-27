import P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom
open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor
set_option autoImplicit false
set_option Elab.async false

example
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hEleven : a v=11)
    (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0) (hv0 : 0<v) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1 ∧
    f (v-1)=4+9*carry f v ∧ backCarry f F (v-1)=carry f v := by
  exact P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom.growing_eleven_seventeen_zero_predecessor f a F A v hf hAF hfg hfa hRoom hEleven hSeventeen hZero hv0

example
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0)
    (hPrefix : f 0=18 ∧ (f 1=7 ∨ f 1=16) ∧ (f 2=4 ∨ f 2=13) ∧
      (f 3=5 ∨ f 3=14) ∧ (f 4=8 ∨ f 4=17)) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1 ∧
    v+2<F ∧ 5≤v ∧ v+7<F ∧
    (a v=11 → 6≤v ∧ f (v-1)=4+9*carry f v ∧
      backCarry f F (v-1)=carry f v) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom.growing_seventeen_zero_retained_prefix_room f a F A v hf hAF hfg hfa hRoom hSeventeen hZero hPrefix

#print axioms P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom.growing_eleven_seventeen_zero_predecessor
#print axioms P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom.growing_seventeen_zero_retained_prefix_room
