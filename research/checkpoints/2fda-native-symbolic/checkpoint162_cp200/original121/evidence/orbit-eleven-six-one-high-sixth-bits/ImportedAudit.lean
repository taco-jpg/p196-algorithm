import P196.Actual196ElevenSixOneHighSixthBits

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196ElevenSixOneHighSixthBits

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L B F : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hB1 : 1≤B) (hB8 : B≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,9,8,7,7+B,F]) :
    B≤F+1 ∧ F≤B+10 :=
  @Actual196ElevenSixOneHighSixthBits.actual_one_nine_eight_seven_tail_bounds t L B F d hL hB1 hB8 hd hp

#check @Actual196ElevenSixOneHighSixthBits.actual_one_nine_eight_seven_tail_bounds
#print axioms Actual196ElevenSixOneHighSixthBits.actual_one_nine_eight_seven_tail_bounds

example (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,4,9]) : False :=
  @Actual196ElevenSixOneHighSixthBits.actual_five_seventeen_four_nine_impossible t L d hL hd hp

#check @Actual196ElevenSixOneHighSixthBits.actual_five_seventeen_four_nine_impossible
#print axioms Actual196ElevenSixOneHighSixthBits.actual_five_seventeen_four_nine_impossible

example (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,13,4]) : False :=
  @Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_four_impossible t L d hL hd hp

#check @Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_four_impossible
#print axioms Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_four_impossible

example (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,13,0,1,14,18]) : False :=
  @Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_zero_high_sixth_impossible t L d hL hd hp

#check @Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_zero_high_sixth_impossible
#print axioms Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_zero_high_sixth_impossible

example (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) :
    a=1 ∧ b=1 ∧ ElevenFifteenTenNongrowingHistory t L d :=
  @Actual196ElevenSixOneHighSixthBits.actual_eleven_six_one_high_sixth_bits t L a b d hL ha hb hd hp

#check @Actual196ElevenSixOneHighSixthBits.actual_eleven_six_one_high_sixth_bits
#print axioms Actual196ElevenSixOneHighSixthBits.actual_eleven_six_one_high_sixth_bits

#check @Actual196ElevenSixOneHighSixthBits.actual_one_nine_eight_seven_tail_bounds
#check @Actual196ElevenSixOneHighSixthBits.actual_five_seventeen_four_nine_impossible
#check @Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_four_impossible
#check @Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_zero_high_sixth_impossible
#check @Actual196ElevenSixOneHighSixthBits.actual_eleven_six_one_high_sixth_bits
