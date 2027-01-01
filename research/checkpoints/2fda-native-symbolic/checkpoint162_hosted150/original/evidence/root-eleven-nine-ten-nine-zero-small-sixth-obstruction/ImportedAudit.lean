import P196.Actual196ElevenNineTenNineZeroSmallSixthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxDepth 1000000
set_option pp.maxSteps 1000000

example (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,9,10,9,0,0]) : False :=
  Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_zero_impossible t L d hL hd hp

example (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,9,10,9,0,1]) : False :=
  Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_one_impossible t L d hL hd hp

#print axioms Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_zero_impossible
#print Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_zero_impossible
#print axioms Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_one_impossible
#print Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_one_impossible

#check @Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_zero_impossible
#check @Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_one_impossible
