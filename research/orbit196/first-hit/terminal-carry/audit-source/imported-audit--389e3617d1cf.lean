import P196.Actual196ElevenZeroTenNineObstruction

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

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[11,0,10,9,0]) : False :=
  Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_zero_impossible t L d hL hd hp

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[11,0,10,9,10]) : False :=
  Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_ten_impossible t L d hL hd hp

#print axioms Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_zero_impossible
#print Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_zero_impossible
#print axioms Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_ten_impossible
#print Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_ten_impossible

#check @Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_zero_impossible
#check @Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_ten_impossible
