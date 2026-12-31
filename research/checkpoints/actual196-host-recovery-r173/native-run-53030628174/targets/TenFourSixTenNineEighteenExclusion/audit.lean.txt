import P196.Actual196NongrowthAdjacency.TenFourSixTenNineEighteenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.TenFourSixTenNineEighteenExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (word : wordPrefix (nextColumns q K) 6=[10,4,6,10,9,18]) : False :=
  supplied_ten_four_six_ten_nine_eighteen_impossible q K ad room word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,10,9,18]) : False :=
  actual_ten_four_six_ten_nine_eighteen_impossible t W d room can word

#print axioms supplied_ten_four_six_ten_nine_eighteen_impossible
#print axioms actual_ten_four_six_ten_nine_eighteen_impossible
