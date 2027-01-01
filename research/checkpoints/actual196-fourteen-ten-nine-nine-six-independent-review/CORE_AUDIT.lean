import P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

#check @P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_three_twelve_eleven_high_fourth_impossible
example
    (t W V : Nat) (d : Nat → Nat)
    (large : 13≤V) (room : 4≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[3,12,11,V]) : False :=
  P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_three_twelve_eleven_high_fourth_impossible t W V d large room can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_three_twelve_eleven_high_fourth_impossible

#check @P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_fourteen_ten_nine_nine_six_impossible
example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,10,9,9,6]) : False :=
  P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_fourteen_ten_nine_nine_six_impossible t W d room can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenTenNineNineSixExclusion.actual_fourteen_ten_nine_nine_six_impossible
