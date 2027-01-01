import P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,10,16,7,17]) : False := by
  exact P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion.actual_one_ten_sixteen_seven_seventeen_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion.actual_one_ten_sixteen_seven_seventeen_impossible
