import P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion

namespace P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion.Audit
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,14,3,0]) : False := by
  exact actual_one_five_fourteen_three_zero_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,11,8,7,0]) : False := by
  exact actual_two_eleven_eight_seven_zero_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,2,17,14,0]) : False := by
  exact actual_five_two_seventeen_fourteen_zero_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,5,15,9,2]) : False := by
  exact actual_ten_five_fifteen_nine_two_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion.actual_one_five_fourteen_three_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion.actual_two_eleven_eight_seven_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion.actual_five_two_seventeen_fourteen_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion.actual_ten_five_fifteen_nine_two_impossible
end P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion.Audit
