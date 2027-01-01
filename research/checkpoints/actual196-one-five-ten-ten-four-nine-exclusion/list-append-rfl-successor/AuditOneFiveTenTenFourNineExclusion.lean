import P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion

namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion.ImportedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,4,9]) : False := by
  exact actual_one_five_ten_ten_four_nine_impossible t W d room can word

#print axioms actual_one_five_ten_ten_four_nine_impossible
end P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion.ImportedAudit
