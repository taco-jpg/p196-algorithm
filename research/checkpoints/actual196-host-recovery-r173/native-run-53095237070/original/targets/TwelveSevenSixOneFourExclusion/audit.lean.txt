import P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion

namespace P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion.Audit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[12,7,6,1,4]) : False := by
  exact actual_twelve_seven_six_one_four_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion.actual_twelve_seven_six_one_four_impossible

end P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion.Audit
