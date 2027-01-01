import P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
namespace P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound.Audit
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
set_option autoImplicit false
set_option Elab.async false

example (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,6,11,5,12,V]) : V≤12 := by
  exact actual_one_six_eleven_five_twelve_sixth_bound t W V d room can word

example (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,13,2,12,5,V]) : V≤6 := by
  exact actual_two_thirteen_two_twelve_five_sixth_bound t W V d room can word

#print axioms P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound.actual_one_six_eleven_five_twelve_sixth_bound
#print axioms P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound.actual_two_thirteen_two_twelve_five_sixth_bound
end P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound.Audit
