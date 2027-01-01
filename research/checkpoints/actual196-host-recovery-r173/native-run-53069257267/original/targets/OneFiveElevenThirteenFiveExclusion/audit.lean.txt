import P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion

namespace P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion.ImportedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,5,10,13]) :
    columnSum d W 4≤17 :=
  actual_one_five_ten_thirteen_fifth_le_seventeen t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,7,15,9]) : False :=
  actual_ten_four_seven_fifteen_nine_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,11,13,5]) : False :=
  actual_one_five_eleven_thirteen_five_impossible t W d room can word

#print axioms actual_one_five_ten_thirteen_fifth_le_seventeen
#print axioms actual_ten_four_seven_fifteen_nine_impossible
#print axioms actual_one_five_eleven_thirteen_five_impossible
end P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion.ImportedAudit
