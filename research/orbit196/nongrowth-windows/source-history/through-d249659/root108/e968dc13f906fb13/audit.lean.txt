import P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization

example
    (k W p z : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hp : p<2) (hz : z<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,8+9*p,3+9*z]) : False :=
  P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_fourteen_eight_three_family_impossible k W p z d hW hp hz hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_fourteen_eight_three_family_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,16,15]) : False :=
  P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_two_sixteen_fifteen_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_two_sixteen_fifteen_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,13,11]) : False :=
  P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_five_thirteen_eleven_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_five_thirteen_eleven_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[11,7,3]) : False :=
  P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_eleven_seven_three_impossible k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion.actual196_eleven_seven_three_impossible

