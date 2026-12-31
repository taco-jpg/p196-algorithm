import P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
set_option autoImplicit false
set_option Elab.async false

example (Y : Nat) :
    P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lowerThirdGrowingRows Y =
  if Y=2 then [[9,16,3,7,2,9],[9,16,3,7,2,18],[9,16,3,7,11,18],[9,16,3,16,2,9],[9,16,3,16,2,18],[9,16,3,16,11,18],[9,16,12,7,2,9],[9,16,12,7,2,18],[9,16,12,7,11,18],[9,16,12,16,2,9],[9,16,12,16,2,18],[9,16,12,16,11,18]]
  else if Y=3 then [[9,16,3,7,2,9],[9,16,3,16,2,9],[9,16,12,7,2,9],[9,16,12,16,2,9]]
  else [] := by
  rfl

example
    (Y n : Nat) (lo : 2≤Y) (hi : Y≤4) (hn : n<2) :
    prefixPredecessors [10,6,1,1,0,Y+9*n] =
      [[5,3,0,10,9,9+(Y+9*n+1)/2]] :=
  P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lower_first_predecessors Y n lo hi hn
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lower_first_predecessors

example
    (Y : Nat) (lo : 2≤Y) (hi : Y≤4) :
    prefixPredecessors [10,6,1,10,9,Y+9] =
      [[5,3,0,15,4,(Y+9)/2],[5,3,0,15,9,(Y+8)/2]] :=
  P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lower_second_predecessors Y lo hi
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lower_second_predecessors

example
    (Y : Nat) (lo : 2≤Y) (hi : Y≤4) :
    prefixPredecessors [10,6,10,10,9,Y+9] =
      [5,3,5,5,4,10+(Y+9)/2] :: lowerThirdGrowingRows Y :=
  P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lower_third_predecessors Y lo hi
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lower_third_predecessors

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W :=
  P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.supplied_lower_third_sixth t W d e K mode Y history sourceRoom targetRoom lo hi word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.supplied_lower_third_sixth

example
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,13]) : False :=
  P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.actual_lower_third_thirteen_impossible t W d room can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.actual_lower_third_thirteen_impossible
