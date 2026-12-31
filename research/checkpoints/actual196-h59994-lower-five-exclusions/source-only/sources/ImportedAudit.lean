import P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
set_option autoImplicit false
set_option Elab.async false

def closedLowerFours : List (List Nat) := [[1,5,9,17],[1,5,14,16],[1,5,9,18],[1,5,14,18]]

def closedLowerLevel0 : List (List Nat) := [[2,11,9,14,14],[2,11,9,17,1],[2,11,9,17,4],[2,11,9,17,9]]

def closedLowerLevel1 : List (List Nat) := [[5,3,0,10,9],[5,3,0,15,4],[5,3,0,15,9]]

def closedLowerLevel2 : List (List Nat) := [[10,6,1,1,0],[10,6,1,10,9]]

example
    (target : List Nat) (listed : target∈closedLowerFours) :
    prefixPredecessors target=[] :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.closed_four_predecessors target listed
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.closed_four_predecessors

example
    (t W : Nat) (d : Nat → Nat) (wide : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4∈closedLowerFours) : False :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_four_impossible t W d wide can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_four_impossible

example
    (t W : Nat) (d : Nat → Nat) (wide : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedLowerLevel0) : False :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_level0_impossible t W d wide can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_level0_impossible

example
    (t W : Nat) (d : Nat → Nat) (wide : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedLowerLevel1) : False :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_level1_impossible t W d wide can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_level1_impossible

example
    (t W : Nat) (d : Nat → Nat) (wide : 8≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedLowerLevel2) : False :=
  P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_level2_impossible t W d wide can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions.actual_closed_lower_level2_impossible
