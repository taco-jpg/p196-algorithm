import P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
open P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedIncomingFives) : False := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered.actual_closed_five_impossible t W d room can word

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered.actual_closed_five_impossible

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[1,7,7,2,1,Y]) :
    (PreviousColumnRow t W d e K mode ∧
      wordPrefix (columnSum e K) 6∈secondEarlierRows Y ∧ mode=1 ∧ K+1=W) ∧
    wordPrefix (columnSum e K) 6∈filteredEarlierRows Y := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered.supplied_second_earlier_filtered t W d e K mode Y history sourceRoom targetRoom lo hi word

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered.supplied_second_earlier_filtered
