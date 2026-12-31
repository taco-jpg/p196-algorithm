import P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
open P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (wide : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedParents) : False := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.actual_closed_parent_impossible t W d wide can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.actual_closed_parent_impossible

example
    (t W : Nat) (d : Nat → Nat) (wide : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedRows) : False := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.actual_equal_bits_impossible t W d wide can word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.actual_equal_bits_impossible

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    (PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W) ∧
    11≤K ∧ 12≤W ∧ columnSum e K 2+columnSum e K 3=19 := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.supplied_lower_third_opposite_columns t W d e K mode Y history sourceRoom targetRoom lo hi word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.supplied_lower_third_opposite_columns

example : P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.closedParents=[[4,18,1,3,11],[4,18,1,3,15],[4,18,5,18,0],[4,18,5,18,5]] := by rfl

example : P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns.closedRows=[[9,16,3,7,2],[9,16,3,7,11],[9,16,12,16,2],[9,16,12,16,11]] := by rfl

example (Y : Nat) :
    P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection.lowerThirdGrowingRows Y =
  if Y=2 then [[9,16,3,7,2,9],[9,16,3,7,2,18],[9,16,3,7,11,18],[9,16,3,16,2,9],[9,16,3,16,2,18],[9,16,3,16,11,18],[9,16,12,7,2,9],[9,16,12,7,2,18],[9,16,12,7,11,18],[9,16,12,16,2,9],[9,16,12,16,2,18],[9,16,12,16,11,18]]
  else if Y=3 then [[9,16,3,7,2,9],[9,16,3,16,2,9],[9,16,12,7,2,9],[9,16,12,16,2,9]]
  else [] := by
  rfl

example (t W : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t W d e K mode ↔
    Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=mode := by rfl
