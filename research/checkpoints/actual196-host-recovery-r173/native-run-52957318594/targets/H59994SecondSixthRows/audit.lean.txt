import P196.Actual196NongrowthAdjacency.H59994SecondSixthRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994SecondSixthRows
set_option autoImplicit false
set_option Elab.async false

example
    (X : Nat) (lo : 4≤X) (hi : X≤9) :
    prefixPredecessors [2,14,14,4,2,X] = [[1,7,7,2,1,X/2]] := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondSixthRows.selected_second_residual_predecessors X lo hi

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondSixthRows.selected_second_residual_predecessors

example
    (t W : Nat) (d e : Nat → Nat) (K mode X : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 4≤X) (hi : X≤9)
    (word : wordPrefix (columnSum d W) 6=[2,14,14,4,2,X]) :
    PreviousColumnRow t W d e K mode ∧
    wordPrefix (columnSum e K) 6=[1,7,7,2,1,X/2] ∧
    2≤columnSum e K 5 ∧ columnSum e K 5≤4 := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondSixthRows.supplied_second_residual_sixth t W d e K mode X history sourceRoom targetRoom lo hi word

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondSixthRows.supplied_second_residual_sixth
