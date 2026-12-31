import P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows
set_option autoImplicit false
set_option Elab.async false

example : P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows.nextTargets = [[2,9,0,14,0],[2,9,0,14,2],[2,9,2,16,14],[2,9,2,16,17]] := by rfl
example : P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows.nextSources = [[[1,4,10,6,10]],[[1,4,10,6,11]],[[1,4,11,7,17]],[[1,4,11,7,18]]] := by rfl

example (i : Fin 4) :
    prefixPredecessors (nextTargets.getD i.val [])=nextSources.getD i.val [] := by
  exact P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows.next_opposite_predecessors i

#print axioms P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows.next_opposite_predecessors
