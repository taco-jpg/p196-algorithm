import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Four new fifth-coordinate inverse equations.
The four targets are absent from the accepted Native52 cache. Existing
CP158/159 four-coordinate actual ancestry is reused separately, not reproved. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def nextTargets : List (List Nat) := [[2,9,0,14,0],[2,9,0,14,2],[2,9,2,16,14],[2,9,2,16,17]]

def nextSources : List (List (List Nat)) := [[[1,4,10,6,10]],[[1,4,10,6,11]],[[1,4,11,7,17]],[[1,4,11,7,18]]]

theorem next_opposite_predecessors (i : Fin 4) :
    prefixPredecessors (nextTargets.getD i.val [])=nextSources.getD i.val [] := by
  have checked : ∀ j : Fin 4,
      prefixPredecessors (nextTargets.getD j.val [])=nextSources.getD j.val [] := by decide
  exact checked i

#print axioms next_opposite_predecessors
end P196.Actual196NongrowthAdjacency.H59994LowerOppositeNextRows
