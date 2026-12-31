import P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open SevenColumn
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
set_option autoImplicit false
set_option Elab.async false

example :
    newExploredRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  exact P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint.complete_new_explored_rows

#print axioms P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint.complete_new_explored_rows
