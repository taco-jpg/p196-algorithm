import P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows
open SevenColumn
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows
set_option autoImplicit false
set_option Elab.async false

example : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows.targetRows = (
[[10,5,6,17,9],[5,2,13,8,4],[2,11,6,4,2]]
    ) := by
  rfl

example : P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows.sourceRows = (
[[[5,2,13,8,4]],[[2,11,6,4,2]],[[1,5,13,1,11]]]
    ) := by
  rfl

example (i : Fin 3) :
    prefixPredecessors (targetRows.getD i.val [])=sourceRows.getD i.val [] := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows.terminal_zero_predecessors i

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows.terminal_zero_predecessors
