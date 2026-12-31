import P196.Agent104P620Witness.PrefixInverse

/-! SOURCE_ONLY_UNCOMPILED. Three new exact inverse rows for the SAME p1
terminal00 branch. The terminal actual obstruction is reused from accepted
CP162 Terminal. These rows alone do not assert actual occurrence. -/
namespace P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def targetRows : List (List Nat) :=
  [[10,5,6,17,9],[5,2,13,8,4],[2,11,6,4,2]]

def sourceRows : List (List (List Nat)) :=
  [[[5,2,13,8,4]],[[2,11,6,4,2]],[[1,5,13,1,11]]]

theorem terminal_zero_predecessors (i : Fin 3) :
    prefixPredecessors (targetRows.getD i.val [])=sourceRows.getD i.val [] := by
  have all : ∀ j : Fin 3,
      prefixPredecessors (targetRows.getD j.val [])=sourceRows.getD j.val [] := by decide
  exact all i

#print axioms terminal_zero_predecessors
end P196.Actual196NongrowthAdjacency.OneFourElevenSevenPOneTerminalZeroRows
