import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 384 through 415; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk12
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [5,14,7,7,3,10,5,3,17] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,5,8,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,5,8,7] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,1,3,12] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,1,3,17] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,1,8,2] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,1,8,7] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,5,13,12] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,5,13,16] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,5,18,2] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,0,5,18,6] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,4,15,13,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,4,15,13,6] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,4,15,17,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,8,4,15,17,16] 3=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,1,3,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,1,3,17] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,1,8,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,1,8,7] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,5,13,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,5,13,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,5,18,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,3,0,5,18,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,9,15,13,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,9,15,13,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,9,15,17,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,9,15,17,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,10,0,13,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,10,0,13,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,10,0,18,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,10,0,18,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,12,12,7,10,5,3,12] 1=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [5,14,7,7,3,10,5,3,17] ∧
    BreaksNineReflection [5,14,7,7,3,10,5,8,2] ∧
    BreaksNineReflection [5,14,7,7,3,10,5,8,7] ∧
    BreaksNineReflection [5,14,7,7,8,0,1,3,12] ∧
    BreaksNineReflection [5,14,7,7,8,0,1,3,17] ∧
    BreaksNineReflection [5,14,7,7,8,0,1,8,2] ∧
    BreaksNineReflection [5,14,7,7,8,0,1,8,7] ∧
    BreaksNineReflection [5,14,7,7,8,0,5,13,12] ∧
    BreaksNineReflection [5,14,7,7,8,0,5,13,16] ∧
    BreaksNineReflection [5,14,7,7,8,0,5,18,2] ∧
    BreaksNineReflection [5,14,7,7,8,0,5,18,6] ∧
    BreaksNineReflection [5,14,7,7,8,4,15,13,2] ∧
    BreaksNineReflection [5,14,7,7,8,4,15,13,6] ∧
    BreaksNineReflection [5,14,7,7,8,4,15,17,12] ∧
    BreaksNineReflection [5,14,7,7,8,4,15,17,16] ∧
    BreaksNineReflection [5,18,12,12,3,0,1,3,12] ∧
    BreaksNineReflection [5,18,12,12,3,0,1,3,17] ∧
    BreaksNineReflection [5,18,12,12,3,0,1,8,2] ∧
    BreaksNineReflection [5,18,12,12,3,0,1,8,7] ∧
    BreaksNineReflection [5,18,12,12,3,0,5,13,12] ∧
    BreaksNineReflection [5,18,12,12,3,0,5,13,16] ∧
    BreaksNineReflection [5,18,12,12,3,0,5,18,2] ∧
    BreaksNineReflection [5,18,12,12,3,0,5,18,6] ∧
    BreaksNineReflection [5,18,12,12,7,9,15,13,2] ∧
    BreaksNineReflection [5,18,12,12,7,9,15,13,6] ∧
    BreaksNineReflection [5,18,12,12,7,9,15,17,12] ∧
    BreaksNineReflection [5,18,12,12,7,9,15,17,16] ∧
    BreaksNineReflection [5,18,12,12,7,10,0,13,12] ∧
    BreaksNineReflection [5,18,12,12,7,10,0,13,16] ∧
    BreaksNineReflection [5,18,12,12,7,10,0,18,2] ∧
    BreaksNineReflection [5,18,12,12,7,10,0,18,6] ∧
    BreaksNineReflection [5,18,12,12,7,10,5,3,12] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk12
