import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 352 through 383; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk11
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [5,14,2,17,7,10,0,13,16] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,10,0,18,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,10,0,18,6] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,10,5,3,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,10,5,3,17] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,10,5,8,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,10,5,8,7] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,14,15,3,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,14,15,3,7] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,14,15,7,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,2,17,7,14,15,7,17] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,10,13,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,10,13,6] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,10,17,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,10,17,16] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,15,3,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,15,3,7] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,15,7,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,13,9,15,7,17] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,4,5,13,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,4,5,13,16] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,4,5,18,2] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,4,5,18,6] 1=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,9,5,3,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,9,5,3,17] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,9,5,8,2] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,2,18,9,5,8,7] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,0,13,12] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,0,13,16] 3=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,0,18,2] 2=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,0,18,6] 2=true ∧
    checkRow table prefixPredecessors [5,14,7,7,3,10,5,3,12] 3=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [5,14,2,17,7,10,0,13,16] ∧
    BreaksNineReflection [5,14,2,17,7,10,0,18,2] ∧
    BreaksNineReflection [5,14,2,17,7,10,0,18,6] ∧
    BreaksNineReflection [5,14,2,17,7,10,5,3,12] ∧
    BreaksNineReflection [5,14,2,17,7,10,5,3,17] ∧
    BreaksNineReflection [5,14,2,17,7,10,5,8,2] ∧
    BreaksNineReflection [5,14,2,17,7,10,5,8,7] ∧
    BreaksNineReflection [5,14,2,17,7,14,15,3,2] ∧
    BreaksNineReflection [5,14,2,17,7,14,15,3,7] ∧
    BreaksNineReflection [5,14,2,17,7,14,15,7,12] ∧
    BreaksNineReflection [5,14,2,17,7,14,15,7,17] ∧
    BreaksNineReflection [5,14,7,2,13,9,10,13,2] ∧
    BreaksNineReflection [5,14,7,2,13,9,10,13,6] ∧
    BreaksNineReflection [5,14,7,2,13,9,10,17,12] ∧
    BreaksNineReflection [5,14,7,2,13,9,10,17,16] ∧
    BreaksNineReflection [5,14,7,2,13,9,15,3,2] ∧
    BreaksNineReflection [5,14,7,2,13,9,15,3,7] ∧
    BreaksNineReflection [5,14,7,2,13,9,15,7,12] ∧
    BreaksNineReflection [5,14,7,2,13,9,15,7,17] ∧
    BreaksNineReflection [5,14,7,2,18,4,5,13,12] ∧
    BreaksNineReflection [5,14,7,2,18,4,5,13,16] ∧
    BreaksNineReflection [5,14,7,2,18,4,5,18,2] ∧
    BreaksNineReflection [5,14,7,2,18,4,5,18,6] ∧
    BreaksNineReflection [5,14,7,2,18,9,5,3,12] ∧
    BreaksNineReflection [5,14,7,2,18,9,5,3,17] ∧
    BreaksNineReflection [5,14,7,2,18,9,5,8,2] ∧
    BreaksNineReflection [5,14,7,2,18,9,5,8,7] ∧
    BreaksNineReflection [5,14,7,7,3,10,0,13,12] ∧
    BreaksNineReflection [5,14,7,7,3,10,0,13,16] ∧
    BreaksNineReflection [5,14,7,7,3,10,0,18,2] ∧
    BreaksNineReflection [5,14,7,7,3,10,0,18,6] ∧
    BreaksNineReflection [5,14,7,7,3,10,5,3,12] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk11
