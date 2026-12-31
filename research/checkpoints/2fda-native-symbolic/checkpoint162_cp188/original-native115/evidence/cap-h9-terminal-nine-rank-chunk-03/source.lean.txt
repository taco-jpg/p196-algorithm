import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 96 through 127; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk03
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [1,8,11,10,2,14,17,2,11] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,17,3,13] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,17,3,14] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,18,5,0] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,18,5,1] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,18,6,2] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,18,6,4] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,17,6,18,0] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,17,8,0,10] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,17,8,0,11] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,17,8,1,13] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,17,8,1,14] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,4,1,1,8,7] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,4,1,1,8,8] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,4,2,6,5,12] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,4,2,6,5,14] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,4,2,6,6,15] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,4,2,6,6,16] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,9,0,11,7,17] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,9,0,11,7,18] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,9,1,16,5,2] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,9,1,16,5,4] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,9,1,16,6,5] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,9,1,16,6,6] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,5,7,4,18,2] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,5,7,4,18,3] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,5,7,6,0,13] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,5,7,6,0,14] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,5,7,6,1,15] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,5,7,6,1,16] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,6,10,18,7,10] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,6,10,18,7,11] 1=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [1,8,11,10,2,14,17,2,11] ∧
    BreaksNineReflection [1,8,11,10,2,14,17,3,13] ∧
    BreaksNineReflection [1,8,11,10,2,14,17,3,14] ∧
    BreaksNineReflection [1,8,11,10,2,14,18,5,0] ∧
    BreaksNineReflection [1,8,11,10,2,14,18,5,1] ∧
    BreaksNineReflection [1,8,11,10,2,14,18,6,2] ∧
    BreaksNineReflection [1,8,11,10,2,14,18,6,4] ∧
    BreaksNineReflection [1,8,11,10,2,17,6,18,0] ∧
    BreaksNineReflection [1,8,11,10,2,17,8,0,10] ∧
    BreaksNineReflection [1,8,11,10,2,17,8,0,11] ∧
    BreaksNineReflection [1,8,11,10,2,17,8,1,13] ∧
    BreaksNineReflection [1,8,11,10,2,17,8,1,14] ∧
    BreaksNineReflection [1,8,11,10,4,1,1,8,7] ∧
    BreaksNineReflection [1,8,11,10,4,1,1,8,8] ∧
    BreaksNineReflection [1,8,11,10,4,2,6,5,12] ∧
    BreaksNineReflection [1,8,11,10,4,2,6,5,14] ∧
    BreaksNineReflection [1,8,11,10,4,2,6,6,15] ∧
    BreaksNineReflection [1,8,11,10,4,2,6,6,16] ∧
    BreaksNineReflection [1,8,11,10,9,0,11,7,17] ∧
    BreaksNineReflection [1,8,11,10,9,0,11,7,18] ∧
    BreaksNineReflection [1,8,11,10,9,1,16,5,2] ∧
    BreaksNineReflection [1,8,11,10,9,1,16,5,4] ∧
    BreaksNineReflection [1,8,11,10,9,1,16,6,5] ∧
    BreaksNineReflection [1,8,11,10,9,1,16,6,6] ∧
    BreaksNineReflection [1,8,11,11,5,7,4,18,2] ∧
    BreaksNineReflection [1,8,11,11,5,7,4,18,3] ∧
    BreaksNineReflection [1,8,11,11,5,7,6,0,13] ∧
    BreaksNineReflection [1,8,11,11,5,7,6,0,14] ∧
    BreaksNineReflection [1,8,11,11,5,7,6,1,15] ∧
    BreaksNineReflection [1,8,11,11,5,7,6,1,16] ∧
    BreaksNineReflection [1,8,11,11,6,10,18,7,10] ∧
    BreaksNineReflection [1,8,11,11,6,10,18,7,11] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk03
