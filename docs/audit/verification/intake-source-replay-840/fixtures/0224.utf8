import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 64 through 95; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk02
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [1,8,10,7,14,1,18,16,3] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,3,1,5,17] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,3,1,7,0] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,3,1,7,1] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,13,7,15] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,13,7,16] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,13,8,17] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,13,8,18] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,14,12,12] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,14,12,13] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,14,13,15] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,14,13,16] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,15,15,2] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,15,15,3] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,15,16,4] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,11,15,16,6] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,12,18,5,0] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,12,18,5,1] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,12,18,6,2] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,12,18,6,4] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,14,3,3,5] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,14,3,3,6] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,14,3,4,8] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,8,16,14,3,4,9] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,17,12,10] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,17,12,11] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,17,13,12] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,17,13,13] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,18,15,1] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,18,16,2] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,9,18,16,3] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,10,2,14,17,2,10] 1=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [1,8,10,7,14,1,18,16,3] ∧
    BreaksNineReflection [1,8,10,7,14,3,1,5,17] ∧
    BreaksNineReflection [1,8,10,7,14,3,1,7,0] ∧
    BreaksNineReflection [1,8,10,7,14,3,1,7,1] ∧
    BreaksNineReflection [1,8,10,8,16,11,13,7,15] ∧
    BreaksNineReflection [1,8,10,8,16,11,13,7,16] ∧
    BreaksNineReflection [1,8,10,8,16,11,13,8,17] ∧
    BreaksNineReflection [1,8,10,8,16,11,13,8,18] ∧
    BreaksNineReflection [1,8,10,8,16,11,14,12,12] ∧
    BreaksNineReflection [1,8,10,8,16,11,14,12,13] ∧
    BreaksNineReflection [1,8,10,8,16,11,14,13,15] ∧
    BreaksNineReflection [1,8,10,8,16,11,14,13,16] ∧
    BreaksNineReflection [1,8,10,8,16,11,15,15,2] ∧
    BreaksNineReflection [1,8,10,8,16,11,15,15,3] ∧
    BreaksNineReflection [1,8,10,8,16,11,15,16,4] ∧
    BreaksNineReflection [1,8,10,8,16,11,15,16,6] ∧
    BreaksNineReflection [1,8,10,8,16,12,18,5,0] ∧
    BreaksNineReflection [1,8,10,8,16,12,18,5,1] ∧
    BreaksNineReflection [1,8,10,8,16,12,18,6,2] ∧
    BreaksNineReflection [1,8,10,8,16,12,18,6,4] ∧
    BreaksNineReflection [1,8,10,8,16,14,3,3,5] ∧
    BreaksNineReflection [1,8,10,8,16,14,3,3,6] ∧
    BreaksNineReflection [1,8,10,8,16,14,3,4,8] ∧
    BreaksNineReflection [1,8,10,8,16,14,3,4,9] ∧
    BreaksNineReflection [1,8,11,10,2,9,17,12,10] ∧
    BreaksNineReflection [1,8,11,10,2,9,17,12,11] ∧
    BreaksNineReflection [1,8,11,10,2,9,17,13,12] ∧
    BreaksNineReflection [1,8,11,10,2,9,17,13,13] ∧
    BreaksNineReflection [1,8,11,10,2,9,18,15,1] ∧
    BreaksNineReflection [1,8,11,10,2,9,18,16,2] ∧
    BreaksNineReflection [1,8,11,10,2,9,18,16,3] ∧
    BreaksNineReflection [1,8,11,10,2,14,17,2,10] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk02
