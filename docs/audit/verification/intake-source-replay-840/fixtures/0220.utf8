import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 32 through 63; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk01
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [1,5,7,7,0,18,11,17,12] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,18,11,17,13] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,18,11,18,14] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,18,11,18,15] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,18,12,0,12] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,18,12,1,17] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,1,0,2,17,1] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,1,0,2,17,2] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,1,0,2,17,4] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,1,0,2,17,9] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,1,1,5,7,0] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,12,7,9,11,9,15] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,12,7,10,16,7,0] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,12,7,10,16,7,2] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,12,7,10,16,7,4] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,12,7,12,1,5,5] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,13,10,0,14,7,3] 1=true ∧
    checkRow table prefixPredecessors [1,5,8,14,17,7,16,9,10] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,2,5,10,18,16,17] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,3,8,0,16,17,0] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,3,8,0,16,17,1] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,3,8,0,16,17,4] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,3,8,0,16,17,9] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,3,8,2,1,15,5] 1=true ∧
    checkRow table prefixPredecessors [1,6,10,3,8,4,11,9,15] 1=true ∧
    checkRow table prefixPredecessors [1,6,11,4,15,6,14,2,3] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,1,17,12,10] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,1,17,12,11] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,1,17,13,12] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,1,17,13,13] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,1,18,15,1] 1=true ∧
    checkRow table prefixPredecessors [1,8,10,7,14,1,18,16,2] 1=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [1,5,7,7,0,18,11,17,12] ∧
    BreaksNineReflection [1,5,7,7,0,18,11,17,13] ∧
    BreaksNineReflection [1,5,7,7,0,18,11,18,14] ∧
    BreaksNineReflection [1,5,7,7,0,18,11,18,15] ∧
    BreaksNineReflection [1,5,7,7,0,18,12,0,12] ∧
    BreaksNineReflection [1,5,7,7,0,18,12,1,17] ∧
    BreaksNineReflection [1,5,7,7,1,0,2,17,1] ∧
    BreaksNineReflection [1,5,7,7,1,0,2,17,2] ∧
    BreaksNineReflection [1,5,7,7,1,0,2,17,4] ∧
    BreaksNineReflection [1,5,7,7,1,0,2,17,9] ∧
    BreaksNineReflection [1,5,7,7,1,1,5,7,0] ∧
    BreaksNineReflection [1,5,7,12,7,9,11,9,15] ∧
    BreaksNineReflection [1,5,7,12,7,10,16,7,0] ∧
    BreaksNineReflection [1,5,7,12,7,10,16,7,2] ∧
    BreaksNineReflection [1,5,7,12,7,10,16,7,4] ∧
    BreaksNineReflection [1,5,7,12,7,12,1,5,5] ∧
    BreaksNineReflection [1,5,7,13,10,0,14,7,3] ∧
    BreaksNineReflection [1,5,8,14,17,7,16,9,10] ∧
    BreaksNineReflection [1,6,10,2,5,10,18,16,17] ∧
    BreaksNineReflection [1,6,10,3,8,0,16,17,0] ∧
    BreaksNineReflection [1,6,10,3,8,0,16,17,1] ∧
    BreaksNineReflection [1,6,10,3,8,0,16,17,4] ∧
    BreaksNineReflection [1,6,10,3,8,0,16,17,9] ∧
    BreaksNineReflection [1,6,10,3,8,2,1,15,5] ∧
    BreaksNineReflection [1,6,10,3,8,4,11,9,15] ∧
    BreaksNineReflection [1,6,11,4,15,6,14,2,3] ∧
    BreaksNineReflection [1,8,10,7,14,1,17,12,10] ∧
    BreaksNineReflection [1,8,10,7,14,1,17,12,11] ∧
    BreaksNineReflection [1,8,10,7,14,1,17,13,12] ∧
    BreaksNineReflection [1,8,10,7,14,1,17,13,13] ∧
    BreaksNineReflection [1,8,10,7,14,1,18,15,1] ∧
    BreaksNineReflection [1,8,10,7,14,1,18,16,2] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk01
