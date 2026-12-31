import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 288 through 319; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk09
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [5,1,10,9,5,0,11,8,9] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,5,0,11,8,14] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,5,0,15,18,14] 1=true ∧
    checkRow table prefixPredecessors [5,1,10,9,5,5,1,9,4] 3=true ∧
    checkRow table prefixPredecessors [5,1,11,10,12,4,7,11,4] 3=true ∧
    checkRow table prefixPredecessors [5,1,11,10,12,4,7,11,9] 3=true ∧
    checkRow table prefixPredecessors [5,1,11,10,12,9,7,1,4] 3=true ∧
    checkRow table prefixPredecessors [5,1,11,15,2,4,17,10,14] 3=true ∧
    checkRow table prefixPredecessors [5,1,16,0,12,14,7,1,4] 3=true ∧
    checkRow table prefixPredecessors [5,1,16,5,2,9,17,10,14] 2=true ∧
    checkRow table prefixPredecessors [5,1,16,5,2,14,17,0,9] 2=true ∧
    checkRow table prefixPredecessors [5,1,16,5,2,14,17,0,14] 2=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,3,2] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,3,6] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,3,7] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,7,12] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,7,16] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,7,17] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,9,18] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,4,1,14,18] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,0,13,1] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,0,13,2] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,0,13,6] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,0,17,11] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,0,17,12] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,0,17,16] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,9,1,4,18] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,10,5,9,4] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,14,10,18,14] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,14,15,8,9] 1=true ∧
    checkRow table prefixPredecessors [5,6,0,4,15,14,15,8,14] 1=true ∧
    checkRow table prefixPredecessors [5,6,1,11,2,4,17,10,14] 3=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [5,1,10,9,5,0,11,8,9] ∧
    BreaksNineReflection [5,1,10,9,5,0,11,8,14] ∧
    BreaksNineReflection [5,1,10,9,5,0,15,18,14] ∧
    BreaksNineReflection [5,1,10,9,5,5,1,9,4] ∧
    BreaksNineReflection [5,1,11,10,12,4,7,11,4] ∧
    BreaksNineReflection [5,1,11,10,12,4,7,11,9] ∧
    BreaksNineReflection [5,1,11,10,12,9,7,1,4] ∧
    BreaksNineReflection [5,1,11,15,2,4,17,10,14] ∧
    BreaksNineReflection [5,1,16,0,12,14,7,1,4] ∧
    BreaksNineReflection [5,1,16,5,2,9,17,10,14] ∧
    BreaksNineReflection [5,1,16,5,2,14,17,0,9] ∧
    BreaksNineReflection [5,1,16,5,2,14,17,0,14] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,3,2] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,3,6] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,3,7] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,7,12] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,7,16] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,7,17] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,9,18] ∧
    BreaksNineReflection [5,6,0,4,15,4,1,14,18] ∧
    BreaksNineReflection [5,6,0,4,15,9,0,13,1] ∧
    BreaksNineReflection [5,6,0,4,15,9,0,13,2] ∧
    BreaksNineReflection [5,6,0,4,15,9,0,13,6] ∧
    BreaksNineReflection [5,6,0,4,15,9,0,17,11] ∧
    BreaksNineReflection [5,6,0,4,15,9,0,17,12] ∧
    BreaksNineReflection [5,6,0,4,15,9,0,17,16] ∧
    BreaksNineReflection [5,6,0,4,15,9,1,4,18] ∧
    BreaksNineReflection [5,6,0,4,15,10,5,9,4] ∧
    BreaksNineReflection [5,6,0,4,15,14,10,18,14] ∧
    BreaksNineReflection [5,6,0,4,15,14,15,8,9] ∧
    BreaksNineReflection [5,6,0,4,15,14,15,8,14] ∧
    BreaksNineReflection [5,6,1,11,2,4,17,10,14] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk09
