import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 128 through 159; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk04
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [1,8,11,11,6,10,18,8,12] 1=true ∧
    checkRow table prefixPredecessors [1,8,11,11,6,10,18,8,13] 1=true ∧
    checkRow table prefixPredecessors [2,8,7,0,1,1,4,18,0] 6=true ∧
    checkRow table prefixPredecessors [2,8,7,0,1,1,4,18,3] 6=true ∧
    checkRow table prefixPredecessors [2,8,7,0,1,1,7,7,16] 6=true ∧
    checkRow table prefixPredecessors [2,8,7,0,1,1,7,7,18] 6=true ∧
    checkRow table prefixPredecessors [2,8,7,0,3,6,7,2,16] 2=true ∧
    checkRow table prefixPredecessors [2,8,7,0,3,6,7,2,18] 9=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,10,15] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,10,17] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,10,18] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,13,0] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,13,2] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,13,3] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,1,15,16,13] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,4,15,8,17] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,4,17,13,14] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,4,17,13,16] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,7,2,9,12] 5=true ∧
    checkRow table prefixPredecessors [2,10,14,11,12,7,2,14,11] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,10,15] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,10,17] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,10,18] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,13,0] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,13,2] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,13,3] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,9,15,16,13] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,14,15,0,16] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,14,15,0,18] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,14,15,3,1] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,14,15,3,3] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,14,15,6,14] 2=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [1,8,11,11,6,10,18,8,12] ∧
    BreaksNineReflection [1,8,11,11,6,10,18,8,13] ∧
    BreaksNineReflection [2,8,7,0,1,1,4,18,0] ∧
    BreaksNineReflection [2,8,7,0,1,1,4,18,3] ∧
    BreaksNineReflection [2,8,7,0,1,1,7,7,16] ∧
    BreaksNineReflection [2,8,7,0,1,1,7,7,18] ∧
    BreaksNineReflection [2,8,7,0,3,6,7,2,16] ∧
    BreaksNineReflection [2,8,7,0,3,6,7,2,18] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,10,15] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,10,17] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,10,18] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,13,0] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,13,2] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,13,3] ∧
    BreaksNineReflection [2,10,14,11,12,1,15,16,13] ∧
    BreaksNineReflection [2,10,14,11,12,4,15,8,17] ∧
    BreaksNineReflection [2,10,14,11,12,4,17,13,14] ∧
    BreaksNineReflection [2,10,14,11,12,4,17,13,16] ∧
    BreaksNineReflection [2,10,14,11,12,7,2,9,12] ∧
    BreaksNineReflection [2,10,14,11,12,7,2,14,11] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,10,15] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,10,17] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,10,18] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,13,0] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,13,2] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,13,3] ∧
    BreaksNineReflection [2,10,14,14,1,9,15,16,13] ∧
    BreaksNineReflection [2,10,14,14,1,14,15,0,16] ∧
    BreaksNineReflection [2,10,14,14,1,14,15,0,18] ∧
    BreaksNineReflection [2,10,14,14,1,14,15,3,1] ∧
    BreaksNineReflection [2,10,14,14,1,14,15,3,3] ∧
    BreaksNineReflection [2,10,14,14,1,14,15,6,14] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk04
