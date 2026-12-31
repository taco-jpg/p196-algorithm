import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 160 through 191; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk05
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [2,10,14,14,1,17,4,16,5] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,17,4,16,7] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,17,4,18,10] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,17,4,18,12] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,17,5,2,4] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,1,17,5,4,14] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,2,0,5,14,4] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,2,0,5,14,6] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,2,0,5,14,9] 2=true ∧
    checkRow table prefixPredecessors [2,10,14,14,2,2,10,14,1] 2=true ∧
    checkRow table prefixPredecessors [2,10,15,4,16,1,13,15,1] 2=true ∧
    checkRow table prefixPredecessors [2,10,15,4,16,1,13,15,4] 2=true ∧
    checkRow table prefixPredecessors [2,10,15,4,16,1,13,15,9] 2=true ∧
    checkRow table prefixPredecessors [2,10,15,4,16,4,3,10,11] 2=true ∧
    checkRow table prefixPredecessors [2,10,15,4,16,9,3,0,12] 2=true ∧
    checkRow table prefixPredecessors [2,10,15,7,1,2,8,15,6] 2=true ∧
    checkRow table prefixPredecessors [2,10,17,9,15,16,13,0,2] 2=true ∧
    checkRow table prefixPredecessors [2,10,17,12,0,9,18,14,16] 1=true ∧
    checkRow table prefixPredecessors [2,10,17,12,0,14,18,4,17] 1=true ∧
    checkRow table prefixPredecessors [2,10,17,12,0,17,8,0,4] 1=true ∧
    checkRow table prefixPredecessors [2,10,17,12,0,17,8,0,7] 1=true ∧
    checkRow table prefixPredecessors [2,13,0,5,11,1,18,14,16] 2=true ∧
    checkRow table prefixPredecessors [2,13,0,7,16,1,13,15,1] 2=true ∧
    checkRow table prefixPredecessors [2,13,0,7,16,1,13,15,4] 2=true ∧
    checkRow table prefixPredecessors [2,13,0,7,16,1,13,15,9] 2=true ∧
    checkRow table prefixPredecessors [2,13,0,7,16,4,3,10,11] 2=true ∧
    checkRow table prefixPredecessors [2,13,0,7,16,9,3,0,12] 2=true ∧
    checkRow table prefixPredecessors [2,13,2,10,10,14,8,5,7] 2=true ∧
    checkRow table prefixPredecessors [2,13,2,12,15,16,13,0,2] 1=true ∧
    checkRow table prefixPredecessors [2,17,0,16,8,4,15,6,1] 2=true ∧
    checkRow table prefixPredecessors [2,17,0,16,8,4,15,6,3] 2=true ∧
    checkRow table prefixPredecessors [2,17,0,16,8,4,15,8,6] 2=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [2,10,14,14,1,17,4,16,5] ∧
    BreaksNineReflection [2,10,14,14,1,17,4,16,7] ∧
    BreaksNineReflection [2,10,14,14,1,17,4,18,10] ∧
    BreaksNineReflection [2,10,14,14,1,17,4,18,12] ∧
    BreaksNineReflection [2,10,14,14,1,17,5,2,4] ∧
    BreaksNineReflection [2,10,14,14,1,17,5,4,14] ∧
    BreaksNineReflection [2,10,14,14,2,0,5,14,4] ∧
    BreaksNineReflection [2,10,14,14,2,0,5,14,6] ∧
    BreaksNineReflection [2,10,14,14,2,0,5,14,9] ∧
    BreaksNineReflection [2,10,14,14,2,2,10,14,1] ∧
    BreaksNineReflection [2,10,15,4,16,1,13,15,1] ∧
    BreaksNineReflection [2,10,15,4,16,1,13,15,4] ∧
    BreaksNineReflection [2,10,15,4,16,1,13,15,9] ∧
    BreaksNineReflection [2,10,15,4,16,4,3,10,11] ∧
    BreaksNineReflection [2,10,15,4,16,9,3,0,12] ∧
    BreaksNineReflection [2,10,15,7,1,2,8,15,6] ∧
    BreaksNineReflection [2,10,17,9,15,16,13,0,2] ∧
    BreaksNineReflection [2,10,17,12,0,9,18,14,16] ∧
    BreaksNineReflection [2,10,17,12,0,14,18,4,17] ∧
    BreaksNineReflection [2,10,17,12,0,17,8,0,4] ∧
    BreaksNineReflection [2,10,17,12,0,17,8,0,7] ∧
    BreaksNineReflection [2,13,0,5,11,1,18,14,16] ∧
    BreaksNineReflection [2,13,0,7,16,1,13,15,1] ∧
    BreaksNineReflection [2,13,0,7,16,1,13,15,4] ∧
    BreaksNineReflection [2,13,0,7,16,1,13,15,9] ∧
    BreaksNineReflection [2,13,0,7,16,4,3,10,11] ∧
    BreaksNineReflection [2,13,0,7,16,9,3,0,12] ∧
    BreaksNineReflection [2,13,2,10,10,14,8,5,7] ∧
    BreaksNineReflection [2,13,2,12,15,16,13,0,2] ∧
    BreaksNineReflection [2,17,0,16,8,4,15,6,1] ∧
    BreaksNineReflection [2,17,0,16,8,4,15,6,3] ∧
    BreaksNineReflection [2,17,0,16,8,4,15,8,6] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk05
