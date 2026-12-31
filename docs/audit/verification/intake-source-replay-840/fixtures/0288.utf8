import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 0 through 31; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk00
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [1,4,3,10,0,0,12,8,10] 5=true ∧
    checkRow table prefixPredecessors [1,4,3,10,0,0,12,8,11] 5=true ∧
    checkRow table prefixPredecessors [1,4,3,10,0,0,13,13,7] 5=true ∧
    checkRow table prefixPredecessors [1,4,3,10,0,0,13,13,8] 5=true ∧
    checkRow table prefixPredecessors [1,4,3,10,1,3,3,11,7] 1=true ∧
    checkRow table prefixPredecessors [1,4,3,10,1,3,3,11,8] 8=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,0,7,15,7] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,0,7,15,8] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,0,7,16,9] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,0,7,16,10] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,0,7,16,11] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,0,7,18,6] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,1,17,13,18] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,1,18,16,6] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,1,18,16,7] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,3,1,4,16] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,5,16,3,1,7,5] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,9,17,14,17] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,9,17,14,18] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,9,17,16,0] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,9,17,16,1] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,9,17,17,16] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,14,17,4,17] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,14,17,4,18] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,14,17,6,0] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,14,17,6,1] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,14,17,7,16] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,17,7,0,8] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,17,7,0,9] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,17,7,1,10] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,17,7,1,11] 1=true ∧
    checkRow table prefixPredecessors [1,5,7,7,0,17,7,3,7] 1=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [1,4,3,10,0,0,12,8,10] ∧
    BreaksNineReflection [1,4,3,10,0,0,12,8,11] ∧
    BreaksNineReflection [1,4,3,10,0,0,13,13,7] ∧
    BreaksNineReflection [1,4,3,10,0,0,13,13,8] ∧
    BreaksNineReflection [1,4,3,10,1,3,3,11,7] ∧
    BreaksNineReflection [1,4,3,10,1,3,3,11,8] ∧
    BreaksNineReflection [1,5,7,5,16,0,7,15,7] ∧
    BreaksNineReflection [1,5,7,5,16,0,7,15,8] ∧
    BreaksNineReflection [1,5,7,5,16,0,7,16,9] ∧
    BreaksNineReflection [1,5,7,5,16,0,7,16,10] ∧
    BreaksNineReflection [1,5,7,5,16,0,7,16,11] ∧
    BreaksNineReflection [1,5,7,5,16,0,7,18,6] ∧
    BreaksNineReflection [1,5,7,5,16,1,17,13,18] ∧
    BreaksNineReflection [1,5,7,5,16,1,18,16,6] ∧
    BreaksNineReflection [1,5,7,5,16,1,18,16,7] ∧
    BreaksNineReflection [1,5,7,5,16,3,1,4,16] ∧
    BreaksNineReflection [1,5,7,5,16,3,1,7,5] ∧
    BreaksNineReflection [1,5,7,7,0,9,17,14,17] ∧
    BreaksNineReflection [1,5,7,7,0,9,17,14,18] ∧
    BreaksNineReflection [1,5,7,7,0,9,17,16,0] ∧
    BreaksNineReflection [1,5,7,7,0,9,17,16,1] ∧
    BreaksNineReflection [1,5,7,7,0,9,17,17,16] ∧
    BreaksNineReflection [1,5,7,7,0,14,17,4,17] ∧
    BreaksNineReflection [1,5,7,7,0,14,17,4,18] ∧
    BreaksNineReflection [1,5,7,7,0,14,17,6,0] ∧
    BreaksNineReflection [1,5,7,7,0,14,17,6,1] ∧
    BreaksNineReflection [1,5,7,7,0,14,17,7,16] ∧
    BreaksNineReflection [1,5,7,7,0,17,7,0,8] ∧
    BreaksNineReflection [1,5,7,7,0,17,7,0,9] ∧
    BreaksNineReflection [1,5,7,7,0,17,7,1,10] ∧
    BreaksNineReflection [1,5,7,7,0,17,7,1,11] ∧
    BreaksNineReflection [1,5,7,7,0,17,7,3,7] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk00
