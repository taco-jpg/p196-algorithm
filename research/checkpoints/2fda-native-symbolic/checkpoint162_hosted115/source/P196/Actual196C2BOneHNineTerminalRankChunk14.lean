import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 448 through 479; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk14
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [5,18,17,2,8,0,5,13,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,2,8,0,5,18,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,2,8,0,5,18,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,2,8,4,15,13,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,2,8,4,15,13,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,2,8,4,15,17,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,2,8,4,15,17,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,10,13,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,10,13,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,10,17,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,10,17,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,15,3,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,15,3,7] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,15,7,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,13,9,15,7,17] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,4,5,13,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,4,5,13,16] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,4,5,18,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,4,5,18,6] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,9,5,3,12] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,9,5,3,17] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,9,5,8,2] 1=true ∧
    checkRow table prefixPredecessors [5,18,17,6,18,9,5,8,7] 1=true ∧
    checkRow table prefixPredecessors [9,13,9,1,4,5,9,12,6] 8=true ∧
    checkRow table prefixPredecessors [9,13,9,1,4,5,9,12,15] 8=true ∧
    checkRow table prefixPredecessors [9,13,9,1,13,5,9,12,6] 4=true ∧
    checkRow table prefixPredecessors [9,13,9,1,13,5,9,12,15] 11=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,6,4] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,6,5] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,6,13] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,6,14] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,15,4] 4=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [5,18,17,2,8,0,5,13,16] ∧
    BreaksNineReflection [5,18,17,2,8,0,5,18,2] ∧
    BreaksNineReflection [5,18,17,2,8,0,5,18,6] ∧
    BreaksNineReflection [5,18,17,2,8,4,15,13,2] ∧
    BreaksNineReflection [5,18,17,2,8,4,15,13,6] ∧
    BreaksNineReflection [5,18,17,2,8,4,15,17,12] ∧
    BreaksNineReflection [5,18,17,2,8,4,15,17,16] ∧
    BreaksNineReflection [5,18,17,6,13,9,10,13,2] ∧
    BreaksNineReflection [5,18,17,6,13,9,10,13,6] ∧
    BreaksNineReflection [5,18,17,6,13,9,10,17,12] ∧
    BreaksNineReflection [5,18,17,6,13,9,10,17,16] ∧
    BreaksNineReflection [5,18,17,6,13,9,15,3,2] ∧
    BreaksNineReflection [5,18,17,6,13,9,15,3,7] ∧
    BreaksNineReflection [5,18,17,6,13,9,15,7,12] ∧
    BreaksNineReflection [5,18,17,6,13,9,15,7,17] ∧
    BreaksNineReflection [5,18,17,6,18,4,5,13,12] ∧
    BreaksNineReflection [5,18,17,6,18,4,5,13,16] ∧
    BreaksNineReflection [5,18,17,6,18,4,5,18,2] ∧
    BreaksNineReflection [5,18,17,6,18,4,5,18,6] ∧
    BreaksNineReflection [5,18,17,6,18,9,5,3,12] ∧
    BreaksNineReflection [5,18,17,6,18,9,5,3,17] ∧
    BreaksNineReflection [5,18,17,6,18,9,5,8,2] ∧
    BreaksNineReflection [5,18,17,6,18,9,5,8,7] ∧
    BreaksNineReflection [9,13,9,1,4,5,9,12,6] ∧
    BreaksNineReflection [9,13,9,1,4,5,9,12,15] ∧
    BreaksNineReflection [9,13,9,1,13,5,9,12,6] ∧
    BreaksNineReflection [9,13,9,1,13,5,9,12,15] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,6,4] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,6,5] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,6,13] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,6,14] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,15,4] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk14
