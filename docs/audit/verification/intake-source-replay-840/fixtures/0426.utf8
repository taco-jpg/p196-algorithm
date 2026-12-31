import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 256 through 287; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk08
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [4,16,14,0,2,2,9,16,7] 7=true ∧
    checkRow table prefixPredecessors [4,16,14,0,2,2,14,15,12] 7=true ∧
    checkRow table prefixPredecessors [4,16,14,0,2,2,14,15,17] 7=true ∧
    checkRow table prefixPredecessors [4,16,14,0,6,12,14,5,13] 3=true ∧
    checkRow table prefixPredecessors [4,16,14,0,6,12,14,5,17] 10=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,2,12] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,2,16] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,2,17] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,7,2] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,7,6] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,7,7] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,4,11,14,8] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,10,10,18,14] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,10,15,8,9] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,10,15,8,14] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,4,5,15,5,9,4] 6=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,2,12] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,2,16] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,2,17] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,7,2] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,7,6] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,7,7] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,9,11,14,8] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,10,12,11] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,10,12,12] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,10,12,16] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,10,17,1] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,10,17,2] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,10,17,6] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,11,4,8] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,11,4,9] 3=true ∧
    checkRow table prefixPredecessors [5,1,10,9,4,14,11,9,8] 3=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [4,16,14,0,2,2,9,16,7] ∧
    BreaksNineReflection [4,16,14,0,2,2,14,15,12] ∧
    BreaksNineReflection [4,16,14,0,2,2,14,15,17] ∧
    BreaksNineReflection [4,16,14,0,6,12,14,5,13] ∧
    BreaksNineReflection [4,16,14,0,6,12,14,5,17] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,2,12] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,2,16] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,2,17] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,7,2] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,7,6] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,7,7] ∧
    BreaksNineReflection [5,1,10,4,5,4,11,14,8] ∧
    BreaksNineReflection [5,1,10,4,5,10,10,18,14] ∧
    BreaksNineReflection [5,1,10,4,5,10,15,8,9] ∧
    BreaksNineReflection [5,1,10,4,5,10,15,8,14] ∧
    BreaksNineReflection [5,1,10,4,5,15,5,9,4] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,2,12] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,2,16] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,2,17] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,7,2] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,7,6] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,7,7] ∧
    BreaksNineReflection [5,1,10,9,4,9,11,14,8] ∧
    BreaksNineReflection [5,1,10,9,4,14,10,12,11] ∧
    BreaksNineReflection [5,1,10,9,4,14,10,12,12] ∧
    BreaksNineReflection [5,1,10,9,4,14,10,12,16] ∧
    BreaksNineReflection [5,1,10,9,4,14,10,17,1] ∧
    BreaksNineReflection [5,1,10,9,4,14,10,17,2] ∧
    BreaksNineReflection [5,1,10,9,4,14,10,17,6] ∧
    BreaksNineReflection [5,1,10,9,4,14,11,4,8] ∧
    BreaksNineReflection [5,1,10,9,4,14,11,4,9] ∧
    BreaksNineReflection [5,1,10,9,4,14,11,9,8] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk08
