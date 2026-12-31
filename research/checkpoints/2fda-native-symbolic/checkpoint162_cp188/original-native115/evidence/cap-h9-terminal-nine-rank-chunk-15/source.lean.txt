import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 480 through 511; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk15
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,15,5] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,15,13] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,2,15,14] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,3,9,17] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,10,9,3,9,18] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,11,1,2,18,9] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,11,1,11,18,9] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,11,10,2,18,9] 4=true ∧
    checkRow table prefixPredecessors [10,3,0,9,11,10,11,18,9] 7=true ∧
    checkRow table prefixPredecessors [10,3,3,2,5,9,15,2,9] 4=true ∧
    checkRow table prefixPredecessors [10,3,3,11,5,9,15,2,9] 12=true ∧
    checkRow table prefixPredecessors [10,3,12,2,5,9,15,2,9] 4=true ∧
    checkRow table prefixPredecessors [10,3,12,11,5,9,15,2,9] 3=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,6,4] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,6,5] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,6,13] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,6,14] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,15,4] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,15,5] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,15,13] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,2,15,14] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,3,9,17] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,10,9,3,9,18] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,11,1,2,18,9] 1=true ∧
    checkRow table prefixPredecessors [10,12,0,9,11,1,11,18,9] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,11,10,2,18,9] 2=true ∧
    checkRow table prefixPredecessors [10,12,0,9,11,10,11,18,9] 2=true ∧
    checkRow table prefixPredecessors [10,12,3,2,5,9,15,2,9] 4=true ∧
    checkRow table prefixPredecessors [10,12,3,11,5,9,15,2,9] 4=true ∧
    checkRow table prefixPredecessors [10,12,12,2,5,9,15,2,9] 4=true ∧
    checkRow table prefixPredecessors [10,12,12,11,5,9,15,2,9] 3=true ∧
    checkRow table prefixPredecessors [11,8,6,5,7,0,2,7,5] 1=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [10,3,0,9,10,9,2,15,5] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,15,13] ∧
    BreaksNineReflection [10,3,0,9,10,9,2,15,14] ∧
    BreaksNineReflection [10,3,0,9,10,9,3,9,17] ∧
    BreaksNineReflection [10,3,0,9,10,9,3,9,18] ∧
    BreaksNineReflection [10,3,0,9,11,1,2,18,9] ∧
    BreaksNineReflection [10,3,0,9,11,1,11,18,9] ∧
    BreaksNineReflection [10,3,0,9,11,10,2,18,9] ∧
    BreaksNineReflection [10,3,0,9,11,10,11,18,9] ∧
    BreaksNineReflection [10,3,3,2,5,9,15,2,9] ∧
    BreaksNineReflection [10,3,3,11,5,9,15,2,9] ∧
    BreaksNineReflection [10,3,12,2,5,9,15,2,9] ∧
    BreaksNineReflection [10,3,12,11,5,9,15,2,9] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,6,4] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,6,5] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,6,13] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,6,14] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,15,4] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,15,5] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,15,13] ∧
    BreaksNineReflection [10,12,0,9,10,9,2,15,14] ∧
    BreaksNineReflection [10,12,0,9,10,9,3,9,17] ∧
    BreaksNineReflection [10,12,0,9,10,9,3,9,18] ∧
    BreaksNineReflection [10,12,0,9,11,1,2,18,9] ∧
    BreaksNineReflection [10,12,0,9,11,1,11,18,9] ∧
    BreaksNineReflection [10,12,0,9,11,10,2,18,9] ∧
    BreaksNineReflection [10,12,0,9,11,10,11,18,9] ∧
    BreaksNineReflection [10,12,3,2,5,9,15,2,9] ∧
    BreaksNineReflection [10,12,3,11,5,9,15,2,9] ∧
    BreaksNineReflection [10,12,12,2,5,9,15,2,9] ∧
    BreaksNineReflection [10,12,12,11,5,9,15,2,9] ∧
    BreaksNineReflection [11,8,6,5,7,0,2,7,5] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk15
