import P196.Actual196C2BOneHNineTerminalRankTable

/-! Saved rank rows 608 through 639; no inverse generator is used.
Each ordinary kernel decision checks the complete original predecessor list.
The reflection proof covers the minimum-width-nine boundary for every row. -/
namespace Actual196C2BOneHNineTerminalRankChunk19
open SevenColumn SevenColumn.Certificate C2NineAncestorCertificate Actual196C2BOneHNineTerminalRankTable
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem checked_rows :
    checkRow table prefixPredecessors [11,17,6,5,16,9,11,7,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,5,16,9,11,16,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,5,16,9,11,16,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,2,7,5] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,2,7,14] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,2,16,5] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,2,16,14] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,11,7,5] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,11,7,14] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,11,16,5] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,7,0,11,16,14] 1=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,2,7,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,2,7,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,2,16,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,2,16,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,11,7,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,11,7,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,11,16,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,0,11,16,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,9,11,7,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,9,11,7,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,9,11,16,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,6,14,16,9,11,16,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,2,7,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,2,7,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,2,16,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,2,16,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,11,7,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,11,7,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,11,16,5] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,7,0,11,16,14] 2=true ∧
    checkRow table prefixPredecessors [11,17,15,5,16,0,2,7,5] 2=true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reflected_rows :
    BreaksNineReflection [11,17,6,5,16,9,11,7,14] ∧
    BreaksNineReflection [11,17,6,5,16,9,11,16,5] ∧
    BreaksNineReflection [11,17,6,5,16,9,11,16,14] ∧
    BreaksNineReflection [11,17,6,14,7,0,2,7,5] ∧
    BreaksNineReflection [11,17,6,14,7,0,2,7,14] ∧
    BreaksNineReflection [11,17,6,14,7,0,2,16,5] ∧
    BreaksNineReflection [11,17,6,14,7,0,2,16,14] ∧
    BreaksNineReflection [11,17,6,14,7,0,11,7,5] ∧
    BreaksNineReflection [11,17,6,14,7,0,11,7,14] ∧
    BreaksNineReflection [11,17,6,14,7,0,11,16,5] ∧
    BreaksNineReflection [11,17,6,14,7,0,11,16,14] ∧
    BreaksNineReflection [11,17,6,14,16,0,2,7,5] ∧
    BreaksNineReflection [11,17,6,14,16,0,2,7,14] ∧
    BreaksNineReflection [11,17,6,14,16,0,2,16,5] ∧
    BreaksNineReflection [11,17,6,14,16,0,2,16,14] ∧
    BreaksNineReflection [11,17,6,14,16,0,11,7,5] ∧
    BreaksNineReflection [11,17,6,14,16,0,11,7,14] ∧
    BreaksNineReflection [11,17,6,14,16,0,11,16,5] ∧
    BreaksNineReflection [11,17,6,14,16,0,11,16,14] ∧
    BreaksNineReflection [11,17,6,14,16,9,11,7,5] ∧
    BreaksNineReflection [11,17,6,14,16,9,11,7,14] ∧
    BreaksNineReflection [11,17,6,14,16,9,11,16,5] ∧
    BreaksNineReflection [11,17,6,14,16,9,11,16,14] ∧
    BreaksNineReflection [11,17,15,5,7,0,2,7,5] ∧
    BreaksNineReflection [11,17,15,5,7,0,2,7,14] ∧
    BreaksNineReflection [11,17,15,5,7,0,2,16,5] ∧
    BreaksNineReflection [11,17,15,5,7,0,2,16,14] ∧
    BreaksNineReflection [11,17,15,5,7,0,11,7,5] ∧
    BreaksNineReflection [11,17,15,5,7,0,11,7,14] ∧
    BreaksNineReflection [11,17,15,5,7,0,11,16,5] ∧
    BreaksNineReflection [11,17,15,5,7,0,11,16,14] ∧
    BreaksNineReflection [11,17,15,5,16,0,2,7,5] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    unfold BreaksNineReflection <;> decide +kernel

#print axioms checked_rows
#print axioms reflected_rows
end Actual196C2BOneHNineTerminalRankChunk19
