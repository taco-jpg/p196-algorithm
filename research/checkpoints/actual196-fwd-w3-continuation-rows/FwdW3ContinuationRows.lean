import P196.Agent124ForwardInvariant.A124W3Tree

/-! Exact original finite-tree lookups requested by the597 continuation.
These statements make no actual-orbit occurrence or all-time exclusion claim. -/
namespace P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows
open SevenColumn SevenColumn.Certificate Agent124.CodeCert
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem surviving_rows :
    (lookupC Agent124.FwdW3.fset (wordCode [5,8,5])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [5,9,7])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [1,8,9])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [10,7,11])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [10,16,11])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [9,17,3])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [9,17,12])).isSome=true := by decide

theorem five_three_fifteen_absent :
    lookupC Agent124.FwdW3.fset (wordCode [5,3,15])=none := by decide

end P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows

#print axioms P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows.surviving_rows
#print axioms P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows.five_three_fifteen_absent
