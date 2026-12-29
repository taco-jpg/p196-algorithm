import P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows

open SevenColumn SevenColumn.Certificate Agent124.CodeCert
set_option autoImplicit false
set_option Elab.async false

example :
    (lookupC Agent124.FwdW3.fset (wordCode [5,8,5])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [5,9,7])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [1,8,9])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [10,7,11])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [10,16,11])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [9,17,3])).isSome=true ∧
    (lookupC Agent124.FwdW3.fset (wordCode [9,17,12])).isSome=true := by
  exact P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows.surviving_rows

example :
    lookupC Agent124.FwdW3.fset (wordCode [5,3,15])=none := by
  exact P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows.five_three_fifteen_absent

#print axioms P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows.surviving_rows
#print axioms P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows.five_three_fifteen_absent
