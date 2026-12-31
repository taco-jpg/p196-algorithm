import P196.Actual196NongrowthAdjacency.N76HeadInvariantLookup
open Agent124.CodeCert
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

#print axioms P196.Actual196NongrowthAdjacency.N76HeadInvariantLookup.eight_phase_heads_present
example :
    lookupC Agent124.FwdW3.fset (wordCode [17,5,0])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,13,5])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,6,11])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,14,8])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,8,17])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,16,16])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,13,14])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,12,9])=some 0 := by
  exact P196.Actual196NongrowthAdjacency.N76HeadInvariantLookup.eight_phase_heads_present
