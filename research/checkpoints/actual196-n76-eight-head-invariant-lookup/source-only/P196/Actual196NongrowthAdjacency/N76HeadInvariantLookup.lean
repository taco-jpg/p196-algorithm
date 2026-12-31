import P196.Agent124ForwardInvariant.A124W3Tree

/-! Exact response to Issue506/8248732618: the eight requested three-prefixes
are all retained by the already accepted4194-key forward invariant.
This does not assert actual orbit membership or the N76 template-entry premise. -/
namespace P196.Actual196NongrowthAdjacency.N76HeadInvariantLookup
open Agent124.CodeCert
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem eight_phase_heads_present :
    lookupC Agent124.FwdW3.fset (wordCode [17,5,0])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,13,5])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,6,11])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,14,8])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,8,17])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,16,16])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,13,14])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,12,9])=some 0 := by
  decide

#print axioms eight_phase_heads_present
end P196.Actual196NongrowthAdjacency.N76HeadInvariantLookup
