import P196.Direct196Overflow.BRoot197ExistingPrefixLookups
open SevenColumn.Certificate Agent124.CodeCert
set_option autoImplicit false

example :
    lookupC Agent124.FwdW3.fset (wordCode [17,5,0])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,13,5])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,6,11])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,14,8])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,8,17])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,16,16])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [17,13,14])=some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [8,12,9])=some 0 :=
  Direct196Overflow.BRoot197ExistingPrefixLookups.root197_requested_present

#print axioms Direct196Overflow.BRoot197ExistingPrefixLookups.root197_requested_present
