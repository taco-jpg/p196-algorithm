import P196.Actual196C2BOneHFourteenPredecessorCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate
open Actual196C2BOneHFourteenPredecessorCertificate

set_option autoImplicit false

example : (∀ p, p ∈ rejectedRoots → SixAncestorDead p) ∧
    prefixPredecessors [10,4,7,7,9,14] =
      [[5,2,3,13,14,6],[9,14,2,5,4,9],[9,14,2,14,4,9],[9,14,11,5,4,9],[9,14,11,14,4,9]] :=
  Actual196C2BOneHFourteenPredecessorCertificate.fixed_lower_fourteen_certificate

#check Actual196C2BOneHFourteenPredecessorCertificate.fixed_lower_fourteen_certificate
#print axioms Actual196C2BOneHFourteenPredecessorCertificate.fixed_lower_fourteen_certificate

#check @Actual196C2BOneHFourteenPredecessorCertificate.fixed_lower_fourteen_certificate
