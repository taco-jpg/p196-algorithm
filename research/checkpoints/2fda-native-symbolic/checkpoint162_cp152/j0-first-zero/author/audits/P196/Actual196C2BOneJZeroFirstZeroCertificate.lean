import P196.Actual196C2BOneJZeroFirstZeroCertificate

open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (p : List Nat), p ∈ Actual196C2BOneJZeroFirstZeroCertificate.firstZeroForbiddenRoots → SixAncestorDead p :=
  Actual196C2BOneJZeroFirstZeroCertificate.first_zero_root_certificate

#check Actual196C2BOneJZeroFirstZeroCertificate.first_zero_root_certificate
#print axioms Actual196C2BOneJZeroFirstZeroCertificate.first_zero_root_certificate
