import P196.Actual196C2BOneJZeroCaseThreeCertificateSixChunk02

open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [11,17,18,5,12,0] ∧
    SixAncestorDead [5,18,18,12,5,9] ∧
    SixAncestorDead [5,18,18,12,5,14] ∧
    SixAncestorDead [11,17,18,5,12,9] ∧
    SixAncestorDead [11,17,18,14,3,0] ∧
    SixAncestorDead [5,18,18,16,15,9] ∧
    SixAncestorDead [11,17,18,14,12,0] ∧
    SixAncestorDead [5,18,18,16,15,14] ∧
    SixAncestorDead [11,17,18,14,12,9] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.six_chunk02_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.six_chunk02_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.six_chunk02_rows_dead
