import P196.Actual196C2BOneJZeroCaseThreeCertificateSixChunk01

open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [14,18,9,11,9,0] ∧
    SixAncestorDead [5,14,9,2,1,10] ∧
    SixAncestorDead [11,8,9,5,3,0] ∧
    SixAncestorDead [1,8,12,0,1,10] ∧
    SixAncestorDead [2,17,4,1,3,0] ∧
    SixAncestorDead [5,14,9,2,6,0] ∧
    SixAncestorDead [11,8,9,5,12,0] ∧
    SixAncestorDead [11,8,18,5,3,0] ∧
    SixAncestorDead [1,8,11,17,13,1] ∧
    SixAncestorDead [2,17,3,16,7,4] ∧
    SixAncestorDead [5,14,8,12,15,9] ∧
    SixAncestorDead [11,8,18,5,12,0] ∧
    SixAncestorDead [1,8,11,17,13,3] ∧
    SixAncestorDead [2,17,3,16,7,7] ∧
    SixAncestorDead [5,14,8,12,15,14] ∧
    SixAncestorDead [11,8,18,5,12,9] ∧
    SixAncestorDead [5,14,8,17,1,0] ∧
    SixAncestorDead [11,8,18,14,3,0] ∧
    SixAncestorDead [1,8,11,18,15,11] ∧
    SixAncestorDead [2,17,3,18,12,4] ∧
    SixAncestorDead [5,14,8,17,5,10] ∧
    SixAncestorDead [11,8,18,14,12,0] ∧
    SixAncestorDead [1,8,11,18,15,14] ∧
    SixAncestorDead [2,17,3,18,12,9] ∧
    SixAncestorDead [5,14,8,17,5,9] ∧
    SixAncestorDead [1,8,11,18,15,12] ∧
    SixAncestorDead [2,17,3,18,12,6] ∧
    SixAncestorDead [5,14,8,17,5,14] ∧
    SixAncestorDead [11,8,18,14,12,9] ∧
    SixAncestorDead [5,18,18,12,1,0] ∧
    SixAncestorDead [11,17,18,5,3,0] ∧
    SixAncestorDead [5,18,18,12,5,10] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.six_chunk01_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.six_chunk01_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.six_chunk01_rows_dead
