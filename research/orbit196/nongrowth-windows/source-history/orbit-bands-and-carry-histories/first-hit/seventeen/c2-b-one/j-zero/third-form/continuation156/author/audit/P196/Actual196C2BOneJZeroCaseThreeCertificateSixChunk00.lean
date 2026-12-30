import P196.Actual196C2BOneJZeroCaseThreeCertificateSixChunk00

open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [1,5,8,17,3,11] ∧
    SixAncestorDead [1,8,10,15,2,2] ∧
    SixAncestorDead [2,17,1,11,5,4] ∧
    SixAncestorDead [5,14,4,2,11,9] ∧
    SixAncestorDead [1,8,12,0,0,7] ∧
    SixAncestorDead [2,17,4,1,0,15] ∧
    SixAncestorDead [1,8,9,10,4,17] ∧
    SixAncestorDead [1,8,14,9,14,16] ∧
    SixAncestorDead [2,17,9,0,10,14] ∧
    SixAncestorDead [1,9,15,0,12,7] ∧
    SixAncestorDead [1,14,14,10,11,17] ∧
    SixAncestorDead [3,9,10,2,4,15] ∧
    SixAncestorDead [1,17,4,6,2,2] ∧
    SixAncestorDead [1,17,9,5,12,2] ∧
    SixAncestorDead [3,14,9,12,4,5] ∧
    SixAncestorDead [1,17,4,6,4,12] ∧
    SixAncestorDead [1,17,9,5,9,12] ∧
    SixAncestorDead [1,17,9,5,14,11] ∧
    SixAncestorDead [3,14,9,12,9,4] ∧
    SixAncestorDead [7,9,0,5,9,10] ∧
    SixAncestorDead [1,9,15,0,13,11] ∧
    SixAncestorDead [1,14,14,10,13,1] ∧
    SixAncestorDead [3,9,10,2,7,4] ∧
    SixAncestorDead [1,17,4,6,3,4] ∧
    SixAncestorDead [1,17,9,5,13,4] ∧
    SixAncestorDead [1,17,9,5,13,9] ∧
    SixAncestorDead [3,14,9,12,6,9] ∧
    SixAncestorDead [1,17,4,6,3,7] ∧
    SixAncestorDead [1,17,9,5,13,6] ∧
    SixAncestorDead [3,14,9,12,6,14] ∧
    SixAncestorDead [7,9,0,5,14,9] ∧
    SixAncestorDead [14,18,0,11,9,0] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.six_chunk00_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.six_chunk00_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.six_chunk00_rows_dead
