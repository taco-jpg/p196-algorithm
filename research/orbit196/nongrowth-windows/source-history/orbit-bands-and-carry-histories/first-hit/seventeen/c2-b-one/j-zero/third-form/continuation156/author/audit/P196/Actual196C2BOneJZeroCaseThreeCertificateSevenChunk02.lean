import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk02

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [1,9,15,0,14,3,2] ∧
    SevenAncestorDead [1,9,16,3,2,14,18] ∧
    SevenAncestorDead [1,9,16,3,2,17,7] ∧
    SevenAncestorDead [1,9,16,3,2,17,8] ∧
    SevenAncestorDead [1,9,16,3,2,9,18] ∧
    SevenAncestorDead [1,9,16,3,4,1,2] ∧
    SevenAncestorDead [1,9,16,3,4,2,7] ∧
    SevenAncestorDead [14,18,0,11,4,0,18] ∧
    SevenAncestorDead [14,18,0,11,4,0,9] ∧
    SevenAncestorDead [14,18,9,11,13,0,18] ∧
    SevenAncestorDead [14,18,9,11,13,0,9] ∧
    SevenAncestorDead [3,9,10,0,1,0,2] ∧
    SevenAncestorDead [3,9,10,0,1,0,4] ∧
    SevenAncestorDead [2,17,1,11,7,12,1] ∧
    SevenAncestorDead [2,17,1,11,7,12,2] ∧
    SevenAncestorDead [2,17,1,11,7,12,3] ∧
    SevenAncestorDead [2,17,1,11,7,14,11] ∧
    SevenAncestorDead [2,17,1,11,7,14,12] ∧
    SevenAncestorDead [2,17,1,11,7,14,13] ∧
    SevenAncestorDead [2,17,1,11,7,14,14] ∧
    SevenAncestorDead [2,17,1,11,7,9,12] ∧
    SevenAncestorDead [2,17,1,11,7,9,13] ∧
    SevenAncestorDead [2,17,1,11,7,9,14] ∧
    SevenAncestorDead [2,17,1,11,7,9,9] ∧
    SevenAncestorDead [2,17,4,1,3,2,4] ∧
    SevenAncestorDead [2,17,4,1,3,2,7] ∧
    SevenAncestorDead [2,17,4,1,3,2,8] ∧
    SevenAncestorDead [2,17,4,1,3,2,9] ∧
    SevenAncestorDead [2,17,9,0,13,1,14] ∧
    SevenAncestorDead [2,17,9,0,13,1,17] ∧
    SevenAncestorDead [2,17,9,0,13,1,18] ∧
    SevenAncestorDead [2,17,9,0,13,1,9] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk02_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk02_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk02_rows_dead
