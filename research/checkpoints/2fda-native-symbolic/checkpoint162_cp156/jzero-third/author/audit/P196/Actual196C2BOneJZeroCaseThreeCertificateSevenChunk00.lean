import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk00

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [1,14,14,10,13,11,18] ∧
    SevenAncestorDead [1,14,14,10,13,13,1] ∧
    SevenAncestorDead [1,14,14,9,11,2,1] ∧
    SevenAncestorDead [1,14,14,9,11,2,2] ∧
    SevenAncestorDead [1,14,14,9,11,3,4] ∧
    SevenAncestorDead [1,14,15,13,2,4,18] ∧
    SevenAncestorDead [1,14,15,13,2,7,8] ∧
    SevenAncestorDead [1,14,15,13,2,7,9] ∧
    SevenAncestorDead [1,14,15,13,3,11,1] ∧
    SevenAncestorDead [1,14,15,13,3,12,6] ∧
    SevenAncestorDead [1,17,4,5,0,5,0] ∧
    SevenAncestorDead [1,17,4,5,0,5,2] ∧
    SevenAncestorDead [1,17,4,5,0,5,4] ∧
    SevenAncestorDead [1,17,4,5,1,7,10] ∧
    SevenAncestorDead [1,17,4,5,1,7,11] ∧
    SevenAncestorDead [1,17,4,5,1,7,12] ∧
    SevenAncestorDead [1,17,4,5,1,7,14] ∧
    SevenAncestorDead [1,17,4,5,1,7,9] ∧
    SevenAncestorDead [1,17,4,5,1,8,14] ∧
    SevenAncestorDead [1,17,4,6,3,14,18] ∧
    SevenAncestorDead [1,17,4,6,3,17,7] ∧
    SevenAncestorDead [1,17,4,6,3,17,8] ∧
    SevenAncestorDead [1,17,4,6,3,18,11] ∧
    SevenAncestorDead [1,17,4,6,3,9,18] ∧
    SevenAncestorDead [1,17,5,8,12,11,18] ∧
    SevenAncestorDead [1,17,5,8,13,14,6] ∧
    SevenAncestorDead [1,17,5,8,13,15,11] ∧
    SevenAncestorDead [1,17,5,8,13,15,14] ∧
    SevenAncestorDead [1,17,5,8,13,16,16] ∧
    SevenAncestorDead [1,17,9,4,10,4,10] ∧
    SevenAncestorDead [1,17,9,4,10,4,12] ∧
    SevenAncestorDead [1,17,9,4,10,4,14] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk00_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk00_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk00_rows_dead
