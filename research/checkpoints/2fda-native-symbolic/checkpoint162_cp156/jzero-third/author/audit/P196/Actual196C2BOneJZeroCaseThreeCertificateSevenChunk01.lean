import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk01

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [1,17,9,4,10,4,9] ∧
    SevenAncestorDead [1,17,9,4,11,7,0] ∧
    SevenAncestorDead [1,17,9,4,11,7,1] ∧
    SevenAncestorDead [1,17,9,4,11,7,2] ∧
    SevenAncestorDead [1,17,9,4,11,7,4] ∧
    SevenAncestorDead [1,17,9,4,11,8,4] ∧
    SevenAncestorDead [1,17,9,5,13,14,8] ∧
    SevenAncestorDead [1,17,9,5,13,16,17] ∧
    SevenAncestorDead [1,17,9,5,13,16,18] ∧
    SevenAncestorDead [1,17,9,5,13,18,1] ∧
    SevenAncestorDead [1,8,10,15,3,4,14] ∧
    SevenAncestorDead [1,8,10,15,3,4,16] ∧
    SevenAncestorDead [1,8,10,15,3,4,17] ∧
    SevenAncestorDead [1,8,10,15,3,4,9] ∧
    SevenAncestorDead [1,8,10,15,3,6,0] ∧
    SevenAncestorDead [1,8,10,15,3,6,1] ∧
    SevenAncestorDead [1,8,10,15,3,7,5] ∧
    SevenAncestorDead [1,8,10,15,3,7,6] ∧
    SevenAncestorDead [1,8,10,15,3,7,7] ∧
    SevenAncestorDead [1,8,12,0,1,11,1] ∧
    SevenAncestorDead [1,8,12,0,1,11,3] ∧
    SevenAncestorDead [1,8,12,0,1,11,4] ∧
    SevenAncestorDead [1,8,12,0,1,11,9] ∧
    SevenAncestorDead [1,8,14,9,16,0,4] ∧
    SevenAncestorDead [1,8,14,9,16,0,7] ∧
    SevenAncestorDead [1,8,14,9,16,0,8] ∧
    SevenAncestorDead [1,8,14,9,16,0,9] ∧
    SevenAncestorDead [1,8,9,10,6,0,14] ∧
    SevenAncestorDead [1,8,9,10,6,0,17] ∧
    SevenAncestorDead [1,8,9,10,6,0,18] ∧
    SevenAncestorDead [1,8,9,10,6,0,9] ∧
    SevenAncestorDead [1,9,15,0,14,1,18] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk01_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk01_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk01_rows_dead
