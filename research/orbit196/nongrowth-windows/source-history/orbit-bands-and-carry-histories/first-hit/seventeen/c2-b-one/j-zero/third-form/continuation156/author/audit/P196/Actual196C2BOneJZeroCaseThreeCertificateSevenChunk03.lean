import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk03

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [3,14,11,17,5,4,17] ∧
    SevenAncestorDead [3,14,11,17,7,12,4] ∧
    SevenAncestorDead [3,14,11,17,7,12,9] ∧
    SevenAncestorDead [3,14,11,17,7,14,13] ∧
    SevenAncestorDead [3,14,11,17,7,9,14] ∧
    SevenAncestorDead [3,14,9,10,0,10,1] ∧
    SevenAncestorDead [3,14,9,10,0,10,4] ∧
    SevenAncestorDead [3,14,9,10,0,10,9] ∧
    SevenAncestorDead [3,14,9,10,2,15,1] ∧
    SevenAncestorDead [3,14,9,10,2,15,3] ∧
    SevenAncestorDead [3,14,9,10,2,15,4] ∧
    SevenAncestorDead [3,14,9,10,2,15,9] ∧
    SevenAncestorDead [3,14,9,10,2,17,8] ∧
    SevenAncestorDead [3,14,9,12,7,14,16] ∧
    SevenAncestorDead [3,14,9,12,7,14,18] ∧
    SevenAncestorDead [3,14,9,12,7,17,3] ∧
    SevenAncestorDead [3,14,9,12,7,9,17] ∧
    SevenAncestorDead [3,9,10,0,3,5,2] ∧
    SevenAncestorDead [3,9,10,0,3,5,4] ∧
    SevenAncestorDead [3,9,10,0,3,7,9] ∧
    SevenAncestorDead [3,9,10,2,8,4,17] ∧
    SevenAncestorDead [3,9,10,2,8,7,4] ∧
    SevenAncestorDead [3,9,12,7,5,14,16] ∧
    SevenAncestorDead [3,9,12,7,5,14,18] ∧
    SevenAncestorDead [3,9,12,7,5,9,17] ∧
    SevenAncestorDead [3,9,12,7,8,2,4] ∧
    SevenAncestorDead [3,9,12,7,8,4,14] ∧
    SevenAncestorDead [5,14,4,2,16,4,4] ∧
    SevenAncestorDead [5,14,4,2,16,4,5] ∧
    SevenAncestorDead [5,14,4,2,16,4,6] ∧
    SevenAncestorDead [5,14,4,2,16,4,7] ∧
    SevenAncestorDead [5,14,4,2,16,4,8] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk03_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk03_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk03_rows_dead
