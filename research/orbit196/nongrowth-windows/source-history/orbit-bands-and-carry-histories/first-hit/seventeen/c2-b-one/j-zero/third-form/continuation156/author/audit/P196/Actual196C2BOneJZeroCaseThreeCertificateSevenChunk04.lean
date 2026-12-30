import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk04

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [5,14,4,2,16,9,4] ∧
    SevenAncestorDead [5,14,4,2,16,9,5] ∧
    SevenAncestorDead [5,14,4,2,16,9,6] ∧
    SevenAncestorDead [5,14,4,2,16,9,7] ∧
    SevenAncestorDead [5,14,4,2,16,9,8] ∧
    SevenAncestorDead [5,14,4,2,16,9,9] ∧
    SevenAncestorDead [5,14,9,2,6,4,14] ∧
    SevenAncestorDead [5,14,9,2,6,4,15] ∧
    SevenAncestorDead [5,14,9,2,6,4,16] ∧
    SevenAncestorDead [5,14,9,2,6,4,17] ∧
    SevenAncestorDead [5,14,9,2,6,4,18] ∧
    SevenAncestorDead [7,9,0,1,2,0,4] ∧
    SevenAncestorDead [7,9,0,1,2,0,9] ∧
    SevenAncestorDead [7,9,0,1,6,10,4] ∧
    SevenAncestorDead [7,9,0,1,6,10,8] ∧
    SevenAncestorDead [7,9,0,1,6,10,9] ∧
    SevenAncestorDead [7,9,0,1,6,14,18] ∧
    SevenAncestorDead [7,9,0,5,16,14,8] ∧
    SevenAncestorDead [7,9,0,5,16,9,14] ∧
    SevenAncestorDead [7,9,0,5,16,9,18] ∧
    SevenAncestorDead [7,9,4,15,11,9,14] ∧
    SevenAncestorDead [7,9,4,15,11,9,18] ∧
    SevenAncestorDead [7,9,4,15,16,4,9] ∧
    SevenAncestorDead [7,9,4,15,16,9,8] ∧
    SevenAncestorDead [11,8,9,5,12,9,10] ∧
    SevenAncestorDead [11,8,9,5,12,9,11] ∧
    SevenAncestorDead [11,8,9,5,12,9,12] ∧
    SevenAncestorDead [11,8,9,5,12,9,13] ∧
    SevenAncestorDead [11,8,9,5,12,9,14] ∧
    SevenAncestorDead [11,8,9,5,12,9,15] ∧
    SevenAncestorDead [11,8,9,5,12,9,16] ∧
    SevenAncestorDead [11,8,9,5,12,9,17] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk04_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk04_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk04_rows_dead
