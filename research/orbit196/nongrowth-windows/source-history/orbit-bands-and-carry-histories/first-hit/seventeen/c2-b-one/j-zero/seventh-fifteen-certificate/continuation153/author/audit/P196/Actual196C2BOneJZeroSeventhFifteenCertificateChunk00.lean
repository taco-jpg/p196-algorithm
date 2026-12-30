import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk00

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [1,4,3,11,1,4,17] ∧
    SevenAncestorDead [5,13,0,5,1,3,18] ∧
    SevenAncestorDead [5,13,0,5,5,13,18] ∧
    SevenAncestorDead [5,13,4,15,0,13,13] ∧
    SevenAncestorDead [5,13,4,15,0,13,18] ∧
    SevenAncestorDead [5,13,4,15,0,18,3] ∧
    SevenAncestorDead [5,13,4,15,0,18,8] ∧
    SevenAncestorDead [5,13,4,15,5,3,18] ∧
    SevenAncestorDead [2,16,9,12,0,1,17] ∧
    SevenAncestorDead [2,16,9,12,0,4,2] ∧
    SevenAncestorDead [2,16,9,12,0,4,4] ∧
    SevenAncestorDead [2,16,11,14,14,18,6] ∧
    SevenAncestorDead [2,16,11,14,14,18,8] ∧
    SevenAncestorDead [2,18,16,14,9,18,11] ∧
    SevenAncestorDead [2,18,16,14,9,18,13] ∧
    SevenAncestorDead [1,8,4,9,17,10,0] ∧
    SevenAncestorDead [1,8,4,14,17,0,1] ∧
    SevenAncestorDead [1,8,4,9,17,10,1] ∧
    SevenAncestorDead [1,8,4,14,17,0,2] ∧
    SevenAncestorDead [1,8,4,9,17,11,3] ∧
    SevenAncestorDead [1,8,4,14,17,1,3] ∧
    SevenAncestorDead [1,8,4,9,17,11,4] ∧
    SevenAncestorDead [1,8,4,9,17,11,9] ∧
    SevenAncestorDead [1,8,4,14,17,1,4] ∧
    SevenAncestorDead [1,8,4,9,18,12,10] ∧
    SevenAncestorDead [1,8,4,14,18,2,10] ∧
    SevenAncestorDead [1,8,4,9,18,12,11] ∧
    SevenAncestorDead [1,8,4,14,18,2,12] ∧
    SevenAncestorDead [1,8,4,9,18,13,12] ∧
    SevenAncestorDead [1,8,4,14,18,3,13] ∧
    SevenAncestorDead [1,8,4,9,18,13,14] ∧
    SevenAncestorDead [1,8,4,14,18,3,9] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk00_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk00_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk00_rows_dead
