import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk01

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [1,8,4,14,18,3,14] ∧
    SevenAncestorDead [1,8,4,16,0,13,7] ∧
    SevenAncestorDead [1,8,4,16,0,9,10] ∧
    SevenAncestorDead [1,8,4,16,0,14,10] ∧
    SevenAncestorDead [1,8,4,16,0,9,12] ∧
    SevenAncestorDead [1,8,4,16,0,14,11] ∧
    SevenAncestorDead [1,8,5,17,6,18,0] ∧
    SevenAncestorDead [1,8,5,17,6,18,1] ∧
    SevenAncestorDead [1,8,5,17,8,0,11] ∧
    SevenAncestorDead [1,8,5,17,8,0,12] ∧
    SevenAncestorDead [1,8,5,17,8,1,13] ∧
    SevenAncestorDead [1,8,5,17,8,1,9] ∧
    SevenAncestorDead [1,8,5,17,8,1,14] ∧
    SevenAncestorDead [1,8,5,18,10,10,8] ∧
    SevenAncestorDead [1,8,5,18,10,11,10] ∧
    SevenAncestorDead [1,8,5,18,10,11,11] ∧
    SevenAncestorDead [1,9,7,4,15,0,3] ∧
    SevenAncestorDead [1,9,7,4,15,0,4] ∧
    SevenAncestorDead [1,9,7,4,15,1,6] ∧
    SevenAncestorDead [1,9,7,4,15,1,7] ∧
    SevenAncestorDead [1,9,7,4,16,2,13] ∧
    SevenAncestorDead [1,9,7,4,16,2,9] ∧
    SevenAncestorDead [1,9,7,4,16,2,14] ∧
    SevenAncestorDead [1,9,7,4,16,3,15] ∧
    SevenAncestorDead [1,9,7,4,16,3,17] ∧
    SevenAncestorDead [1,9,7,5,17,10,0] ∧
    SevenAncestorDead [1,9,7,5,17,10,1] ∧
    SevenAncestorDead [1,9,7,5,17,11,3] ∧
    SevenAncestorDead [1,9,7,5,17,11,4] ∧
    SevenAncestorDead [1,9,7,5,17,11,9] ∧
    SevenAncestorDead [1,9,7,5,18,12,10] ∧
    SevenAncestorDead [1,9,7,5,18,12,11] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk01_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk01_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk01_rows_dead
