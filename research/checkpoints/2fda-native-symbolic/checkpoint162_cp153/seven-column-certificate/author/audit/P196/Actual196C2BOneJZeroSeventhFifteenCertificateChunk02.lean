import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk02

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [1,9,7,5,18,13,12] ∧
    SevenAncestorDead [1,9,7,5,18,13,14] ∧
    SevenAncestorDead [1,9,8,7,4,18,2] ∧
    SevenAncestorDead [1,9,8,7,4,18,3] ∧
    SevenAncestorDead [1,9,8,7,6,0,13] ∧
    SevenAncestorDead [1,9,8,7,6,0,9] ∧
    SevenAncestorDead [1,9,8,7,6,0,14] ∧
    SevenAncestorDead [1,9,8,7,6,1,16] ∧
    SevenAncestorDead [1,9,8,7,6,1,17] ∧
    SevenAncestorDead [1,9,8,8,7,8,0] ∧
    SevenAncestorDead [1,9,8,8,7,8,1] ∧
    SevenAncestorDead [1,9,8,8,7,9,3] ∧
    SevenAncestorDead [1,9,8,8,7,9,4] ∧
    SevenAncestorDead [1,9,8,8,8,10,10] ∧
    SevenAncestorDead [1,9,8,8,8,10,11] ∧
    SevenAncestorDead [1,9,8,8,8,11,13] ∧
    SevenAncestorDead [1,9,8,8,8,11,14] ∧
    SevenAncestorDead [11,6,1,10,2,7,17] ∧
    SevenAncestorDead [11,6,1,10,11,7,17] ∧
    SevenAncestorDead [11,6,10,10,2,7,8] ∧
    SevenAncestorDead [11,6,10,10,2,7,17] ∧
    SevenAncestorDead [11,6,10,10,2,16,8] ∧
    SevenAncestorDead [11,6,10,10,2,16,17] ∧
    SevenAncestorDead [11,6,10,10,11,7,17] ∧
    SevenAncestorDead [5,13,0,5,1,3,14] ∧
    SevenAncestorDead [5,13,0,5,1,8,4] ∧
    SevenAncestorDead [5,13,0,5,1,8,8] ∧
    SevenAncestorDead [5,13,4,10,10,17,13] ∧
    SevenAncestorDead [5,13,4,10,10,17,18] ∧
    SevenAncestorDead [5,17,14,10,0,18,3] ∧
    SevenAncestorDead [5,17,14,10,0,18,8] ∧
    SevenAncestorDead [2,16,9,9,15,1,2] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk02_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk02_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk02_rows_dead
