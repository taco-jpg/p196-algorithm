import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk04

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [2,18,14,11,17,6,4] ∧
    SevenAncestorDead [2,18,14,11,17,8,6] ∧
    SevenAncestorDead [2,18,14,11,17,8,9] ∧
    SevenAncestorDead [2,18,16,14,9,16,6] ∧
    SevenAncestorDead [2,18,16,14,9,16,8] ∧
    SevenAncestorDead [2,18,16,14,12,1,7] ∧
    SevenAncestorDead [2,18,16,14,12,1,9] ∧
    SevenAncestorDead [2,18,16,14,12,3,12] ∧
    SevenAncestorDead [2,18,16,14,12,3,14] ∧
    SevenAncestorDead [2,18,16,16,14,16,1] ∧
    SevenAncestorDead [2,18,16,16,14,16,3] ∧
    SevenAncestorDead [2,18,16,16,14,18,6] ∧
    SevenAncestorDead [2,18,16,16,14,18,8] ∧
    SevenAncestorDead [2,18,16,16,17,1,2] ∧
    SevenAncestorDead [2,18,16,16,17,1,4] ∧
    SevenAncestorDead [2,18,16,16,17,3,7] ∧
    SevenAncestorDead [2,18,16,16,17,3,9] ∧
    SevenAncestorDead [11,6,1,10,2,7,8] ∧
    SevenAncestorDead [11,6,1,10,2,16,8] ∧
    SevenAncestorDead [11,6,1,10,2,16,17] ∧
    SevenAncestorDead [11,6,10,1,2,16,8] ∧
    SevenAncestorDead [11,6,10,1,2,16,17] ∧
    SevenAncestorDead [11,15,10,1,2,16,8] ∧
    SevenAncestorDead [11,15,10,1,2,16,17] ∧
    SevenAncestorDead [5,13,0,0,11,3,4] ∧
    SevenAncestorDead [5,13,0,0,11,3,8] ∧
    SevenAncestorDead [5,13,0,0,11,7,14] ∧
    SevenAncestorDead [5,13,0,0,11,7,18] ∧
    SevenAncestorDead [5,13,0,0,15,13,3] ∧
    SevenAncestorDead [5,13,0,0,15,13,8] ∧
    SevenAncestorDead [5,13,0,0,15,17,13] ∧
    SevenAncestorDead [5,13,0,0,15,17,18] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk04_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk04_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk04_rows_dead
