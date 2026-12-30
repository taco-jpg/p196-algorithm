import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk05

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [5,13,0,5,5,13,13] ∧
    SevenAncestorDead [5,13,0,5,5,18,3] ∧
    SevenAncestorDead [5,13,0,5,5,18,8] ∧
    SevenAncestorDead [5,13,4,10,10,13,3] ∧
    SevenAncestorDead [5,13,4,10,10,13,8] ∧
    SevenAncestorDead [5,13,4,10,15,3,4] ∧
    SevenAncestorDead [5,13,4,10,15,3,8] ∧
    SevenAncestorDead [5,13,4,10,15,7,14] ∧
    SevenAncestorDead [5,13,4,10,15,7,18] ∧
    SevenAncestorDead [5,13,4,15,5,3,14] ∧
    SevenAncestorDead [5,13,4,15,5,8,4] ∧
    SevenAncestorDead [5,13,4,15,5,8,8] ∧
    SevenAncestorDead [5,17,10,0,1,3,14] ∧
    SevenAncestorDead [5,17,10,0,1,3,18] ∧
    SevenAncestorDead [5,17,10,0,1,8,4] ∧
    SevenAncestorDead [5,17,10,0,1,8,8] ∧
    SevenAncestorDead [5,17,10,0,5,13,13] ∧
    SevenAncestorDead [5,17,10,0,5,13,18] ∧
    SevenAncestorDead [5,17,10,0,5,18,3] ∧
    SevenAncestorDead [5,17,10,0,5,18,8] ∧
    SevenAncestorDead [5,17,10,4,11,3,4] ∧
    SevenAncestorDead [5,17,10,4,11,3,8] ∧
    SevenAncestorDead [5,17,10,4,11,7,14] ∧
    SevenAncestorDead [5,17,10,4,11,7,18] ∧
    SevenAncestorDead [5,17,10,4,15,13,3] ∧
    SevenAncestorDead [5,17,10,4,15,13,8] ∧
    SevenAncestorDead [5,17,10,4,15,17,13] ∧
    SevenAncestorDead [5,17,10,4,15,17,18] ∧
    SevenAncestorDead [5,17,14,10,0,13,13] ∧
    SevenAncestorDead [5,17,14,10,0,13,18] ∧
    SevenAncestorDead [5,17,14,10,5,3,14] ∧
    SevenAncestorDead [5,17,14,10,5,3,18] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk05_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk05_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk05_rows_dead
