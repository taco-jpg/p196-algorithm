import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk06

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [5,17,14,10,5,8,4] ∧
    SevenAncestorDead [5,17,14,10,5,8,8] ∧
    SevenAncestorDead [5,17,14,14,10,13,3] ∧
    SevenAncestorDead [5,17,14,14,10,13,8] ∧
    SevenAncestorDead [5,17,14,14,10,17,13] ∧
    SevenAncestorDead [5,17,14,14,10,17,18] ∧
    SevenAncestorDead [5,17,14,14,15,3,4] ∧
    SevenAncestorDead [5,17,14,14,15,3,8] ∧
    SevenAncestorDead [5,17,14,14,15,7,14] ∧
    SevenAncestorDead [5,17,14,14,15,7,18] ∧
    SevenAncestorDead [11,6,1,1,2,7,8] ∧
    SevenAncestorDead [11,6,1,1,2,7,17] ∧
    SevenAncestorDead [11,6,1,1,2,16,8] ∧
    SevenAncestorDead [11,6,1,1,2,16,17] ∧
    SevenAncestorDead [11,6,1,1,11,7,8] ∧
    SevenAncestorDead [11,6,1,1,11,7,17] ∧
    SevenAncestorDead [11,6,1,1,11,16,8] ∧
    SevenAncestorDead [11,6,1,1,11,16,17] ∧
    SevenAncestorDead [11,6,1,10,11,7,8] ∧
    SevenAncestorDead [11,6,1,10,11,16,8] ∧
    SevenAncestorDead [11,6,1,10,11,16,17] ∧
    SevenAncestorDead [11,6,10,1,2,7,8] ∧
    SevenAncestorDead [11,6,10,1,2,7,17] ∧
    SevenAncestorDead [11,6,10,1,11,7,8] ∧
    SevenAncestorDead [11,6,10,1,11,7,17] ∧
    SevenAncestorDead [11,6,10,1,11,16,8] ∧
    SevenAncestorDead [11,6,10,1,11,16,17] ∧
    SevenAncestorDead [11,6,10,10,11,7,8] ∧
    SevenAncestorDead [11,6,10,10,11,16,8] ∧
    SevenAncestorDead [11,6,10,10,11,16,17] ∧
    SevenAncestorDead [11,15,1,1,2,7,8] ∧
    SevenAncestorDead [11,15,1,1,2,7,17] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk06_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk06_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk06_rows_dead
