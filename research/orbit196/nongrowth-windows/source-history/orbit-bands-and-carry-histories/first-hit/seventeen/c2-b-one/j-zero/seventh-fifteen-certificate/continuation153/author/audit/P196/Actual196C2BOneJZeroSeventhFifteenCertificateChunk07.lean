import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk07

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [11,15,1,1,2,16,8] ∧
    SevenAncestorDead [11,15,1,1,2,16,17] ∧
    SevenAncestorDead [11,15,1,1,11,7,8] ∧
    SevenAncestorDead [11,15,1,1,11,7,17] ∧
    SevenAncestorDead [11,15,1,1,11,16,8] ∧
    SevenAncestorDead [11,15,1,1,11,16,17] ∧
    SevenAncestorDead [11,15,1,10,2,7,8] ∧
    SevenAncestorDead [11,15,1,10,2,7,17] ∧
    SevenAncestorDead [11,15,1,10,2,16,8] ∧
    SevenAncestorDead [11,15,1,10,2,16,17] ∧
    SevenAncestorDead [11,15,1,10,11,7,8] ∧
    SevenAncestorDead [11,15,1,10,11,7,17] ∧
    SevenAncestorDead [11,15,1,10,11,16,8] ∧
    SevenAncestorDead [11,15,1,10,11,16,17] ∧
    SevenAncestorDead [11,15,10,1,2,7,8] ∧
    SevenAncestorDead [11,15,10,1,2,7,17] ∧
    SevenAncestorDead [11,15,10,1,11,7,8] ∧
    SevenAncestorDead [11,15,10,1,11,7,17] ∧
    SevenAncestorDead [11,15,10,1,11,16,8] ∧
    SevenAncestorDead [11,15,10,1,11,16,17] ∧
    SevenAncestorDead [11,15,10,10,2,7,8] ∧
    SevenAncestorDead [11,15,10,10,2,7,17] ∧
    SevenAncestorDead [11,15,10,10,2,16,8] ∧
    SevenAncestorDead [11,15,10,10,2,16,17] ∧
    SevenAncestorDead [11,15,10,10,11,7,8] ∧
    SevenAncestorDead [11,15,10,10,11,7,17] ∧
    SevenAncestorDead [11,15,10,10,11,16,8] ∧
    SevenAncestorDead [11,15,10,10,11,16,17] ∧
    SevenAncestorDead [2,8,7,2,3,9,15] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk07_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk07_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk07_rows_dead
