import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk03

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [2,16,9,9,15,1,4] ∧
    SevenAncestorDead [2,16,9,9,15,3,7] ∧
    SevenAncestorDead [2,16,9,9,15,3,9] ∧
    SevenAncestorDead [2,16,9,9,17,6,1] ∧
    SevenAncestorDead [2,16,9,9,17,6,4] ∧
    SevenAncestorDead [2,16,9,9,17,8,6] ∧
    SevenAncestorDead [2,16,9,9,17,8,9] ∧
    SevenAncestorDead [2,16,9,12,2,6,16] ∧
    SevenAncestorDead [2,16,9,12,2,9,1] ∧
    SevenAncestorDead [2,16,9,12,2,9,4] ∧
    SevenAncestorDead [2,16,11,14,14,16,1] ∧
    SevenAncestorDead [2,16,11,14,14,16,3] ∧
    SevenAncestorDead [2,16,11,14,17,1,2] ∧
    SevenAncestorDead [2,16,11,14,17,1,4] ∧
    SevenAncestorDead [2,16,11,14,17,3,7] ∧
    SevenAncestorDead [2,16,11,14,17,3,9] ∧
    SevenAncestorDead [2,16,11,17,2,1,17] ∧
    SevenAncestorDead [2,16,11,17,2,4,2] ∧
    SevenAncestorDead [2,16,11,17,2,4,4] ∧
    SevenAncestorDead [2,18,14,9,10,1,7] ∧
    SevenAncestorDead [2,18,14,9,10,1,9] ∧
    SevenAncestorDead [2,18,14,9,10,3,12] ∧
    SevenAncestorDead [2,18,14,9,10,3,14] ∧
    SevenAncestorDead [2,18,14,9,12,6,6] ∧
    SevenAncestorDead [2,18,14,9,12,6,9] ∧
    SevenAncestorDead [2,18,14,9,12,8,11] ∧
    SevenAncestorDead [2,18,14,9,12,8,14] ∧
    SevenAncestorDead [2,18,14,11,15,1,2] ∧
    SevenAncestorDead [2,18,14,11,15,1,4] ∧
    SevenAncestorDead [2,18,14,11,15,3,7] ∧
    SevenAncestorDead [2,18,14,11,15,3,9] ∧
    SevenAncestorDead [2,18,14,11,17,6,1] ∧ True :=
  Actual196C2BOneJZeroSeventhFifteenCertificate.chunk03_rows_dead

#check Actual196C2BOneJZeroSeventhFifteenCertificate.chunk03_rows_dead
#print axioms Actual196C2BOneJZeroSeventhFifteenCertificate.chunk03_rows_dead
