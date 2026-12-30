import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk02

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [2,17,3,16,4,7] ∧
    SixAncestorDead [2,17,3,16,9,6] ∧
    SixAncestorDead [2,17,4,1,0,2] ∧
    SixAncestorDead [2,17,9,0,10,1] ∧
    SixAncestorDead [2,8,4,14,15,16] ∧
    SixAncestorDead [2,8,4,14,18,1] ∧
    SixAncestorDead [2,8,4,14,18,3] ∧
    SixAncestorDead [2,8,4,9,16,6] ∧
    SixAncestorDead [2,8,4,9,16,8] ∧
    SixAncestorDead [2,8,7,2,3,16] ∧
    SixAncestorDead [2,8,7,2,3,17] ∧
    SixAncestorDead [2,8,7,4,13,11] ∧
    SixAncestorDead [2,8,7,4,13,13] ∧
    SixAncestorDead [3,14,11,15,1,1] ∧
    SixAncestorDead [3,14,11,15,1,4] ∧
    SixAncestorDead [3,14,11,15,3,6] ∧
    SixAncestorDead [3,14,11,15,3,9] ∧
    SixAncestorDead [3,9,12,5,1,11] ∧
    SixAncestorDead [3,9,12,5,1,14] ∧
    SixAncestorDead [3,9,12,5,3,16] ∧
    SixAncestorDead [4,16,14,4,7,13] ∧
    SixAncestorDead [4,16,14,4,7,14] ∧
    SixAncestorDead [4,16,14,9,7,3] ∧
    SixAncestorDead [4,16,14,9,7,4] ∧
    SixAncestorDead [4,16,14,9,7,8] ∧
    SixAncestorDead [4,16,9,9,12,13] ∧
    SixAncestorDead [4,16,9,9,12,17] ∧
    SixAncestorDead [4,16,9,9,12,18] ∧
    SixAncestorDead [4,16,9,9,17,3] ∧
    SixAncestorDead [4,16,9,9,17,7] ∧
    SixAncestorDead [4,16,9,9,17,8] ∧
    SixAncestorDead [5,1,16,14,6,15] ∧ True :=
  Actual196C2BOneJZeroFirstZeroCertificate.chunk02_rows_dead

#check Actual196C2BOneJZeroFirstZeroCertificate.chunk02_rows_dead
#print axioms Actual196C2BOneJZeroFirstZeroCertificate.chunk02_rows_dead
