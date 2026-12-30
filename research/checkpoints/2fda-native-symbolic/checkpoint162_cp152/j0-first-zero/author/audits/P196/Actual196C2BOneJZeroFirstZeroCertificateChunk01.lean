import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk01

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [1,8,12,0,0,1] ∧
    SixAncestorDead [1,8,14,9,14,10] ∧
    SixAncestorDead [1,8,9,10,4,10] ∧
    SixAncestorDead [1,9,16,2,0,15] ∧
    SixAncestorDead [1,9,16,2,0,17] ∧
    SixAncestorDead [1,9,16,2,1,18] ∧
    SixAncestorDead [10,3,4,0,5,2] ∧
    SixAncestorDead [10,3,4,0,5,3] ∧
    SixAncestorDead [10,3,4,0,6,4] ∧
    SixAncestorDead [11,17,18,5,0,9] ∧
    SixAncestorDead [11,8,18,14,0,9] ∧
    SixAncestorDead [2,8,4,14,15,18] ∧
    SixAncestorDead [2,8,4,9,18,11] ∧
    SixAncestorDead [2,8,4,9,18,13] ∧
    SixAncestorDead [4,16,14,4,7,18] ∧
    SixAncestorDead [5,18,18,16,9,14] ∧
    SixAncestorDead [11,17,18,14,0,9] ∧
    SixAncestorDead [2,10,17,14,5,12] ∧
    SixAncestorDead [2,10,17,14,5,15] ∧
    SixAncestorDead [2,10,17,14,5,16] ∧
    SixAncestorDead [2,10,17,14,5,18] ∧
    SixAncestorDead [2,10,17,14,7,15] ∧
    SixAncestorDead [2,10,17,14,7,17] ∧
    SixAncestorDead [2,10,17,14,8,0] ∧
    SixAncestorDead [2,10,17,14,8,1] ∧
    SixAncestorDead [2,10,17,16,12,17] ∧
    SixAncestorDead [2,10,17,16,13,0] ∧
    SixAncestorDead [2,10,17,16,13,2] ∧
    SixAncestorDead [2,10,17,16,13,3] ∧
    SixAncestorDead [2,17,1,11,4,12] ∧
    SixAncestorDead [2,17,1,11,4,14] ∧
    SixAncestorDead [2,17,1,11,4,9] ∧ True :=
  Actual196C2BOneJZeroFirstZeroCertificate.chunk01_rows_dead

#check Actual196C2BOneJZeroFirstZeroCertificate.chunk01_rows_dead
#print axioms Actual196C2BOneJZeroFirstZeroCertificate.chunk01_rows_dead
