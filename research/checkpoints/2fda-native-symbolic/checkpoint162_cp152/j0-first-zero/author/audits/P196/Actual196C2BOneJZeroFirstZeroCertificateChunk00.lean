import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk00

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [1,14,15,12,0,5] ∧
    SixAncestorDead [1,14,15,12,0,7] ∧
    SixAncestorDead [1,14,15,12,1,8] ∧
    SixAncestorDead [1,17,5,7,10,10] ∧
    SixAncestorDead [1,17,5,7,10,11] ∧
    SixAncestorDead [1,17,5,7,11,12] ∧
    SixAncestorDead [1,17,5,7,11,14] ∧
    SixAncestorDead [1,4,2,4,18,2] ∧
    SixAncestorDead [1,4,2,4,18,3] ∧
    SixAncestorDead [1,4,2,7,7,18] ∧
    SixAncestorDead [1,4,2,7,9,0] ∧
    SixAncestorDead [1,4,2,7,9,1] ∧
    SixAncestorDead [1,4,3,11,1,8] ∧
    SixAncestorDead [1,4,3,12,6,5] ∧
    SixAncestorDead [1,4,3,12,6,6] ∧
    SixAncestorDead [1,5,8,17,2,5] ∧
    SixAncestorDead [1,5,8,17,2,6] ∧
    SixAncestorDead [1,5,8,17,2,7] ∧
    SixAncestorDead [1,5,8,17,2,8] ∧
    SixAncestorDead [1,5,8,17,2,9] ∧
    SixAncestorDead [1,5,8,17,3,10] ∧
    SixAncestorDead [1,5,8,17,3,7] ∧
    SixAncestorDead [1,5,8,17,3,8] ∧
    SixAncestorDead [1,5,8,18,5,18] ∧
    SixAncestorDead [1,5,8,18,6,0] ∧
    SixAncestorDead [1,5,8,18,6,1] ∧
    SixAncestorDead [1,8,10,15,1,14] ∧
    SixAncestorDead [1,8,10,15,1,16] ∧
    SixAncestorDead [1,8,10,15,1,17] ∧
    SixAncestorDead [1,8,10,15,1,9] ∧
    SixAncestorDead [1,8,11,17,11,13] ∧
    SixAncestorDead [1,8,11,17,14,2] ∧ True :=
  Actual196C2BOneJZeroFirstZeroCertificate.chunk00_rows_dead

#check Actual196C2BOneJZeroFirstZeroCertificate.chunk00_rows_dead
#print axioms Actual196C2BOneJZeroFirstZeroCertificate.chunk00_rows_dead
