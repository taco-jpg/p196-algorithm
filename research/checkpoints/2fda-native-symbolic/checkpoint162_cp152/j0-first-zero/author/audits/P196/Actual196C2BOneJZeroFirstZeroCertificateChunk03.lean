import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk03

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [5,1,16,14,6,16] ∧
    SixAncestorDead [5,1,16,14,7,2] ∧
    SixAncestorDead [5,1,16,14,7,6] ∧
    SixAncestorDead [5,1,16,14,7,7] ∧
    SixAncestorDead [5,1,16,9,12,11] ∧
    SixAncestorDead [5,1,16,9,12,12] ∧
    SixAncestorDead [5,1,16,9,12,16] ∧
    SixAncestorDead [5,1,16,9,12,5] ∧
    SixAncestorDead [5,1,16,9,16,10] ∧
    SixAncestorDead [5,1,16,9,16,11] ∧
    SixAncestorDead [5,1,16,9,16,15] ∧
    SixAncestorDead [5,1,16,9,17,1] ∧
    SixAncestorDead [5,1,16,9,17,2] ∧
    SixAncestorDead [5,14,4,2,10,4] ∧
    SixAncestorDead [5,14,4,2,10,9] ∧
    SixAncestorDead [5,14,9,2,0,4] ∧
    SixAncestorDead [7,9,4,11,3,3] ∧
    SixAncestorDead [7,9,4,11,3,8] ∧
    SixAncestorDead [7,9,4,11,7,13] ∧
    SixAncestorDead [7,9,4,11,7,18] ∧
    SixAncestorDead [10,3,13,0,14,11] ∧
    SixAncestorDead [10,3,13,0,14,12] ∧
    SixAncestorDead [10,3,13,0,14,2] ∧
    SixAncestorDead [10,3,13,0,14,3] ∧
    SixAncestorDead [10,3,13,0,15,4] ∧
    SixAncestorDead [10,3,13,0,15,5] ∧
    SixAncestorDead [10,3,13,0,5,11] ∧
    SixAncestorDead [10,3,13,0,5,12] ∧
    SixAncestorDead [10,3,13,0,6,13] ∧
    SixAncestorDead [10,3,13,0,6,14] ∧
    SixAncestorDead [10,3,13,0,6,4] ∧
    SixAncestorDead [10,3,13,0,6,5] ∧ True :=
  Actual196C2BOneJZeroFirstZeroCertificate.chunk03_rows_dead

#check Actual196C2BOneJZeroFirstZeroCertificate.chunk03_rows_dead
#print axioms Actual196C2BOneJZeroFirstZeroCertificate.chunk03_rows_dead
