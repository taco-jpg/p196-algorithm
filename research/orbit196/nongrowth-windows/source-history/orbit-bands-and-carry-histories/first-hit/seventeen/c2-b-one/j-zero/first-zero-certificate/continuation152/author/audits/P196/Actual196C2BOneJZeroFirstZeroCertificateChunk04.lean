import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk04

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [10,3,13,9,14,11] ∧
    SixAncestorDead [10,3,13,9,14,12] ∧
    SixAncestorDead [10,3,13,9,15,13] ∧
    SixAncestorDead [10,3,13,9,15,14] ∧
    SixAncestorDead [10,3,13,9,15,4] ∧
    SixAncestorDead [10,3,13,9,15,5] ∧
    SixAncestorDead [11,8,9,5,0,9] ∧
    SixAncestorDead [14,18,9,2,16,16] ∧
    SixAncestorDead [14,18,9,2,16,7] ∧
    SixAncestorDead [14,18,9,2,7,16] ∧
    SixAncestorDead [14,18,9,2,7,7] ∧
    SixAncestorDead [9,13,0,0,15,16] ∧
    SixAncestorDead [9,13,0,0,15,17] ∧
    SixAncestorDead [9,13,0,0,15,7] ∧
    SixAncestorDead [9,13,0,0,15,8] ∧
    SixAncestorDead [9,13,0,0,6,16] ∧
    SixAncestorDead [9,13,0,0,6,17] ∧
    SixAncestorDead [9,13,0,0,6,7] ∧
    SixAncestorDead [9,13,0,0,6,8] ∧
    SixAncestorDead [9,13,9,9,15,16] ∧
    SixAncestorDead [9,13,9,9,15,17] ∧
    SixAncestorDead [9,13,9,9,15,7] ∧
    SixAncestorDead [9,13,9,9,15,8] ∧
    SixAncestorDead [10,3,4,0,6,13] ∧
    SixAncestorDead [10,3,4,0,6,14] ∧
    SixAncestorDead [5,14,8,12,9,14] ∧
    SixAncestorDead [11,8,18,5,0,9] ∧
    SixAncestorDead [2,10,17,14,5,10] ∧
    SixAncestorDead [5,1,16,9,12,0] ∧
    SixAncestorDead [5,1,16,9,12,1] ∧
    SixAncestorDead [10,3,13,0,5,2] ∧
    SixAncestorDead [10,3,13,0,5,3] ∧ True :=
  Actual196C2BOneJZeroFirstZeroCertificate.chunk04_rows_dead

#check Actual196C2BOneJZeroFirstZeroCertificate.chunk04_rows_dead
#print axioms Actual196C2BOneJZeroFirstZeroCertificate.chunk04_rows_dead
