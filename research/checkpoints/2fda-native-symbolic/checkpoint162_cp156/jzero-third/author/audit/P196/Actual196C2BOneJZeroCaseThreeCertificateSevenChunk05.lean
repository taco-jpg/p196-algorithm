import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk05

open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SevenAncestorDead [14,18,0,11,13,0,18] ∧
    SevenAncestorDead [14,18,0,11,13,0,9] ∧
    SevenAncestorDead [14,18,0,11,13,9,18] ∧
    SevenAncestorDead [14,18,0,2,13,0,18] ∧
    SevenAncestorDead [14,18,0,2,13,0,9] ∧
    SevenAncestorDead [14,18,0,2,13,9,18] ∧
    SevenAncestorDead [14,18,0,2,4,0,18] ∧
    SevenAncestorDead [14,18,0,2,4,0,9] ∧
    SevenAncestorDead [14,18,9,11,13,9,18] ∧
    SevenAncestorDead [14,18,9,11,4,0,18] ∧
    SevenAncestorDead [14,18,9,11,4,0,9] ∧
    SevenAncestorDead [5,14,9,2,6,4,9] ∧
    SevenAncestorDead [11,8,9,5,12,9,9] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk05_rows_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk05_rows_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.seven_chunk05_rows_dead
