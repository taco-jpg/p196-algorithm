import P196.Actual196C2BOneJZeroCaseThreeCertificate

open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example :
    SixAncestorDead [1,5,8,17,3,11] ∧
    SixAncestorDead [11,8,9,5,3,0] ∧
    SixAncestorDead [11,8,9,5,12,0] ∧
    SixAncestorDead [11,8,18,5,3,0] ∧
    SixAncestorDead [11,8,18,5,12,0] ∧
    SixAncestorDead [11,8,18,5,12,9] ∧
    SixAncestorDead [11,8,18,14,3,0] ∧
    SixAncestorDead [11,8,18,14,12,0] ∧
    SixAncestorDead [11,8,18,14,12,9] ∧
    SixAncestorDead [11,17,18,5,3,0] ∧
    SixAncestorDead [11,17,18,5,12,0] ∧
    SixAncestorDead [11,17,18,5,12,9] ∧
    SixAncestorDead [11,17,18,14,3,0] ∧
    SixAncestorDead [11,17,18,14,12,0] ∧
    SixAncestorDead [11,17,18,14,12,9] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.case_three_six_alternatives_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.case_three_six_alternatives_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.case_three_six_alternatives_dead

example :
    SevenAncestorDead [11,8,9,5,12,9,9] ∧
    SevenAncestorDead [11,8,9,5,12,9,10] ∧
    SevenAncestorDead [11,8,9,5,12,9,11] ∧
    SevenAncestorDead [11,8,9,5,12,9,12] ∧
    SevenAncestorDead [11,8,9,5,12,9,13] ∧
    SevenAncestorDead [11,8,9,5,12,9,14] ∧
    SevenAncestorDead [11,8,9,5,12,9,15] ∧
    SevenAncestorDead [11,8,9,5,12,9,16] ∧
    SevenAncestorDead [11,8,9,5,12,9,17] ∧ True :=
  Actual196C2BOneJZeroCaseThreeCertificate.case_three_seven_roots_dead

#check Actual196C2BOneJZeroCaseThreeCertificate.case_three_seven_roots_dead
#print axioms Actual196C2BOneJZeroCaseThreeCertificate.case_three_seven_roots_dead
