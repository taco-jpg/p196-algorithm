import P196.Actual196C2BOneHFourteenLowSeventhCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate
open Actual196C2BOneHFourteenLowSeventhCertificate

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (v : Nat) (_hlo : 9≤v) (_hhi : v≤13),
  SevenAncestorDead [9,14,11,5,4,9,v] :=
  Actual196C2BOneHFourteenLowSeventhCertificate.nine_fourteen_eleven_five_four_nine_low_seventh_dead

#check Actual196C2BOneHFourteenLowSeventhCertificate.nine_fourteen_eleven_five_four_nine_low_seventh_dead
#print axioms Actual196C2BOneHFourteenLowSeventhCertificate.nine_fourteen_eleven_five_four_nine_low_seventh_dead

