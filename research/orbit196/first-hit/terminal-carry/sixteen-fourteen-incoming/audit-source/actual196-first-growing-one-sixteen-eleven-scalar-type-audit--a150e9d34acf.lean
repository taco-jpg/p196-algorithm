import P196.Actual196FirstGrowingOneSixteenElevenScalar

open SevenColumn
open Actual196FirstGrowingOneSixteenElevenScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (h g ir hr gr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit 11 1+lowDigit 11 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1) :
    h=4 ∧ ir=1 := by
  exact Actual196FirstGrowingOneSixteenElevenScalar.eleven_source_reverse_one h g ir hr gr hir hhr hgr hIH hHG hGback

example
    (i h ir : Nat) (hi : i≤11) (hir : ir<2)
    (hback : carry i ir=1)
    (hIH : h=lowDigit i 1+lowDigit i ir) :
    h≤4 := by
  exact Actual196FirstGrowingOneSixteenElevenScalar.eleven_small_next_output i h ir hi hir hback hIH

example
    (h g hr gr : Nat) (hh : h≤4)
    (hhr : hr<2) (hgr : gr<2)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGback : carry g gr=1) :
    g=9 := by
  exact Actual196FirstGrowingOneSixteenElevenScalar.small_zero_lower_nine h g hr gr hh hhr hgr hHG hGback

#check @Actual196FirstGrowingOneSixteenElevenScalar.eleven_source_reverse_one
#print axioms Actual196FirstGrowingOneSixteenElevenScalar.eleven_source_reverse_one

#check @Actual196FirstGrowingOneSixteenElevenScalar.eleven_small_next_output
#print axioms Actual196FirstGrowingOneSixteenElevenScalar.eleven_small_next_output

#check @Actual196FirstGrowingOneSixteenElevenScalar.small_zero_lower_nine
#print axioms Actual196FirstGrowingOneSixteenElevenScalar.small_zero_lower_nine

#check @Actual196FirstGrowingOneSixteenElevenScalar.eleven_source_reverse_one
#check @Actual196FirstGrowingOneSixteenElevenScalar.eleven_small_next_output
#check @Actual196FirstGrowingOneSixteenElevenScalar.small_zero_lower_nine
