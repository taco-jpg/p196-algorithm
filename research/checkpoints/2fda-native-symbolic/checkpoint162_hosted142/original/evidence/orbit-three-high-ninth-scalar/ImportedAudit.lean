import P196.Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar
open SevenColumn
open Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.two_reverse_ones_force_large_source
example
    (i h r s : Nat) (hr : r<2) (hs : s<2)
    (hIback : carry i r=1) (hHback : carry h s=1)
    (hIH : h=lowDigit i 1+lowDigit i r) :
    14≤i :=
  Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.two_reverse_ones_force_large_source i h r s hr hs hIback hHback hIH
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.two_reverse_ones_force_large_source

#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.eleven_thirteen_lower_zero_output_small
example
    (i h r : Nat) (hi : 11≤i) (hi13 : i≤13) (hr : r<2)
    (hIH : h=lowDigit i 0+lowDigit i r) :
    h<10 :=
  Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.eleven_thirteen_lower_zero_output_small i h r hi hi13 hr hIH
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.eleven_thirteen_lower_zero_output_small

#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.two_reverse_ones_force_large_source
#check @Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar.eleven_thirteen_lower_zero_output_small
