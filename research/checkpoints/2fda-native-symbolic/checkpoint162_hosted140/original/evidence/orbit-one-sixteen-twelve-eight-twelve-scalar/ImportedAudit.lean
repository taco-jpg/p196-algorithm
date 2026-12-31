import P196.Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar
open SevenColumn
open Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_after_thirteen_source
example
    (a r s : Nat) (haLower : 6≤a) (haUpper : a≤17)
    (hr : r<2) (hs : s<2)
    (hreverse : carry a s=r)
    (hem : 8=lowDigit a 1+lowDigit 13 r) :
    a=13 ∧ r=1 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_after_thirteen_source a r s haLower haUpper hr hs hreverse hem
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_after_thirteen_source

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.twelve_after_thirteen_bounded_source
example
    (a r s : Nat) (haUpper : a≤16) (hr : r<2) (hs : s<2)
    (hreverse : carry a s=r)
    (hem : 12=lowDigit a 1+lowDigit 13 r) :
    a=8 ∧ r=0 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.twelve_after_thirteen_bounded_source a r s haUpper hr hs hreverse hem
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.twelve_after_thirteen_bounded_source

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.two_then_eight_growing_lower
example
    (u a r j b s i : Nat) (hu : u<2) (hr : r<2) (hb : b<2)
    (hQJ : j=lowDigit a u+lowDigit (2+9*u) r)
    (hJback : carry j s=b)
    (hJI : i=lowDigit j 0+lowDigit 8 b) : 9≤i :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.two_then_eight_growing_lower u a r j b s i hu hr hb hQJ hJback hJI
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.two_then_eight_growing_lower

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_twelve_ninth_ports
example
    (h g ir hr gr : Nat) (hir : ir<2) (hhr : hr<2)
    (hIH : h=lowDigit 12 0+lowDigit 12 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=0) :
    h=4 ∧ g=9 ∧ ir=0 ∧ hr=0 ∧ gr=0 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_twelve_ninth_ports h g ir hr gr hir hhr hIH hHG hGback
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_twelve_ninth_ports

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.three_zero_reverse_tenth_upper
example
    (i h g ir hr gr : Nat)
    (hIback : carry i ir=0)
    (hHback : carry h hr=0)
    (hGback : carry g gr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr) : i≤8 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.three_zero_reverse_tenth_upper i h g ir hr gr hIback hHback hGback hIH hHG
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.three_zero_reverse_tenth_upper

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_after_thirteen_source
#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.twelve_after_thirteen_bounded_source
#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.two_then_eight_growing_lower
#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.eight_twelve_ninth_ports
#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar.three_zero_reverse_tenth_upper
