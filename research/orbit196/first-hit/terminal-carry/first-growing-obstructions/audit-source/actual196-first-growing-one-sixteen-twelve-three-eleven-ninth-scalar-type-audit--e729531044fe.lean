import P196.Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar

open SevenColumn
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (u a r s : Nat) (hu : u<2) (ha : a≤18)
    (hr : r<2)
    (hreverse : carry a s=r)
    (hem : 1=lowDigit a u+lowDigit (2+9*u) r) :
    u=1 ∧ a=9 ∧ r=0 ∧ s=0 :=
  Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.one_after_two_source_nine
    u a r s hu ha hr hreverse hem

example
    (a j b s i : Nat) (hb : b<2)
    (hQJ : j=lowDigit a 1+9)
    (hJback : carry j s=b)
    (hJI : i=lowDigit j 0+lowDigit 1 b) :
    2≤i :=
  Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.nine_then_one_growing_lower
    a j b s i hb hQJ hJback hJI

example
    (h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit 11 0+lowDigit 11 ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFback : carry f fr=0) :
    ir=0 ∧ hr=0 ∧ gr=0 :=
  Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.eleven_ninth_zero_f_reverse
    h g f ir hr gr fr hir hhr hgr hIH hHG hGF hFback

example
    (i h g ir hr gr : Nat)
    (hIback : carry i ir=0)
    (hHback : carry h hr=0)
    (hGback : carry g gr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr) :
    i≤1 :=
  Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.three_zero_reverse_tenth_at_most_one
    i h g ir hr gr hIback hHback hGback hIH hHG

#print Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.one_after_two_source_nine
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.one_after_two_source_nine
#print Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.nine_then_one_growing_lower
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.nine_then_one_growing_lower
#print Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.eleven_ninth_zero_f_reverse
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.eleven_ninth_zero_f_reverse
#print Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.three_zero_reverse_tenth_at_most_one
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.three_zero_reverse_tenth_at_most_one

#check @Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.one_after_two_source_nine
#check @Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.nine_then_one_growing_lower
#check @Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.eleven_ninth_zero_f_reverse
#check @Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar.three_zero_reverse_tenth_at_most_one
