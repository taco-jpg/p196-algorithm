import P196.Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_eighth_values
example
    (h g f e hr gr fr er : Nat)
    (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hEback : SevenColumn.carry e er=0)
    (hIH : h=SevenColumn.lowDigit 3 1+SevenColumn.lowDigit 3 1)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h hr)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g gr)
    (hFE : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f fr) :
    h=8 ∧ hr=0 ∧ g=16 ∧ f=13+gr ∧ e=6+2*gr+fr :=
  Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_eighth_values h g f e hr gr fr er hhr hgr hfr hEback hIH hHG hGF hFE
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_eighth_values

#check @Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_outgoing_bounds
example
    (i h g f e bi bh bg bf be p q : Nat)
    (hi : i≤18) (hbi : bi<2) (hbg : bg<2) (hbf : bf<2)
    (hIback : SevenColumn.carry i bi=1)
    (hHback : SevenColumn.carry h bh=0)
    (hGback : SevenColumn.carry g bg=p)
    (hFback : SevenColumn.carry f bf=q)
    (hEprevious : SevenColumn.carry (6+2*p+q) (SevenColumn.carry e be)=0)
    (hIH : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (hFE : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    10≤i ∧ i≤14 :=
  Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_outgoing_bounds i h g f e bi bh bg bf be p q hi hbi hbg hbf hIback hHback hGback hFback hEprevious hIH hHG hGF hFE
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_outgoing_bounds

#check @Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_incoming_positive
example
    (u a r j s i : Nat) (hu : u<2) (hr : r<2)
    (hprevious : SevenColumn.carry (2+9*u) r=u)
    (hQJ : j=SevenColumn.lowDigit a u+SevenColumn.lowDigit (2+9*u) r)
    (hJback : SevenColumn.carry j s=0)
    (hJI : i=SevenColumn.lowDigit j 1+9)
    (hi : 10≤i) :
    11≤i :=
  Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_incoming_positive u a r j s i hu hr hprevious hQJ hJback hJI hi
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_incoming_positive


#check @Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_eighth_values
#check @Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_outgoing_bounds
#check @Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar.three_ninth_incoming_positive
