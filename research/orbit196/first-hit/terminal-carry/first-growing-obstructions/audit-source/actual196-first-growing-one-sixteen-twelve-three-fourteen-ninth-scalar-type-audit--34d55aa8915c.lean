import P196.Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar
open SevenColumn
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_ninth_ports
example
    (h g f e p q bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (rh : carry h bh=0) (rg : carry g bg=p) (rf : carry f bf=q)
    (re : carry (6+2*p+q) (carry e be)=0)
    (ih : h=lowDigit 14 0+lowDigit 14 bi)
    (hg : g=lowDigit h 0+lowDigit h bh)
    (gf : f=lowDigit g 1+lowDigit g bg)
    (fe : e=lowDigit f 1+lowDigit f bf) :
    bi=0 ∧ bh=0 ∧ p=1 ∧ q=1 ∧ h=8 ∧ g=16 ∧
    f=13+bg ∧ e=7+2*bg+bf ∧ 2*bg+bf+be≤2 :=
  Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_ninth_ports h g f e p q bi bh bg bf be hbi hbh hbg hbf rh rg rf re ih hg gf fe
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_ninth_ports

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_nine_impossible
example
    (h g f bi bh bg bf be ci ch cg cf : Nat)
    (hci : ci<2) (hch : ch<2) (hcg : cg<2) (hcf : cf<2)
    (hbi : bi=0) (hbh : bh=0) (hports : 2*bg+bf+be≤2)
    (ri : carry 9 ci=bi) (rh : carry h ch=bh)
    (rg : carry g cg=bg) (rf : carry f cf=bf)
    (ih : h=lowDigit 9 1+lowDigit 9 ci)
    (hg : g=lowDigit h 0+lowDigit h ch)
    (gf : f=lowDigit g 1+lowDigit g cg) : False :=
  Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_nine_impossible h g f bi bh bg bf be ci ch cg cf hci hch hcg hcf hbi hbh hports ri rh rg rf ih hg gf
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_nine_impossible

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_at_most_four
example
    (i h g f bi bh bg bf be ci ch cg cf : Nat)
    (hci : ci<2) (hch : ch<2) (hcg : cg<2) (hcf : cf<2)
    (hbi : bi=0) (hbh : bh=0) (hports : 2*bg+bf+be≤2)
    (ri : carry i ci=bi) (rh : carry h ch=bh)
    (rg : carry g cg=bg) (rf : carry f cf=bf)
    (ih : h=lowDigit i 1+lowDigit i ci)
    (hg : g=lowDigit h 0+lowDigit h ch)
    (gf : f=lowDigit g 1+lowDigit g cg) : i≤4 :=
  Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_at_most_four i h g f bi bh bg bf be ci ch cg cf hci hch hcg hcf hbi hbh hports ri rh rg rf ih hg gf
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_at_most_four

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.two_then_four_growing_lower
example
    (u a r j b s i : Nat) (hu : u<2) (hr : r<2) (hb : b<2)
    (hQJ : j=lowDigit a u+lowDigit (2+9*u) r)
    (hJback : carry j s=b)
    (hJI : i=lowDigit j 0+lowDigit 4 b) : 5≤i :=
  Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.two_then_four_growing_lower u a r j b s i hu hr hb hQJ hJback hJI
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.two_then_four_growing_lower

#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_ninth_ports
#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_nine_impossible
#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.fourteen_tenth_at_most_four
#check @Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthScalar.two_then_four_growing_lower
