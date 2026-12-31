import P196.Actual196FirstGrowingOneSixteenFourteenScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (D R S b d n : Nat)
    (hb : b<2) (hd : d<2) (hn : n<2)
    (hD : D=lowDigit 17 1+lowDigit 17 b)
    (hR : R=lowDigit D 0+lowDigit D d)
    (hS : S=lowDigit R 0+lowDigit 4 (carry R n))
    (hterminal : S=7 ∨ S=8) :
    b=1 ∧ D=16 ∧ R=12+d ∧ S=7+d := by
  exact Actual196FirstGrowingOneSixteenFourteenScalar.one_original_fifth_reverse_one D R S b d n hb hd hn hD hR hS hterminal

example
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hp : p≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hIH : h=lowDigit 16 1+lowDigit 16 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 17 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 7 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 12 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    h=14 ∧ g=9 ∧ f=0 ∧ e=0 ∧ a=8 ∧ p=15 ∧ c=9 ∧ b=9 ∧
      ir=1 ∧ hr=0 ∧ gr=1 ∧ fr=0 ∧ cr=1 ∧ br=1 := by
  exact Actual196FirstGrowingOneSixteenFourteenScalar.one_sixteen_sixth_values h g f e a p c b ir hr gr fr er ar pr cr br hp hir hhr hgr hfr her har hpr hcr hbr hIH hHG hGback hGF hFE hEA hAP hPC hCback hCB hBback

example
    (h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hIH : h=lowDigit 14 1+lowDigit 14 ir)
    (hHback : carry h hr=0)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 0 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 15 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 0+lowDigit c cr)
    (hBback : carry b br=1) :
    h=9 ∧ g=9 ∧ f=0 ∧ e=0 ∧ a=0 ∧ p=8 ∧ c=14 ∧ b=9 ∧
      ir=0 ∧ hr=0 ∧ gr=1 ∧ fr=0 ∧ cr=1 ∧ br=1 := by
  exact Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_seventh_values h g f e a p c b ir hr gr fr er ar pr cr br hir hhr hgr hfr her har hpr hcr hbr hIH hHback hHG hGback hGF hFE hEA hAP hPC hCback hCB hBback

example
    (i h g f e a p c b ir hr gr fr er ar pr cr br : Nat)
    (hi : 5≤i)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hcr : cr<2) (hbr : br<2)
    (hIback : carry i ir=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHback : carry h hr=0)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGback : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 0 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 0 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 8 (carry p pr))
    (hCback : carry c cr=1)
    (hCB : b=lowDigit c 1+lowDigit c cr)
    (hBback : carry b br=1) : False := by
  exact Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_eighth_impossible i h g f e a p c b ir hr gr fr er ar pr cr br hi hir hhr hgr hfr her har hpr hcr hbr hIback hIH hHback hHG hGback hGF hFE hEA hAP hPC hCback hCB hBback

#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_original_fifth_reverse_one
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_original_fifth_reverse_one

#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_sixteen_sixth_values
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_sixteen_sixth_values

#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_seventh_values
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_seventh_values

#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_eighth_impossible
#print axioms Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_eighth_impossible


#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_original_fifth_reverse_one
#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_sixteen_sixth_values
#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_seventh_values
#check @Actual196FirstGrowingOneSixteenFourteenScalar.one_fourteen_eighth_impossible
