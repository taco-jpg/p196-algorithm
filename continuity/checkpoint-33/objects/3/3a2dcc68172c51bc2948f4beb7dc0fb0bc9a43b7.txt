import P196.Actual196FirstGrowingFifteenEThreeEightScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open SevenColumn
open Actual196FirstGrowingFifteenEThreeSevenScalar
open Actual196FirstGrowingFifteenEThreeEightScalar

example
    (i h r u : Nat) (hi : i<2) (hr : r<2)
    (hIH : h=lowDigit 8 1+lowDigit 8 i)
    (hHr : carry h r=u) : h=17+i ∧ u=1 := by
  exact Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_first_port i h r u hi hr hIH hHr

example
    (i h r g s f u v : Nat)
    (hi : i<2) (hr : r<2) (hs : s<2)
    (hIH : h=lowDigit 8 1+lowDigit 8 i)
    (hHr : carry h r=u)
    (hHG : g=lowDigit h 0+lowDigit h r)
    (hGr : carry g s=v)
    (hGF : f=lowDigit g 0+lowDigit g s) :
    h=17+i ∧ u=1 ∧ g=14+2*i+r ∧ v=1 ∧
      f=8+4*i+2*r+s ∧ f≤15 := by
  exact Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_first_ports i h r g s f u v hi hr hs hIH hHr hHG hGr hGF

example
    (f e a p c fb er ar pr cr : Nat)
    (hfb : fb<2) (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hF : f=lowDigit 8 0+lowDigit 8 1)
    (hE : e=lowDigit f 1+lowDigit f fb)
    (hA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hC : c=lowDigit p 0+lowDigit 7 (carry p pr))
    (hCr : carry c cr=1) :
    fb=1 ∧ e=16 ∧ a=10 ∧ p=2 ∧ c=9 ∧ cr=1 := by
  exact Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_terminal_seventh f e a p c fb er ar pr cr hfb her har hpr hcr hF hE hA hP hC hCr

example
    (f e a p c fr er ar pr cr : Nat)
    (hf : f≤15) (hfr : fr<2) (her : er<2) (har : ar<2)
    (hpr : pr<2) (hcr : cr<2)
    (hFr : carry f fr=1)
    (hE : e=lowDigit f 1+lowDigit f fr)
    (hA : a=lowDigit e 1+lowDigit 16 (carry e er))
    (hP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hC : c=lowDigit p 0+lowDigit 2 (carry p pr))
    (hCr : carry c cr=1) : e≤12 ∧ 6≤a ∧ a≤15 ∧ p≤9 ∧ 9≤c ∧ c≤12 := by
  exact Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_terminal_eighth_bound f e a p c fr er ar pr cr hf hfr her har hpr hcr hFr hE hA hP hC hCr

example
    (x b d cr br dr rb rd : Nat)
    (hx : x=10 ∨ x=11) (hcr : cr<2) (hbr : br<2) (hdr : dr<2)
    (hB : b=lowDigit x 0+lowDigit x cr) (hBr : carry b br=rb)
    (hD : d=lowDigit b 1+lowDigit b br) (hDr : carry d dr=rd) :
    rb=0 ∧ rd=0 := by
  exact Actual196FirstGrowingFifteenEThreeEightScalar.middle_two_nongrowing_reverse_zero x b d cr br dr rb rd hx hcr hbr hdr hB hBr hD hDr

example
    (x b cr br rb : Nat) (hx : 10≤x) (hx12 : x≤12)
    (hcr : cr<2) (hbr : br<2)
    (hB : b=lowDigit x 0+lowDigit x cr) (hBr : carry b br=rb) : rb=0 := by
  exact Actual196FirstGrowingFifteenEThreeEightScalar.ten_twelve_nongrowing_reverse_zero x b cr br rb hx hx12 hcr hbr hB hBr

#print axioms Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_first_port
#print axioms Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_first_ports
#print axioms Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_terminal_seventh
#print axioms Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_terminal_eighth_bound
#print axioms Actual196FirstGrowingFifteenEThreeEightScalar.middle_two_nongrowing_reverse_zero
#print axioms Actual196FirstGrowingFifteenEThreeEightScalar.ten_twelve_nongrowing_reverse_zero

#check @Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_first_port
#check @Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_first_ports
#check @Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_terminal_seventh
#check @Actual196FirstGrowingFifteenEThreeEightScalar.e_three_eight_terminal_eighth_bound
#check @Actual196FirstGrowingFifteenEThreeEightScalar.middle_two_nongrowing_reverse_zero
#check @Actual196FirstGrowingFifteenEThreeEightScalar.ten_twelve_nongrowing_reverse_zero
