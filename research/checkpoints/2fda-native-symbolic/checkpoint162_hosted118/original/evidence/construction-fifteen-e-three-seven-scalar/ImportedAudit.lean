import P196.Actual196FirstGrowingFifteenEThreeSevenScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open SevenColumn
open Actual196FirstGrowingFifteenEThreeSevenScalar

example
    (i h r v : Nat) (hi : i<2) (hr : r<2)
    (hem : h=lowDigit 7 1+lowDigit 7 i)
    (hrev : carry h r=v) : h=15+i ∧ v=1 := by
  exact Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_first_port i h r v hi hr hem hrev

example
    (h g f i r s t v w : Nat)
    (hi : i<2) (hr : r<2) (hs : s<2) (ht : t<2)
    (hh : h=15+i)
    (hHG : g=lowDigit h 0+lowDigit h r)
    (hGr : carry g s=v)
    (hGF : f=lowDigit g 0+lowDigit g s)
    (hFr : carry f t=w) :
    v=1 ∧ w=0 ∧ g=10+2*i+r ∧ f=4*i+2*r+s := by
  exact Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_later_ports h g f i r s t v w hi hr hs ht hh hHG hGr hGF hFr

example
    (f e a p c er ar pr cr : Nat)
    (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hF : f=lowDigit 8 0+lowDigit 8 1)
    (hE : e=lowDigit f 1+lowDigit f 0)
    (hA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hC : c=lowDigit p 0+lowDigit 7 (carry p pr))
    (hCr : carry c cr=1) : False := by
  exact Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_terminal_impossible f e a p c er ar pr cr her har hpr hcr hF hE hA hP hC hCr

#print axioms Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_first_port
#print axioms Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_later_ports
#print axioms Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_terminal_impossible

#check @Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_first_port
#check @Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_later_ports
#check @Actual196FirstGrowingFifteenEThreeSevenScalar.e_three_seven_terminal_impossible
