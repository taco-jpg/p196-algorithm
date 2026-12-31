import P196.Actual196FirstGrowingFifteenEThreePortsScalar

open SevenColumn
open Actual196FirstGrowingFifteenEThreePortsScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (i h g f e a p c ir hr gr fr er ar pr : Nat)
    (_hhr : hr<2) (_hgr : gr<2) (_hfr : fr<2)
    (_her : er<2) (_har : ar<2) (_hpr : pr<2)
    (_hselected : (i=10 ∧ ir=0) ∨ (i=11 ∧ ir=1))
    (_hGr : carry g gr=0) (_hFr : carry f fr=1)
    (_hIH : h=lowDigit i 1+lowDigit i ir)
    (_hHG : g=lowDigit h 1+lowDigit h hr)
    (_hGF : f=lowDigit g 0+lowDigit g gr)
    (_hFE : e=lowDigit f 1+lowDigit f fr)
    (_hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (_hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (_hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)), c=10 ∨ c=11 :=
  @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_reverse_terminal_fields

#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_reverse_terminal_fields
#print axioms Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_reverse_terminal_fields

example : ∀ (i j q f g r : Nat)
    (_hi : i=10 ∨ i=11) (_hf : f<2) (_hr : r<2) (_hq : q≤15)
    (_hem : j=lowDigit q 0+lowDigit 5 f)
    (_hrev : carry q r=f)
    (_hc : (4≤j ∧ j≤7 ∧ g=0 ∧ i=j+7) ∨
      (11≤j ∧ j≤15 ∧ g=1 ∧ i=j-2)), f=0 ∧ g=1 ∧ q=i-3 ∧ j=i+2 ∧ carry q 0=0 ∧ carry j 0=1 :=
  @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_two_growing_ports

#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_two_growing_ports
#print axioms Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_two_growing_ports

example : ∀ (j i h jr ir hr oldhr : Nat)
    (_hjr : jr<2) (_hir : ir<2) (_hhr : hr<2)
    (_hJI : i=lowDigit j 1+lowDigit 12 jr)
    (_hIr : carry i ir=1)
    (_hIH : h=lowDigit i 1+lowDigit i ir)
    (_hHr : carry h hr=oldhr), i≤12 ∧ h≤6 ∧ oldhr=0 :=
  @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_following_fields

#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_following_fields
#print axioms Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_following_fields

example : ∀ (h g f e a p c gr fr er ar pr : Nat)
    (_hgr : gr<2) (_hfr : fr<2) (_her : er<2) (_har : ar<2) (_hpr : pr<2)
    (_hIH : h=lowDigit 10 1+lowDigit 10 1)
    (_hHG : g=lowDigit h 1+lowDigit h 0)
    (_hGF : f=lowDigit g 0+lowDigit g gr)
    (_hFE : e=lowDigit f 1+lowDigit f fr)
    (_hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (_hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (_hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)), h=2 ∧ g=5 ∧ f=10+gr ∧ e=1+2*gr+fr ∧
      a=4+2*gr+fr ∧ p=5+2*gr+fr ∧ c=12+2*gr+fr :=
  @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_tail_fields

#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_tail_fields
#print axioms Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_tail_fields

#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_reverse_terminal_fields
#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_two_growing_ports
#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_following_fields
#check @Actual196FirstGrowingFifteenEThreePortsScalar.fifteen_e_three_ten_tail_fields
