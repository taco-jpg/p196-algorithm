import P196.Actual196C2BOneJZeroFirstGrowingNinePortScalar

open SevenColumn
open Actual196C2BOneJZeroFirstGrowingNinePortScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (H G F E A P C iR hR fR eR aR pR cR : Nat)
    (_hiR : iR<2) (_hhR : hR<2) (_hfR : fR<2)
    (_heR : eR<2) (_haR : aR<2) (_hpR : pR<2) (_hcR : cR<2)
    (_hIH : H=lowDigit 16 1+lowDigit 16 iR)
    (_hHrev : carry H hR=1)
    (_hHG : G=lowDigit H 1+lowDigit H hR)
    (_hGrev : carry G 0=0)
    (_hGF : F=lowDigit G 1+lowDigit G 0)
    (_hFrev : carry F fR=1)
    (_hFE : E=lowDigit F 0+lowDigit F fR)
    (_hEA : A=lowDigit E 1+lowDigit 16 (carry E eR))
    (_hAP : P=lowDigit A 0+lowDigit 6 (carry A aR))
    (_hPC : C=lowDigit P 1+lowDigit 11 (carry P pR))
    (_hCrev : carry C cR=1),
  iR=0 ∧ hR=0 ∧ H=13 ∧ G=7 ∧ F=15 ∧ fR=1 ∧
      E=11 ∧ A=9 ∧ aR=1 ∧ P=16 ∧ C=9 ∧ cR=1 :=
  Actual196C2BOneJZeroFirstGrowingNinePortScalar.first_growing_sixteen_zero_port_shapes

#check Actual196C2BOneJZeroFirstGrowingNinePortScalar.first_growing_sixteen_zero_port_shapes
#print axioms Actual196C2BOneJZeroFirstGrowingNinePortScalar.first_growing_sixteen_zero_port_shapes

