import P196.Actual196HeadEighteenFirstCaseNinthScalar

open SevenColumn
open Actual196HeadEighteenFirstCaseNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (A Q J I k m n : Nat) (_hm : m<2)
    (_hA : carry A n=0)
    (_hQ : Q=lowDigit A 1+9)
    (_hJ : J=lowDigit Q 0+5)
    (_hI : I=lowDigit J 1+k)
    (_hK : carry J m=k)
    (_hvalues : I=1 ∨ I=2 ∨ I=3 ∨ I=4 ∨ I=9),
  3≤A ∧ A≤7 ∧ Q=A+10 ∧ J=A+5 ∧
    ((A=3 ∧ k=0 ∧ I=9) ∨
     (A=4 ∧ k=1 ∧ I=1) ∨
     (5≤A ∧ A≤7 ∧ k=1 ∧ I+3=A)) :=
  Actual196HeadEighteenFirstCaseNinthScalar.first_case_positive_ninth_bounds

#check Actual196HeadEighteenFirstCaseNinthScalar.first_case_positive_ninth_bounds
#print axioms Actual196HeadEighteenFirstCaseNinthScalar.first_case_positive_ninth_bounds


#check @Actual196HeadEighteenFirstCaseNinthScalar.first_case_positive_ninth_bounds
