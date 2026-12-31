import P196.Actual196HeadEighteenFirstCaseNinthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196CommonSourceHeadEighteenSelectedPorts
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196HeadEighteenFirstCaseNinthScalar
open Actual196HeadEighteenFirstCaseNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (R K L M c d a b x y z v w nr e f g o u : Nat)
    (r q j i : Nat → Nat)
    (_hports : HeadEighteenSelectedEightFrame R K c d r q x y z v w nr e f g o u)
    (_hR : 15≤R)
    (_hqframe : CommonGrowingEightFrame K q a b c d e f g)
    (_hj : Admissible L j) (_hKL : K+1=L) (_hLM : L+1=M)
    (_hqg : DecimalDigits.carry q K=1)
    (_hqj : ∀ k, k<L → nextColumns q K k=j k)
    (_hjg : DecimalDigits.carry j L=1)
    (_hji : ∀ k, k<M → nextColumns j L k=i k)
    (_hj7 : j 7=10) (_hjlo8 : DecimalDigits.carry j 8=1)
    (_hvalues : i 8=1 ∨ i 8=2 ∨ i 8=3 ∨ i 8=4 ∨ i 8=9)
    (_hc : c=0) (_hd : d=0) (_hf : f=0),
  17≤R ∧ 3≤r 8 ∧ r 8≤7 ∧ q 8=r 8+10 ∧ j 8=r 8+5 ∧
    ((r 8=3 ∧ DecimalDigits.carry j (L-8)=0 ∧ i 8=9) ∨
     (r 8=4 ∧ DecimalDigits.carry j (L-8)=1 ∧ i 8=1) ∨
     (5≤r 8 ∧ r 8≤7 ∧ DecimalDigits.carry j (L-8)=1 ∧ i 8+3=r 8)) ∧
    (R=17 → r 8=4 ∨ r 8=6) :=
  Actual196HeadEighteenFirstCaseNinthCoupling.head_eighteen_first_case_positive_ninth

#check Actual196HeadEighteenFirstCaseNinthCoupling.head_eighteen_first_case_positive_ninth
#print axioms Actual196HeadEighteenFirstCaseNinthCoupling.head_eighteen_first_case_positive_ninth


#check @Actual196HeadEighteenFirstCaseNinthCoupling.head_eighteen_first_case_positive_ninth
