import P196.Actual196C2BOneHNineZeroReturnEighthScalar

open Actual196C2BOneHNineOuterSeventhScalar
open Actual196C2BOneHNineZeroReturnEighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (f A E D S va ve vd e z : Nat)
    (_hf : f≤9) (_hve : ve<2) (_hvd : vd<2)
    (_hA : A=f%10+9)
    (_hbackA : (A+va)/10=0)
    (_hE : E=(A+1)%10+(A+va)%10)
    (_hbackE : (E+ve)/10=e)
    (_hD : D=E%10+(E+ve)%10)
    (_hbackD : (D+vd)/10=z)
    (_hS : S=D%10+(D+vd)%10),
    f=0 ∧ A=9 ∧ va=0 ∧ E=9 ∧ ve=e ∧ 1≤e+z ∧
      ((e=0 ∧ z=1 ∧ D=18 ∧ S=16+vd) ∨
       (e=1 ∧ D=9 ∧ vd=z ∧
         ((z=0 ∧ S=18) ∨ (z=1 ∧ S=9)))) :=
  Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_outer_eighth

#check Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_outer_eighth
#print axioms Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_outer_eighth

example : ∀ (h u q p f a b c : Nat)
    (_hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=9)
    (_ha : a<2) (_hb : b<2) (_hc : c<2)
    (_hu : u=(h+1)%10+5)
    (_hbackU : (u+a)/10=0)
    (_hq : q=u%10+(u+a)%10)
    (_hbackQ : (q+b)/10=1)
    (_hp : p=(q+1)%10+(q+b)%10)
    (_hbackP : (p+c)/10=1)
    (_hf : f=p%10+(p+c)%10)
    (_hf0 : f=0),
    h=1 ∧ u=7 ∧ a=0 ∧ q=14 ∧ b=1 ∧ p=10 ∧ c=0 :=
  Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_inner_eighth

#check Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_inner_eighth
#print axioms Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_inner_eighth

example : ∀ (c d a b g e z v w : Nat)
    (_hz : z<2)
    (_hcase : HNineOuterSeventhCases c d a b g e z v w)
    (_hw : w=2),
    c=1 ∧ d=0 ∧ a=0 ∧ b=0 ∧ g=0 ∧ e=0 ∧ z=0 ∧ v=7 :=
  Actual196C2BOneHNineZeroReturnEighthScalar.seventh_two_selects_zero_return

#check Actual196C2BOneHNineZeroReturnEighthScalar.seventh_two_selects_zero_return
#print axioms Actual196C2BOneHNineZeroReturnEighthScalar.seventh_two_selects_zero_return

#check @Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_outer_eighth
#check @Actual196C2BOneHNineZeroReturnEighthScalar.zero_return_inner_eighth
#check @Actual196C2BOneHNineZeroReturnEighthScalar.seventh_two_selects_zero_return
