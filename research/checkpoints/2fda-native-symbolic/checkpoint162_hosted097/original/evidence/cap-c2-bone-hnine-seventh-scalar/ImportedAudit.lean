import P196.Actual196C2BOneInnerNineSeventhScalar


open Actual196C2BOneInnerNineSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (f x y z v d r a b c : Nat)
    (_hf : f=1 ∨ f=2) (_hd : d<2) (_ha : a<2)
    (_hb : b<2) (_hc : c<2)
    (_hfr : (f+d)/10=r)
    (_hx : x=f%10+(4+r)%10)
    (_hxr : (x+a)/10=0)
    (_hy : y=x%10+(x+a)%10)
    (_hyr : (y+b)/10=1)
    (_hz : z=(y+1)%10+(y+b)%10)
    (_hzr : (z+c)/10=0)
    (_hv : v=(z+1)%10+(z+c)%10)
    (_hraw : v=7 ∨ v=8 ∨ v=9 ∨ v=16 ∨ v=17 ∨ v=18),
    a=1 :=
  Actual196C2BOneInnerNineSeventhScalar.outer_small_sixth_next_reverse_one

#check Actual196C2BOneInnerNineSeventhScalar.outer_small_sixth_next_reverse_one
#print axioms Actual196C2BOneInnerNineSeventhScalar.outer_small_sixth_next_reverse_one

example : ∀ (A B s w x y X : Nat)
    (_hA : A≤18) (_hB : B≤18)
    (_hs : s<2) (_hw : w<2) (_hx : x<2) (_hy : y<2)
    (_hbackA : (A+x)/10=w)
    (_hfive : 9=(A+s)%10+(4+9*s+w)%10)
    (_hbackB : (B+y)/10=x)
    (_hseven : X=(B+(A+s)/10)%10+(A+x)%10),
    A=5+9*w ∧ X≤15 ∧
    (X=15 → w=0 ∧ A=5 ∧ x=1 ∧ B=9 ∧ y=1 ∧
      (B+(A+s)/10)/10=0) :=
  Actual196C2BOneInnerNineSeventhScalar.nine_sixth_parent_seventh_bound

#check Actual196C2BOneInnerNineSeventhScalar.nine_sixth_parent_seventh_bound
#print axioms Actual196C2BOneInnerNineSeventhScalar.nine_sixth_parent_seventh_bound

example : ∀ (w y z p k f r A a b c d e : Nat)
    (_hwlo : 9≤w) (_hwhi : w≤15)
    (_ha : a<2) (_hb : b<2) (_hc : c<2) (_hd : d<2) (_he : e<2)
    (_hy : y=w%10)
    (_hya : (y+a)/10=0)
    (_hz : z=(y+1)%10+(y+a)%10)
    (_hzb : (z+b)/10=1)
    (_hp : p=(z+1)%10+(z+b)%10)
    (_hk : k=(p+c)/10)
    (_hf : f=p%10+(p+c)%10)
    (_hr : r=(f+d)/10)
    (_hA : A=f%10+(1+k+r)%10)
    (_hAe : (A+e)/10=1),
    w=15 ∧ y=5 ∧ a=0 ∧ z=11 ∧ b=1 ∧ p=4 ∧ k=0 ∧
    f=8+c ∧ r=c*d ∧ A=9+c+c*d ∧ A/10=c ∧ (c=0 → e=1) :=
  Actual196C2BOneInnerNineSeventhScalar.nine_seventh_coupled_columns

#check Actual196C2BOneInnerNineSeventhScalar.nine_seventh_coupled_columns
#print axioms Actual196C2BOneInnerNineSeventhScalar.nine_seventh_coupled_columns

example : ∀ (w u a : Nat) (_hw : w≤9) (_ha : a<2)
    (_hu : u=(w+1)%10+5)
    (_hr : (u+a)/10=0),
    (w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=9) ∧ 5≤u ∧ u≤9 :=
  Actual196C2BOneInnerNineSeventhScalar.nine_seventh_next_eighth_cases

#check Actual196C2BOneInnerNineSeventhScalar.nine_seventh_next_eighth_cases
#print axioms Actual196C2BOneInnerNineSeventhScalar.nine_seventh_next_eighth_cases

#check @Actual196C2BOneInnerNineSeventhScalar.outer_small_sixth_next_reverse_one
#check @Actual196C2BOneInnerNineSeventhScalar.nine_sixth_parent_seventh_bound
#check @Actual196C2BOneInnerNineSeventhScalar.nine_seventh_coupled_columns
#check @Actual196C2BOneInnerNineSeventhScalar.nine_seventh_next_eighth_cases
