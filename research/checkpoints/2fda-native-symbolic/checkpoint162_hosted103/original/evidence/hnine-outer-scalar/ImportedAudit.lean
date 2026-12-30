import P196.Actual196C2BOneHNineOuterSeventhScalar


open Actual196C2BOneHNineOuterSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (b g y z v : Nat) (_hb : b<2) (_hg : g<2)
    (_hy : y=11)
    (_hz : z=(y+1)%10+(y+b)%10)
    (_hv : v=(z+1)%10+(z+g)%10)
    (_hraw : v=7 ∨ v=8 ∨ v=9 ∨ v=16 ∨ v=17 ∨ v=18),
    z=3+b ∧ v=7+2*b+g ∧ b+g≤1 ∧
      (v=7 ∨ v=8 ∨ v=9) :=
  Actual196C2BOneHNineOuterSeventhScalar.outer_sixth_small_columns

#check Actual196C2BOneHNineOuterSeventhScalar.outer_sixth_small_columns
#print axioms Actual196C2BOneHNineOuterSeventhScalar.outer_sixth_small_columns

example : ∀ (c d a b g e z y x v w : Nat)
    (_hc : c<2) (_hd : d<2) (_ha : a<2)
    (_hb : b<2) (_hg : g<2) (_he : e<2) (_hz : z<2)
    (_hsmall : b+g≤1)
    (_hv : v=7+2*b+g)
    (_hc0 : c=0 → a=1)
    (_hcd : c=1 → d=1 → a=0)
    (_hy : y=(9+c+c*d)%10+(9+c+c*d+a)%10)
    (_hby : (y+e)/10=b)
    (_hx : x=(y+1)%10+(y+e)%10)
    (_hgx : (x+z)/10=g)
    (_hw : w=x%10+(x+z)%10),
    HNineOuterSeventhCases c d a b g e z v w :=
  Actual196C2BOneHNineOuterSeventhScalar.outer_seventh_correlated_cases

#check Actual196C2BOneHNineOuterSeventhScalar.outer_seventh_correlated_cases
#print axioms Actual196C2BOneHNineOuterSeventhScalar.outer_seventh_correlated_cases

#check @Actual196C2BOneHNineOuterSeventhScalar.outer_sixth_small_columns
#check @Actual196C2BOneHNineOuterSeventhScalar.outer_seventh_correlated_cases
