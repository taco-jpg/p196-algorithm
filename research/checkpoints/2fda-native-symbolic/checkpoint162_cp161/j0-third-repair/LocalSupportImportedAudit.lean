import P196.Actual196C2BOneJZeroCaseThreeLocalSupport

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : prefixPredecessors [10,3,13,0,15,13] =
      [[5,1,16,9,17,6]] :=
  Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_zero_predecessors

#check Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_zero_predecessors
#print axioms Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_zero_predecessors

example : prefixPredecessors [10,3,13,0,15,14] =
      [[5,1,16,9,17,6]] :=
  Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_one_predecessors

#check Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_one_predecessors
#print axioms Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_first_one_predecessors

example : prefixPredecessors [5,1,16,9,17,6] =
      [[2,10,17,14,8,3]] :=
  Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_second_predecessors

#check Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_second_predecessors
#print axioms Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_second_predecessors

example : prefixPredecessors [2,10,17,14,8,3] =
      [[1,5,8,17,3,11],[11,8,9,5,3,0],[11,8,9,5,12,0],[11,8,9,5,12,9],[11,8,18,5,3,0],[11,8,18,5,12,0],[11,8,18,5,12,9],[11,8,18,14,3,0],[11,8,18,14,12,0],[11,8,18,14,12,9],[11,17,18,5,3,0],[11,17,18,5,12,0],[11,17,18,5,12,9],[11,17,18,14,3,0],[11,17,18,14,12,0],[11,17,18,14,12,9]] :=
  Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_third_predecessors

#check Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_third_predecessors
#print axioms Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_third_predecessors

example : ∀ (x y z w o alpha beta gamma delta v m : Nat)
    (_hxbound : x<19) (_halpha : alpha<2) (_hbeta : beta<2)
    (_hgamma : gamma<2) (_hdelta : delta<2)
    (_hxr : (x+alpha)/10=1)
    (_hy : y=(x+1)%10)
    (_hyr : (y+beta)/10=0)
    (_hz : z=y%10+(y+beta)%10)
    (_hzr : (z+gamma)/10=v)
    (_hw : w=z%10+(z+gamma)%10)
    (_hwr : (w+delta)/10=m)
    (_ho : o=(w+1)%10+(13+v+m)%10)
    (_hosmall : o≤9),
  9≤x ∧ x≤17 :=
  Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_seventh_scalar_bound

#check Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_seventh_scalar_bound
#print axioms Actual196C2BOneJZeroCaseThreeLocalSupport.case_three_seventh_scalar_bound

