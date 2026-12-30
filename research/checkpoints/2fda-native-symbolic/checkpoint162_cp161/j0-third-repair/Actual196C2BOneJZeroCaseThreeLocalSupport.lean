import P196.Agent104P620Witness.PrefixInverse

/-!
The four exact local predecessor equalities and scalar implication formerly
inside the unaccepted 9890 actual module are isolated here. Every literal and
the scalar proof are retained. No inverse search or accepted proof is repeated.
The original 093 termination did not identify an expensive declaration.
-/
namespace Actual196C2BOneJZeroCaseThreeLocalSupport

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem case_three_first_zero_predecessors :
    prefixPredecessors [10,3,13,0,15,13] =
      [[5,1,16,9,17,6]] := by
  decide +kernel

theorem case_three_first_one_predecessors :
    prefixPredecessors [10,3,13,0,15,14] =
      [[5,1,16,9,17,6]] := by
  decide +kernel

theorem case_three_second_predecessors :
    prefixPredecessors [5,1,16,9,17,6] =
      [[2,10,17,14,8,3]] := by
  decide +kernel

theorem case_three_third_predecessors :
    prefixPredecessors [2,10,17,14,8,3] =
      [[1,5,8,17,3,11],[11,8,9,5,3,0],[11,8,9,5,12,0],[11,8,9,5,12,9],[11,8,18,5,3,0],[11,8,18,5,12,0],[11,8,18,5,12,9],[11,8,18,14,3,0],[11,8,18,14,12,0],[11,8,18,14,12,9],[11,17,18,5,3,0],[11,17,18,5,12,0],[11,17,18,5,12,9],[11,17,18,14,3,0],[11,17,18,14,12,0],[11,17,18,14,12,9]] := by
  decide +kernel

theorem case_three_seventh_scalar_bound
    (x y z w o alpha beta gamma delta v m : Nat)
    (hxbound : x<19) (halpha : alpha<2) (_hbeta : beta<2)
    (hgamma : gamma<2) (hdelta : delta<2)
    (hxr : (x+alpha)/10=1)
    (hy : y=(x+1)%10)
    (hyr : (y+beta)/10=0)
    (hz : z=y%10+(y+beta)%10)
    (hzr : (z+gamma)/10=v)
    (hw : w=z%10+(z+gamma)%10)
    (hwr : (w+delta)/10=m)
    (ho : o=(w+1)%10+(13+v+m)%10)
    (hosmall : o≤9) : 9≤x ∧ x≤17 := by
  have hxlow : 9≤x := by omega
  refine ⟨hxlow,?_⟩
  by_cases hsmall : x≤17
  · exact hsmall
  · exfalso
    have hx18 : x=18 := by omega
    have hy9 : y=9 := by
      simpa only [hx18,Nat.reduceAdd,Nat.reduceMod] using hy
    have hb0 : beta=0 := by
      rw [hy9] at hyr
      omega
    have hz18 : z=18 := by
      simpa only [hy9,hb0,Nat.reduceAdd,Nat.reduceMod] using hz
    have hv1 : v=1 := by
      rw [hz18] at hzr
      omega
    have hzmod : (18+gamma)%10=8+gamma := by omega
    have hwform : w=16+gamma := by
      rw [hz18,hzmod] at hw
      change w=8+(8+gamma) at hw
      omega
    have hm1 : m=1 := by
      rw [hwform] at hwr
      omega
    have hwmod : (w+1)%10=7+gamma := by omega
    have hdelay : (13+v+m)%10=5 := by
      rw [hv1,hm1]
    rw [hwmod,hdelay] at ho
    omega

#print axioms case_three_first_zero_predecessors
#print axioms case_three_first_one_predecessors
#print axioms case_three_second_predecessors
#print axioms case_three_third_predecessors
#print axioms case_three_seventh_scalar_bound

end Actual196C2BOneJZeroCaseThreeLocalSupport
