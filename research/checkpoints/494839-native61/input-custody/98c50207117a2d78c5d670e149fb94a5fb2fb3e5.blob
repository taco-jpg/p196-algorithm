import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69NineSeventhSevenExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem image69 (a : Nat) (ha : a≤1) :
    (step 69 [12,10,1,2,11,9,7] a).getD 6 0=15+a := by
  change 8+(7+a)%10=15+a
  have small : 7+a<10 := by omega
  rw [Nat.mod_eq_of_lt small]
  omega

theorem image70 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    (step 70 [5,1,3,5,2,9,15+a] b).getD 6 0=5+a := by
  change (15+a)%10+(9+(15+a+b)/10)%10=5+a
  have quotient : (15+a+b)/10=1 := by omega
  rw [quotient]
  change (15+a)%10+0=5+a
  omega

theorem image71 (a c : Nat) (ha : a≤1) (hc : c≤1) :
    (step 71 [13,6,4,8,7,12,5+a] c).getD 6 0=11+2*a+c := by
  change (5+a+1)%10+(5+a+c)%10=11+2*a+c
  have left_small : 5+a+1<10 := by omega
  have right_small : 5+a+c<10 := by omega
  rw [Nat.mod_eq_of_lt left_small,Nat.mod_eq_of_lt right_small]
  omega

theorem predecessor_excluded (a c p : Nat) (ha : a≤1) (hc : c≤1)
    (image : p=11+2*a+c) (cover : p∈[6,8,9,15,17,18]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cover
  omega

#print axioms image69
#print axioms image70
#print axioms image71
#print axioms predecessor_excluded
end W20ScalarT240.Terminal69NineSeventhSevenExcluded
