import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackwardAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveFifteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eighth54_high_lower (t m q : Nat)
    (ht : t=2 ∨ t=11) (hm : m≤18) (hq : q≤1)
    (image : 11=(m+(t+1)/10)%10+(t+(m+q)/10)%10) :
    8≤(m+q)%10 := by
  have carry : (m+q)/10≤1 := by omega
  rcases ht with rfl | rfl
  · change 11=m%10+(2+(m+q)/10)%10 at image
    have high : (2+(m+q)/10)%10=2+(m+q)/10 := by omega
    rw [high] at image
    omega
  · change 11=(m+1)%10+(11+(m+q)/10)%10 at image
    have high : (11+(m+q)/10)%10=1+(m+q)/10 := by omega
    rw [high] at image
    omega

theorem coordinate55_ninth (z a : Nat) :
    ((step 55 [7,6,3,5,8,6,3,11,z] a).take 9).getD 8 0=
      (z+1)%10+(z+a)%10 := by rfl

theorem coordinate56_eighth (v b : Nat) :
    ((step 56 [14,12,6,10,16,12,7,2,v] b).take 8).getD 7 0=
      v%10+(2+(v+b)/10)%10 := by rfl

theorem low_ninth_pair_excluded (z a v b w c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (lower : 8≤z) (gate55 : (z+a)/10=0)
    (image56 : v=(z+1)%10+(z+a)%10)
    (image57 : w=v%10+(2+(v+b)/10)%10)
    (gate57 : (w+c)/10=0) : False := by
  have cases : (z=8 ∧ a=0) ∨ (z=8 ∧ a=1) ∨ (z=9 ∧ a=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change v=17 at image56
    subst v
    have quotient : (17+b)/10=1 := by omega
    rw [quotient] at image57
    change w=10 at image57
    omega
  · change v=18 at image56
    subst v
    have quotient : (18+b)/10=1 := by omega
    rw [quotient] at image57
    change w=11 at image57
    omega
  · change v=9 at image56
    subst v
    have quotient : (9+b)/10≤1 := by omega
    have remainder : (2+(9+b)/10)%10=2+(9+b)/10 := by omega
    rw [remainder] at image57
    change w=9+(2+(9+b)/10) at image57
    omega

#print axioms eighth54_high_lower
#print axioms coordinate55_ninth
#print axioms coordinate56_eighth
#print axioms low_ninth_pair_excluded
end W20ScalarT240.Terminal56SixSixteenTwelveFifteenClosed
