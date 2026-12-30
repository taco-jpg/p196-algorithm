import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightTenSevenSmall
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seven_rows : ∀ b c d : Fin 2,
    Terminal65ThirteenEightTenFifth.row66 7 1=[11,6,18,0,16] ∧
    Terminal65ThirteenEightTenFifth.row67 7 1 b=[11,8,15,9,7] ∧
    Terminal65ThirteenEightTenFifth.row68 7 1 b c=[3,18,10,9,15+c.val] ∧
    Terminal65ThirteenEightTenFifth.row69 7 1 b c d=[12,10,1,6+c.val] := by
  decide +kernel

theorem sixth66_image (m a : Nat) :
    (step 65 [5,13,8,10,7,m] a).getD 5 0=m%10+(m+a)%10 := by
  rfl

theorem sixth67_image (n b : Nat) :
    (step 66 [11,6,18,0,16,n] b).getD 5 0=
      (n+1)%10+(16+(n+b)/10)%10 := by
  rfl

theorem sixth68_image (l c : Nat) :
    (step 67 [11,8,15,9,7,l] c).getD 5 0=l%10+(l+c)%10 := by
  rfl

theorem fifth69_image (c z d : Nat) :
    (step 68 [3,18,10,9,15+c,z] d).getD 4 0=
      (z+(15+c+1)/10)%10+(15+c+(z+d)/10)%10 := by
  rfl

theorem bounded_ports
    (m n l z v A B C D c : Nat)
    (upper : m≤12)
    (ab : A≤1) (bb : B≤1) (cb : C≤1) (db : D≤1)
    (source_cut : (m+A)/10=1)
    (image66 : n=m%10+(m+A)%10)
    (image67 : l=(n+1)%10+(16+(n+B)/10)%10)
    (same67 : c=(l+C)/10)
    (image68 : z=l%10+(l+C)%10)
    (image69 : v=(z+1)%10+(15+c+(z+D)/10)%10) :
    (c=0 ∧ 9≤v ∧ v≤15) ∨ (c=1 ∧ 6≤v ∧ v≤12) := by
  have nrange : n=9 ∨ n≤5 := by omega
  have lrange : 6≤l ∧ l≤12 := by
    rcases nrange with h | h <;> omega
  have cbit : c≤1 := by omega
  by_cases czero : c=0
  · have zrange : 12≤z ∧ z≤18 := by omega
    left
    omega
  · have cone : c=1 := by omega
    have zrange : z=9 ∨ z≤5 := by omega
    right
    rcases zrange with h | h <;> omega

#print axioms seven_rows
#print axioms sixth66_image
#print axioms sixth67_image
#print axioms sixth68_image
#print axioms fifth69_image
#print axioms bounded_ports
end W20ScalarT240.Terminal65ThirteenEightTenSevenSmall
