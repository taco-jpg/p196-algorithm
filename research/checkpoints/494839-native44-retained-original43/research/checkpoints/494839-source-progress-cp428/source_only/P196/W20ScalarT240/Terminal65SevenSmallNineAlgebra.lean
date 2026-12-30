import P196.W20ScalarT240.Terminal65ThirteenEightTenSevenSmallAlgebra

namespace W20ScalarT240.Terminal65SevenSmallNine
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source_ports
    (m n l z A B C D : Nat)
    (upper : m≤12) (ab : A≤1) (bb : B≤1) (cb : C≤1) (db : D≤1)
    (source_cut : (m+A)/10=1)
    (image66 : n=m%10+(m+A)%10)
    (image67 : l=(n+1)%10+(16+(n+B)/10)%10)
    (cut67 : (l+C)/10=0)
    (image68 : z=l%10+(l+C)%10)
    (image69 : 9=(z+1)%10+(15+(z+D)/10)%10) :
    m=9 ∧ A=1 ∧ n=9 ∧ B=0 ∧ l=6 ∧ C=0 ∧ z=12 := by
  have nrange : n=9 ∨ n≤5 := by omega
  have lrange : 6≤l ∧ l≤12 := by
    rcases nrange with h | h <;> omega
  have zrange : 12≤z ∧ z≤18 := by omega
  rcases nrange with hn | hn <;> omega

theorem seventh67_image (r a : Nat) :
    (step 66 [11,6,18,0,16,9,r] a).getD 6 0=
      (r+1)%10+(9+(r+a)/10)%10 := by
  rfl

theorem seventh68_image (s b : Nat) :
    (step 67 [11,8,15,9,7,6,s] b).getD 6 0=
      s%10+(s+b)%10 := by
  rfl

theorem sixth69_image (t d : Nat) :
    (step 68 [3,18,10,9,15,12,t] d).getD 5 0=
      (t+1)%10+(12+(t+d)/10)%10 := by
  rfl

theorem next_column
    (r s t v a b d : Nat)
    (ab : a≤1) (bb : b≤1) (db : d≤1)
    (cut66 : (r+a)/10=0)
    (image67 : s=(r+1)%10+(9+(r+a)/10)%10)
    (cut67 : (s+b)/10=0)
    (image68 : t=s%10+(s+b)%10)
    (image69 : v=(t+1)%10+(12+(t+d)/10)%10) :
    r=9 ∧ a=0 ∧ s=9 ∧ b=0 ∧ t=18 ∧ v=12 := by
  omega

#print axioms source_ports
#print axioms seventh67_image
#print axioms seventh68_image
#print axioms sixth69_image
#print axioms next_column
end W20ScalarT240.Terminal65SevenSmallNine
