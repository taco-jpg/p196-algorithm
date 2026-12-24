import Init

/-! Scalar consequence of the actual fifth-six, row-one-zero opening.
All carry inputs remain explicit; the physical adapter binds each one. -/
namespace UniformCapLeftTailDynamics.RootEightFifthSixLowArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem sixth_preimage (m a : Nat)
    (hm : m≤18) (ha : a≤1)
    (he : 9=6+(m+a)/10+m%10) : m=3 ∨ m=12 := by
  have hq : (m+a)/10≤1 := by omega
  by_cases hlt : m<10
  · have hr : m%10=m := Nat.mod_eq_of_lt hlt
    rw [hr] at he
    have hm3 : m≤3 := by omega
    have hq0 : (m+a)/10=0 := by omega
    exact Or.inl (by omega)
  · have hq1 : (m+a)/10=1 := by omega
    have hd1 : m/10=1 := by omega
    exact Or.inr (by omega)

theorem numeric (m a0 n1 a1 n2 a2 v3 b3 v4 b4 w5 k5 : Nat)
    (hm : m≤18) (ha0 : a0≤1) (ha1 : a1≤1) (ha2 : a2≤1)
    (hb3 : b3≤1) (hb4 : b4≤1) (hk5 : k5≤1)
    (h1 : n1=6+(m+a0)/10+m%10) (hb1 : (n1+a1)/10=0)
    (h2 : n2=(n1+a1)%10+n1%10)
    (h3 : v3=(12+(n2+a2)/10)%10+(n2+1)%10)
    (hk3 : (v3+b3)/10=1)
    (h4 : v4=(v3+b3)%10+(v3+1)%10)
    (h5 : w5=(4+(v4+b4)/10)%10+v4%10)
    (ho5 : (w5+k5)/10=1) :
    n1=9 ∧ a1=0 ∧ n2=18 ∧ v3=12 ∧
    v4=5+b3 ∧ (m=3 ∨ m=12) := by
  have hn1lo : 6≤n1 := by omega
  have hn1hi : n1≤9 := by omega
  have hs1 : n1+a1<10 := by omega
  have hr1 : n1%10=n1 := Nat.mod_eq_of_lt (by omega)
  have hsum1 : (n1+a1)%10=n1+a1 := Nat.mod_eq_of_lt hs1
  rw [hr1,hsum1] at h2
  have hn2lo : 12≤n2 := by omega
  have hn2hi : n2≤18 := by omega
  have hq2 : (n2+a2)/10=1 := by omega
  have hr2 : (n2+1)%10=n2-9 := by omega
  rw [hq2,hr2] at h3
  have hv3 : v3+6=n2 := by omega
  have hv3lo : 9≤v3 := by omega
  have hv3hi : v3≤12 := by omega
  have hq3 : (v3+1)/10=1 := by omega
  have hfour : v4+19=2*v3+b3 := by omega
  have hv4hi : v4≤6 := by omega
  have hq4 : (v4+b4)/10=0 := by omega
  have hr4 : v4%10=v4 := Nat.mod_eq_of_lt (by omega)
  rw [hq4,hr4] at h5
  have hv4lo : 5≤v4 := by omega
  have hv312 : v3=12 := by omega
  have hn218 : n2=18 := by omega
  have hn19 : n1=9 := by omega
  have ha10 : a1=0 := by omega
  have hmcase := sixth_preimage m a0 hm ha0 (hn19.symm.trans h1)
  exact ⟨hn19,ha10,hn218,hv312,by omega,hmcase⟩

#print axioms numeric
end UniformCapLeftTailDynamics.RootEightFifthSixLowArithmetic
