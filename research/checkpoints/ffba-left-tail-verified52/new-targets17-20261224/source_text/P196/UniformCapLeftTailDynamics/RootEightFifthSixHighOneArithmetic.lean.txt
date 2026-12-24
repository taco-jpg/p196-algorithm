import Init

/-! Scalar consequence of the actual fifth-six opening with both specified
inlets one. Every row/carry identity is a separate physical premise. -/
namespace UniformCapLeftTailDynamics.RootEightFifthSixHighOneArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem sixth_preimage (m a : Nat)
    (hm : m≤18) (ha : a≤1)
    (he : 14=6+(m+a)/10+m%10) : m=8 ∨ m=17 := by
  have hq : (m+a)/10≤1 := by omega
  by_cases hlt : m<10
  · have hr : m%10=m := Nat.mod_eq_of_lt hlt
    rw [hr] at he
    have hm8 : m≤8 := by omega
    have hq0 : (m+a)/10=0 := by omega
    exact Or.inl (by omega)
  · have hq1 : (m+a)/10=1 := by omega
    have hd1 : m/10=1 := by omega
    exact Or.inr (by omega)

theorem numeric
    (m a0 n1 a1 n2 a2 v3 b3 v4 b4 w5 k5 w6 k6 z7 a7 : Nat)
    (hm : m≤18) (ha0 : a0≤1) (ha1 : a1≤1) (ha2 : a2≤1)
    (hb3 : b3≤1) (hb4 : b4≤1) (hk5 : k5≤1)
    (hk6 : k6≤1) (ha7 : a7≤1)
    (h1 : n1=6+(m+a0)/10+m%10)
    (ho1 : (n1+a1)/10=1)
    (h2 : n2=(n1+a1)%10+n1%10)
    (h3 : v3=(13+(n2+a2)/10)%10+(n2+1)%10)
    (ho3 : (v3+b3)/10=1)
    (h4 : v4=(v3+b3)%10+(v3+1)%10)
    (h5 : w5=(6+(v4+b4)/10)%10+v4%10)
    (ho5 : (w5+k5)/10=1)
    (h6 : w6=(w5+k5)%10+(w5+1)%10)
    (h7 : z7=(4+(w6+k6)/10)%10+w6%10)
    (ho7 : (z7+a7)/10=1) :
    n1=14 ∧ a1=0 ∧ n2=8 ∧ v3=12 ∧ b3=1 ∧ v4=6 ∧
      (m=8 ∨ m=17) := by
  have hq0 : (m+a0)/10≤1 := by omega
  have hmrem : m%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hn1lo : 9≤n1 := by omega
  have hn1hi : n1≤16 := by omega
  have hn2hi : n2≤13 := by omega
  have hq2 : (n2+a2)/10≤1 := by omega
  have hmod3 : (13+(n2+a2)/10)%10=3+(n2+a2)/10 := by omega
  rw [hmod3] at h3
  have hv3lo : 9≤v3 := by omega
  have hn2lo : 5≤n2 := by omega
  have hn2hi8 : n2≤8 := by omega
  have hq20 : (n2+a2)/10=0 := by omega
  have hr2 : (n2+1)%10=n2+1 := Nat.mod_eq_of_lt (by omega)
  rw [hq20,hr2] at h3
  have hv3hi : v3≤12 := by omega
  have hq3 : (v3+1)/10=1 := by omega
  have hfour : v4+19=2*v3+b3 := by omega
  have hv4hi : v4≤6 := by omega
  have hq4 : (v4+b4)/10=0 := by omega
  have hr4 : v4%10=v4 := Nat.mod_eq_of_lt (by omega)
  rw [hq4,hr4] at h5
  have hw5hi : w5≤12 := by omega
  have hw5lo : 9≤w5 := by omega
  have hq5 : (w5+1)/10=1 := by omega
  have hsix : w6+19=2*w5+k5 := by omega
  have hw6hi : w6≤6 := by omega
  have hq6 : (w6+k6)/10=0 := by omega
  have hr6 : w6%10=w6 := Nat.mod_eq_of_lt (by omega)
  rw [hq6,hr6] at h7
  have hw6lo : 5≤w6 := by omega
  have hw512 : w5=12 := by omega
  have hv46 : v4=6 := by omega
  have hv312 : v3=12 := by omega
  have hb31 : b3=1 := by omega
  have hn28 : n2=8 := by omega
  have hn114 : n1=14 := by omega
  have ha10 : a1=0 := by omega
  have hmcase := sixth_preimage m a0 hm ha0 (hn114.symm.trans h1)
  exact ⟨hn114,ha10,hn28,hv312,hb31,hv46,hmcase⟩

#print axioms numeric
end UniformCapLeftTailDynamics.RootEightFifthSixHighOneArithmetic
