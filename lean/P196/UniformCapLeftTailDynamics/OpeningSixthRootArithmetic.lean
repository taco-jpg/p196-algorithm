import Init

/-! Back-substitution of the actual opening equations.
This arithmetic leaf does not assert a physical return independently of
the adapter supplying all equations and phase-two domains. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem root_sixth_arithmetic (m n a n1 d v1 n2 : Nat)
    (hm : m≤18) (ha : a≤1) (hd : d≤1)
    (hv1 : v1=(n+(m+a)/10)/10+n%10)
    (hn1 : n1=(n+(m+a)/10)%10+(m+n/10)%10)
    (hn2 : n2=(n1+d)%10+(n1+v1/10)%10)
    (hcarry : (v1+(n1+d)/10)/10=1)
    (hspecial : n=9 → (m+a)/10=1 → (n1+d)/10=0)
    (hcommon : v1=9 → n2∈[9,12,17])
    (hzero : v1=10 → n2∈[3,8,12,17]) :
    (n=9 → m∈[0,5,7,9,11,13,15,18] ∧ (m=9 → a=0)) ∧
    (n=18 → m∈[0,5,7,9,14,16,18] ∧ (m=9 → a=1)) := by
  have hk : (m+a)/10≤1 := by omega
  refine ⟨?_,?_⟩
  · intro hn
    subst n
    by_cases hk0 : (m+a)/10=0
    · have hv : v1=9 := by omega
      have hnB : n1≤18 := by omega
      have hdB : (n1+d)/10≤1 := by omega
      have hdc : (n1+d)/10=1 := by omega
      have hdom := hcommon hv
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdom ⊢
      omega
    · have hk1 : (m+a)/10=1 := by omega
      have hv : v1=10 := by omega
      have hdc := hspecial rfl hk1
      have hdom := hzero hv
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdom ⊢
      omega
  · intro hn
    subst n
    have hv : v1=9 := by omega
    have hnB : n1≤18 := by omega
    have hdB : (n1+d)/10≤1 := by omega
    have hdc : (n1+d)/10=1 := by omega
    have hdom := hcommon hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdom ⊢
    omega

#print axioms root_sixth_arithmetic
end UniformCapLeftTailDynamics.OpeningSixthArithmetic
