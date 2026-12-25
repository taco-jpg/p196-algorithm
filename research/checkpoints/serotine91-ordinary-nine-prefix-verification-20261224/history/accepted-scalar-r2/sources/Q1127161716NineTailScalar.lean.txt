import P196.Direct196Nongrowth.Q1127161716NineTailStep
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.Q1127161716NineTailScalar

theorem nine_tail_scalar
    (v eta beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18) (_ha : a ≤ 18) (hb : b ≤ 18)
    (hqB : 0 = (v+eta)/10) (hqL : c = (v+1)/10)
    (hg : a+10*c = v+10)
    (hsB : 1 = (a+beta)/10) (hsL : d = a/10)
    (hng : b+10*(d+1) = 2*a+beta)
    (hzB : 0 = (b+gamma)/10) (hzL : e = (b+1)/10)
    (hw : r+10*e = 2*b+1+gamma) (hr : r ≤ 9) :
    (v=0 ∨ v=1 ∨ v=2 ∨ v=4 ∨ v=9) ∧
    (v=2 → beta=0 ∧ gamma=0) ∧
    (v=4 → beta=1 ∧ gamma=0) ∧
    (v=9 → eta=0 ∧ beta=1 ∧ gamma=0 ∧ a=9 ∧ b=9 ∧ r=9 ∧
      c=1 ∧ d=0 ∧ e=1) := by
  have hvle : v ≤ 9 := by omega
  by_cases hv9 : v = 9
  · have heta0 : eta = 0 := by omega
    have hc1 : c = 1 := by omega
    have ha9 : a = 9 := by omega
    have hbeta1 : beta = 1 := by omega
    have hd0 : d = 0 := by omega
    have hb9 : b = 9 := by omega
    have he1 : e = 1 := by omega
    have hgamma0 : gamma = 0 := by omega
    have hr9 : r = 9 := by omega
    refine ⟨by omega,?_,?_,?_⟩
    · intro hv2
      omega
    · intro hv4
      omega
    · intro _
      exact ⟨heta0,hbeta1,hgamma0,ha9,hb9,hr9,hc1,hd0,he1⟩
  · have hv8 : v ≤ 8 := by omega
    have hc0 : c = 0 := by omega
    have haEq : a = v+10 := by omega
    have hd1 : d = 1 := by omega
    have hbEq : b = 2*v+beta := by omega
    have hbLe : b ≤ 9 := by omega
    by_cases hb9 : b = 9
    · have hv4 : v = 4 := by omega
      have hbeta1 : beta = 1 := by omega
      have hgamma0 : gamma = 0 := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · intro hv2
        omega
      · intro _
        exact ⟨hbeta1,hgamma0⟩
      · intro h9
        exact False.elim (hv9 h9)
    · have hb8 : b ≤ 8 := by omega
      have he0 : e = 0 := by omega
      have hb4 : b ≤ 4 := by omega
      have hv2 : v ≤ 2 := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · intro h2
        constructor <;> omega
      · intro h4
        omega
      · intro h9
        exact False.elim (hv9 h9)

end P196.Direct196Nongrowth.Q1127161716NineTailScalar

#print axioms P196.Direct196Nongrowth.Q1127161716NineTailScalar.nine_tail_scalar
