import Init

/-! Back-substitution of the actual opening equations.
This arithmetic leaf does not assert a physical return independently of
the adapter supplying all equations and phase-two domains. -/
namespace UniformCapLeftTailDynamics.OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- One closed 19*2*2 scalar certificate for the n=9 implication. -/
private theorem root_nine_finite :
    ∀ (m : Fin 19) (a d : Fin 2),
      let v1 := (9+(m.val+a.val)/10)/10+9%10
      let n1 := (9+(m.val+a.val)/10)%10+(m.val+9/10)%10
      let n2 := (n1+d.val)%10+(n1+v1/10)%10
      (v1+(n1+d.val)/10)/10=1 →
      ((m.val+a.val)/10=1 → (n1+d.val)/10=0) →
      (v1=9 → n2∈[9,12,17]) →
      (v1=10 → n2∈[3,8,12,17]) →
      m.val∈[0,5,7,9,11,13,15,18] ∧ (m.val=9 → a.val=0) := by
  decide

/-- A separate closed 19*2*2 scalar certificate for n=18. -/
private theorem root_eighteen_finite :
    ∀ (m : Fin 19) (a d : Fin 2),
      let v1 := (18+(m.val+a.val)/10)/10+18%10
      let n1 := (18+(m.val+a.val)/10)%10+(m.val+18/10)%10
      let n2 := (n1+d.val)%10+(n1+v1/10)%10
      (v1+(n1+d.val)/10)/10=1 →
      (v1=9 → n2∈[9,12,17]) →
      m.val∈[0,5,7,9,14,16,18] ∧ (m.val=9 → a.val=1) := by
  decide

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
  constructor
  · intro hn
    subst n v1 n1 n2
    exact root_nine_finite ⟨m,Nat.lt_succ_of_le hm⟩
      ⟨a,Nat.lt_succ_of_le ha⟩ ⟨d,Nat.lt_succ_of_le hd⟩
      hcarry (hspecial rfl) hcommon hzero
  · intro hn
    subst n v1 n1 n2
    exact root_eighteen_finite ⟨m,Nat.lt_succ_of_le hm⟩
      ⟨a,Nat.lt_succ_of_le ha⟩ ⟨d,Nat.lt_succ_of_le hd⟩
      hcarry hcommon

#print axioms root_sixth_arithmetic
end UniformCapLeftTailDynamics.OpeningSixthArithmetic
