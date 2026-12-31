import Std
import Lean.Elab.Tactic.Omega

/-! Exact first-cell scalar constraints for raw26's retained7,7 residual.
The three image-tail ports remain separate. No enumeration is evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdSevenSevenHeadScalar

theorem third_seven_seven_head_scalar
    (x s g u t v a w j r b k z : Nat)
    (hs : s≤1) (hu : u≤1) (hv : v≤1)
    (hw : w≤1) (hr : r≤1) (hk : k≤1)
    (hX : x+s≤9) (hT : (t+v)/10=1) (htUpper : t≤15)
    (hJ : (j+r)/10=1) (hjUpper : j≤13)
    (hg : g=x%10+(x+s)%10)
    (ha : a=(t+1)%10+(t+v)%10)
    (hb : b=j%10+(j+r)%10)
    (hMapL : t=(g+1)%10+(4+(g+u)/10))
    (hMapT : j=a%10+(3+(a+w)/10))
    (hMapJ : z=(b+1)%10+(3+(b+k)/10))
    (hzLower : 6≤z) (hzUpper : z≤8) :
    (t=13 ∧ v=1 ∧ j=11 ∧ z=6+r ∧
      ((x=4 ∧ s=0) ∨ (x=8 ∧ s=1))) ∨
    (x=9 ∧ s=0 ∧ t=14 ∧ v=0 ∧ j=12 ∧ r=0 ∧ w=0 ∧ z=8) := by
  have hJCases : j=11 ∨ (j=12 ∧ r=0) := by
    by_cases hj11 : j=11
    · exact Or.inl hj11
    · exact Or.inr (by omega)
  rcases hJCases with hj11 | ⟨hj12,hrZero⟩
  · have ht13 : t=13 := by omega
    have hvOne : v=1 := by omega
    have hz : z=6+r := by omega
    have hXCases : (x=4 ∧ s=0) ∨ (x=8 ∧ s=1) := by
      by_cases hx4 : x=4
      · exact Or.inl ⟨hx4,by omega⟩
      · exact Or.inr (by omega)
    exact Or.inl ⟨ht13,hvOne,hj11,hz,hXCases⟩
  · have ht14 : t=14 := by omega
    have hvZero : v=0 := by omega
    have hwZero : w=0 := by omega
    have hx9 : x=9 := by omega
    have hsZero : s=0 := by omega
    have hz8 : z=8 := by omega
    exact Or.inr ⟨hx9,hsZero,ht14,hvZero,hj12,hrZero,hwZero,hz8⟩

#print axioms third_seven_seven_head_scalar
end B537ThirdSevenSevenHeadScalar
end UniformCapLeftTailDynamics
