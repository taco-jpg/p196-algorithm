import Std
import Lean.Elab.Tactic.Omega

/-! Independent first-cell ports for the retained raw26 phase5 residual8,6.
The source and image-tail carries of all three maps remain separate.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdEightSixHeadScalar

theorem third_eight_six_head_scalar
    (x s g u t v a w j r b k z : Nat)
    (hx : x≤18) (hs : s≤1) (hu : u≤1)
    (hv : v≤1) (hw : w≤1) (hr : r≤1) (hk : k≤1)
    (hX : (x+s)/10=1) (hT : (t+v)/10=1) (htUpper : t≤14)
    (hJ : (j+r)/10=0) (hjLower : 5≤j+1)
    (hg : g=x%10+(x+s)%10)
    (ha : a=(t+1)%10+(t+v)%10)
    (hb : b=(j+1)%10+(j+r)%10)
    (hMapL : t=(g+1)%10+(3+(g+u)/10))
    (hMapT : j=a%10+(5+(a+w)/10))
    (hMapJ : z=b%10+(4+(b+k)/10))
    (hzLower : 6≤z) (hzUpper : z≤8) :
    (t=9 ∧ v=1 ∧ j=5 ∧ z=6+r ∧
      ((x=12 ∧ s=1) ∨ (x=17 ∧ s=0))) ∨
    (t=10 ∧ v=0 ∧ j=6 ∧ r=0 ∧ z=8 ∧
      ((x=13 ∧ s=0) ∨ (x=17 ∧ s=1))) := by
  have ht12 : t≤12 := by omega
  have hJCases : j=5 ∨ (j=6 ∧ r=0) := by
    by_cases hj5 : j=5
    · exact Or.inl hj5
    · exact Or.inr (by omega)
  rcases hJCases with hj5 | ⟨hj6,hrZero⟩
  · have ht9 : t=9 := by omega
    have hvOne : v=1 := by omega
    have hz : z=6+r := by omega
    have hXCases : (x=12 ∧ s=1) ∨ (x=17 ∧ s=0) := by
      by_cases hx12 : x=12
      · exact Or.inl ⟨hx12,by omega⟩
      · exact Or.inr (by omega)
    exact Or.inl ⟨ht9,hvOne,hj5,hz,hXCases⟩
  · have ht10 : t=10 := by omega
    have hvZero : v=0 := by omega
    have hz8 : z=8 := by omega
    have hXCases : (x=13 ∧ s=0) ∨ (x=17 ∧ s=1) := by
      by_cases hx13 : x=13
      · exact Or.inl ⟨hx13,by omega⟩
      · exact Or.inr (by omega)
    exact Or.inr ⟨ht10,hvZero,hj6,hrZero,hz8,hXCases⟩

#print axioms third_eight_six_head_scalar
end B537ThirdEightSixHeadScalar
end UniformCapLeftTailDynamics
