import Std
import Lean.Elab.Tactic.Omega

/-! Exact first-cell constraints for the remaining B537 source-zero rows.
The three images, four words, and seven residual carries remain distinct.
No search, word inverse, or terminal-prefix checker is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11ZeroHeadScalar

def B537ZeroThreeMapHeadCase
    (x s y v b z e m : Nat) : Prop :=
  (x=6 ∧ s=1 ∧ y=4 ∧ v=1 ∧ b=0 ∧ m=0 ∧ e=6+z) ∨
  (x=7 ∧ s=0 ∧ y=5 ∧ v=0 ∧ b=1 ∧ m=0 ∧ e=8+z) ∨
  (x=7 ∧ s=1 ∧ y=6 ∧ v=1 ∧ b=4 ∧ z=1 ∧ m=1 ∧ e=6) ∨
  (x=8 ∧ s=0 ∧ y=7 ∧ v=0 ∧ b=5 ∧ m=1 ∧ e=7+z) ∨
  (x=8 ∧ s=0 ∧ y=7 ∧ v=1 ∧ b=6 ∧ z=0 ∧ m=1 ∧ e=9)

theorem b537_zero_three_map_heads_scalar
    (x s g u y v k t b z j n e m : Nat)
    (hs : s≤1) (hu : u≤1) (hv : v≤1) (ht : t≤1)
    (hz : z≤1) (hn : n≤1)
    (hR : x+s≤9) (hC : y+v≤9) (hB : b+z≤9)
    (hg : g=(x+1)%10+(x+s)%10) (hHr : 10≤g+u)
    (hy : y=g%10)
    (hk : k=(y+1)%10+(y+v)%10) (hKr : 10≤k+t)
    (hb : b=k%10)
    (hj : j=(b+1)%10+(b+z)%10)
    (hm : m=(j+n)/10) (he : e=j%10+(5+m)) (hE : e≤9) :
    B537ZeroThreeMapHeadCase x s y v b z e m := by
  have hb8 : b≤8 := by
    by_cases hb9 : b=9
    · have hz0 : z=0 := by omega
      have hj9 : j=9 := by
        simpa only [hb9,hz0,Nat.reduceAdd,Nat.reduceMod] using hj
      omega
    · omega
  have hy8 : y≤8 := by
    by_cases hy9 : y=9
    · have hv0 : v=0 := by omega
      have hk9 : k=9 := by
        simpa only [hy9,hv0,Nat.reduceAdd,Nat.reduceMod] using hk
      omega
    · omega
  have hx8 : x≤8 := by
    by_cases hx9 : x=9
    · have hs0 : s=0 := by omega
      have hg9 : g=9 := by
        simpa only [hx9,hs0,Nat.reduceAdd,Nat.reduceMod] using hg
      omega
    · omega
  have hgLinear : g=2*x+1+s := by omega
  have hkLinear : k=2*y+1+v := by omega
  have hjLinear : j=2*b+1+z := by omega
  have hFirst : 2*x+s=9+y := by omega
  have hSecond : 2*y+v=9+b := by omega
  have hxCases : x=6 ∨ x=7 ∨ x=8 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  rcases hxCases with rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    simp only [B537ZeroThreeMapHeadCase] <;> omega

#print axioms b537_zero_three_map_heads_scalar
end B537Q11ZeroHeadScalar
end UniformCapLeftTailDynamics
