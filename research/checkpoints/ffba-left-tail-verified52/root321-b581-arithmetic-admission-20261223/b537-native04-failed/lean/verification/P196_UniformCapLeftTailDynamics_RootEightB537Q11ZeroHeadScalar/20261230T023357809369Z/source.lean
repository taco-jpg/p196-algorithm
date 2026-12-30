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
  rcases hxCases with hx6 | hx7 | hx8
  · have hs1 : s=1 := by omega
    have hy4 : y=4 := by omega
    have hv1 : v=1 := by omega
    have hb0 : b=0 := by omega
    have hjSmall : j≤2 := by omega
    have hm0 : m=0 := by omega
    have heq : e=6+z := by omega
    exact Or.inl ⟨hx6,hs1,hy4,hv1,hb0,hm0,heq⟩
  · by_cases hs0 : s=0
    · have hy5 : y=5 := by omega
      have hbv : b=1+v := by omega
      have hjSmall : j≤6 := by omega
      have hm0 : m=0 := by omega
      have hElinear : e=j+5 := by omega
      have hv0 : v=0 := by omega
      have hb1 : b=1 := by omega
      have heq : e=8+z := by omega
      exact Or.inr (Or.inl ⟨hx7,hs0,hy5,hv0,hb1,hm0,heq⟩)
    · have hs1 : s=1 := by omega
      have hy6 : y=6 := by omega
      have hbv : b=3+v := by omega
      have hjLow : 7≤j := by omega
      have hjHigh : j≤10 := by omega
      have hj10 : j=10 := by
        by_cases hjLess : j<10
        · have hmod : j%10=j := Nat.mod_eq_of_lt hjLess
          omega
        · omega
      have hv1 : v=1 := by omega
      have hb4 : b=4 := by omega
      have hz1 : z=1 := by omega
      have hm1 : m=1 := by omega
      have he6 : e=6 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hx7,hs1,hy6,hv1,hb4,hz1,hm1,he6⟩))
  · have hys : y=7+s := by omega
    have hbsv : b=5+2*s+v := by omega
    have hjLow : 11≤j := by omega
    have hjHigh : j≤18 := by omega
    have hm1 : m=1 := by omega
    have hElinear : e+4=j := by omega
    have hs0 : s=0 := by omega
    have hy7 : y=7 := by omega
    by_cases hv0 : v=0
    · have hb5 : b=5 := by omega
      have heq : e=7+z := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx8,hs0,hy7,hv0,hb5,hm1,heq⟩)))
    · have hv1 : v=1 := by omega
      have hb6 : b=6 := by omega
      have hz0 : z=0 := by omega
      have he9 : e=9 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx8,hs0,hy7,hv1,hb6,hz0,hm1,he9⟩)))

#print axioms b537_zero_three_map_heads_scalar
end B537Q11ZeroHeadScalar
end UniformCapLeftTailDynamics
