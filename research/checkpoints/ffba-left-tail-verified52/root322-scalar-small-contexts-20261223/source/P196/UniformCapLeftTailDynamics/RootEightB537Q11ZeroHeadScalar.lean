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

private abbrev ZeroLastHeadCase (b z e m : Nat) : Prop :=
  (b=0 ∧ m=0 ∧ e=6+z) ∨
  (b=1 ∧ m=0 ∧ e=8+z) ∨
  (b=4 ∧ z=1 ∧ m=1 ∧ e=6) ∨
  (b=5 ∧ m=1 ∧ e=7+z) ∨
  (b=6 ∧ z=0 ∧ m=1 ∧ e=9)

private theorem zero_low_aligned_linear
    (a r g : Nat) (hLow : a+r≤9) (ha : a≤8)
    (hg : g=(a+1)%10+(a+r)%10) :
    g=2*a+1+r := by
  have hOne : a+1<10 := by omega
  have hSum : a+r<10 := by omega
  rw [Nat.mod_eq_of_lt hOne,Nat.mod_eq_of_lt hSum] at hg
  omega

private theorem zero_last_head_le_eight
    (b z j e m : Nat)
    (hB : b+z≤9) (hj : j=(b+1)%10+(b+z)%10)
    (he : e=j%10+(5+m)) (hE : e≤9) :
    b≤8 := by
  by_cases hb8 : b≤8
  · exact hb8
  · have hb9 : b=9 := by omega
    have hz0 : z=0 := by omega
    have hj9 : j=9 := by
      simpa only [hb9,hz0,Nat.reduceAdd,Nat.reduceMod] using hj
    have he14 : e=9+(5+m) := by
      simpa only [hj9,Nat.reduceMod] using he
    omega

private theorem zero_source_head_le_eight
    (a r g b : Nat) (hLow : a+r≤9)
    (hg : g=(a+1)%10+(a+r)%10)
    (hb : b=g%10) (hb8 : b≤8) :
    a≤8 := by
  by_cases ha8 : a≤8
  · exact ha8
  · have ha9 : a=9 := by omega
    have hr0 : r=0 := by omega
    have hg9 : g=9 := by
      simpa only [ha9,hr0,Nat.reduceAdd,Nat.reduceMod] using hg
    have hb9 : b=9 := by
      simpa only [hg9,Nat.reduceMod] using hb
    omega

private theorem zero_positive_image_linear_transition
    (a r g u b : Nat) (hLow : a+r≤9) (ha : a≤8)
    (hu : u≤1) (hg : g=(a+1)%10+(a+r)%10)
    (hHigh : 10≤g+u) (hb : b=g%10) (hb8 : b≤8) :
    2*a+r=9+b := by
  have hgLinear := zero_low_aligned_linear a r g hLow ha hg
  have hg18 : g≤18 := by omega
  have hg10 : 10≤g := by
    by_cases hSmall : g<10
    · have hbEq : b=g := by
        simpa only [Nat.mod_eq_of_lt hSmall] using hb
      omega
    · omega
  have hQuot : g/10=1 := by omega
  have hMod : g%10+10=g := by omega
  omega

private theorem zero_last_head_linear_cases
    (b z j n e m : Nat) (hb8 : b≤8)
    (hz : z≤1) (hn : n≤1) (hj : j=2*b+1+z)
    (hm : m=(j+n)/10) (he : e=j%10+(5+m)) (hE : e≤9) :
    ZeroLastHeadCase b z e m := by
  by_cases hSmall : j<10
  · have hMod : j%10=j := Nat.mod_eq_of_lt hSmall
    have hj4 : j≤4 := by omega
    have hDivSmall : j+n<10 := by omega
    have hm0 : m=0 := by
      simpa only [Nat.div_eq_of_lt hDivSmall] using hm
    have hbCases : b=0 ∨ b=1 := by omega
    rcases hbCases with hb0 | hb1
    · have heq : e=6+z := by omega
      exact Or.inl ⟨hb0,hm0,heq⟩
    · have heq : e=8+z := by omega
      exact Or.inr (Or.inl ⟨hb1,hm0,heq⟩)
  · have hj10 : 10≤j := by omega
    have hj18 : j≤18 := by omega
    have hQuot : (j+n)/10=1 := by omega
    have hm1 : m=1 := hm.trans hQuot
    have hMod : j%10+10=j := by omega
    have hLinear : e+4=j := by omega
    have hbCases : b=4 ∨ b=5 ∨ b=6 := by omega
    rcases hbCases with hb4 | hb5 | hb6
    · have hz1 : z=1 := by omega
      have he6 : e=6 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hb4,hz1,hm1,he6⟩))
    · have heq : e=7+z := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb5,hm1,heq⟩)))
    · have hz0 : z=0 := by omega
      have he9 : e=9 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb6,hz0,hm1,he9⟩)))

private theorem zero_two_step_head_cases
    (x s y v b z e m : Nat) (hs : s≤1) (hv : v≤1)
    (hFirst : 2*x+s=9+y) (hSecond : 2*y+v=9+b)
    (hLast : ZeroLastHeadCase b z e m) :
    B537ZeroThreeMapHeadCase x s y v b z e m := by
  rcases hLast with h0 | h1 | h4 | h5 | h6
  · rcases h0 with ⟨hb0,hm0,heq⟩
    have hHeads : x=6 ∧ s=1 ∧ y=4 ∧ v=1 := by omega
    rcases hHeads with ⟨hx6,hs1,hy4,hv1⟩
    exact Or.inl ⟨hx6,hs1,hy4,hv1,hb0,hm0,heq⟩
  · rcases h1 with ⟨hb1,hm0,heq⟩
    have hHeads : x=7 ∧ s=0 ∧ y=5 ∧ v=0 := by omega
    rcases hHeads with ⟨hx7,hs0,hy5,hv0⟩
    exact Or.inr (Or.inl ⟨hx7,hs0,hy5,hv0,hb1,hm0,heq⟩)
  · rcases h4 with ⟨hb4,hz1,hm1,he6⟩
    have hHeads : x=7 ∧ s=1 ∧ y=6 ∧ v=1 := by omega
    rcases hHeads with ⟨hx7,hs1,hy6,hv1⟩
    exact Or.inr (Or.inr (Or.inl ⟨hx7,hs1,hy6,hv1,hb4,hz1,hm1,he6⟩))
  · rcases h5 with ⟨hb5,hm1,heq⟩
    have hHeads : x=8 ∧ s=0 ∧ y=7 ∧ v=0 := by omega
    rcases hHeads with ⟨hx8,hs0,hy7,hv0⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx8,hs0,hy7,hv0,hb5,hm1,heq⟩)))
  · rcases h6 with ⟨hb6,hz0,hm1,he9⟩
    have hHeads : x=8 ∧ s=0 ∧ y=7 ∧ v=1 := by omega
    rcases hHeads with ⟨hx8,hs0,hy7,hv1⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx8,hs0,hy7,hv1,hb6,hz0,hm1,he9⟩)))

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
  have hb8 := zero_last_head_le_eight b z j e m hB hj he hE
  have hy8 := zero_source_head_le_eight y v k b hC hk hb hb8
  have hx8 := zero_source_head_le_eight x s g y hR hg hy hy8
  have hFirst := zero_positive_image_linear_transition x s g u y
    hR hx8 hu hg hHr hy hy8
  have hSecond := zero_positive_image_linear_transition y v k t b
    hC hy8 ht hk hKr hb hb8
  have hjLinear := zero_low_aligned_linear b z j hB hb8 hj
  have hLast := zero_last_head_linear_cases b z j n e m hb8 hz hn hjLinear hm he hE
  exact zero_two_step_head_cases x s y v b z e m hs hv hFirst hSecond hLast

#print axioms zero_low_aligned_linear
#print axioms zero_last_head_le_eight
#print axioms zero_source_head_le_eight
#print axioms zero_positive_image_linear_transition
#print axioms zero_last_head_linear_cases
#print axioms zero_two_step_head_cases
#print axioms b537_zero_three_map_heads_scalar
end B537Q11ZeroHeadScalar
end UniformCapLeftTailDynamics
