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
  have hJData : 10≤j ∧ b+20=2*j+r ∧ z=b+4 := by
    clear hs hu hv hw hX hT htUpper hg ha hMapL hMapT
    have hjNine : 9≤j := by omega
    have hjNotNine : j≠9 := by
      intro hjEq
      have hrOne : r=1 := by omega
      have hbNine : b=9 := by
        simpa only [hjEq,hrOne,Nat.reduceAdd,Nat.reduceMod] using hb
      have hQuot : (9+k)/10≤1 := by omega
      have hHead := hMapJ
      rw [hbNine] at hHead
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hHead
      omega
    have hjTen : 10≤j := by omega
    have hBLinear : b+20=2*j+r := by
      have hMod : j%10=j-10 := by omega
      have hModR : (j+r)%10=j+r-10 := by omega
      omega
    clear hb hJ
    have hbUpper : b≤7 := by omega
    have hZLinear : z=b+4 := by
      have hMod : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      have hQuot : (b+k)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    exact ⟨hjTen,hBLinear,hZLinear⟩
  have hjTen := hJData.1
  have hBLinear := hJData.2.1
  have hZLinear := hJData.2.2
  have hJCases : j=11 ∨ (j=12 ∧ r=0) := by
    clear hX hT hJ hg ha hb hMapL hMapT hMapJ
    by_cases hjEleven : j=11
    · exact Or.inl hjEleven
    · exact Or.inr (by omega)
  have hMiddle : a+19=2*t+v ∧ a<10 ∧ (a+w)/10=0 ∧ j=a+3 := by
    clear hs hu hr hk hX hJ hjUpper hg hb hMapL hMapJ hzLower hzUpper
    clear hJData hjTen hBLinear hZLinear
    have hjLower : 11≤j := by omega
    have hjUpper : j≤12 := by omega
    have htNine : 9≤t := by omega
    have htNotNine : t≠9 := by
      intro htEq
      have hvOne : v=1 := by omega
      have haZero : a=0 := by
        simpa only [htEq,hvOne,Nat.reduceAdd,Nat.reduceMod] using ha
      have hwQuot : w/10=0 := Nat.div_eq_of_lt (by omega)
      have hjThree : j=3 := by
        simpa only [haZero,Nat.zero_mod,Nat.zero_add,hwQuot,Nat.add_zero]
          using hMapT
      omega
    have htTen : 10≤t := by omega
    have hALinear : a+19=2*t+v := by
      have hMod : (t+1)%10=t-9 := by omega
      have hModV : (t+v)%10=t+v-10 := by omega
      omega
    clear hT ha
    have haUpper : a≤12 := by omega
    have haLt : a<10 := by
      by_cases hLt : a<10
      · exact hLt
      · have hMod : a%10=a-10 := by omega
        have hQuot : (a+w)/10=1 := by omega
        omega
    have haMod : a%10=a := Nat.mod_eq_of_lt haLt
    have hAQuot : (a+w)/10=0 := by omega
    have hJLinear : j=a+3 := by omega
    exact ⟨hALinear,haLt,hAQuot,hJLinear⟩
  have hALinear := hMiddle.1
  have haLt := hMiddle.2.1
  have hAQuot := hMiddle.2.2.1
  have hJLinear := hMiddle.2.2.2
  have htThirteen : 13≤t := by
    clear hX hT hJ hg ha hb hMapL hMapT hMapJ hMiddle hAQuot
    omega
  have hLeft : g=2*x+s ∧ ((t=g+5 ∧ g≤8) ∨ (g=t+4 ∧ 10≤g)) := by
    clear hv hw hr hk hT htUpper hJ hjUpper ha hb hMapT hMapJ hzLower hzUpper
    clear hJData hjTen hBLinear hZLinear hJCases hMiddle hALinear haLt hAQuot hJLinear
    have hxLt : x<10 := by omega
    have hxsLt : x+s<10 := by omega
    have hGLinear : g=2*x+s := by
      have hxMod := Nat.mod_eq_of_lt hxLt
      have hxsMod := Nat.mod_eq_of_lt hxsLt
      omega
    clear hg
    have hgUpper : g≤18 := by omega
    refine ⟨hGLinear,?_⟩
    by_cases hLow : g≤8
    · have hMod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hQuot : (g+u)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl ⟨by omega,hLow⟩
    · have hTen : 10≤g := by
        by_cases hNine : g=9
        · have hQuot : (9+u)/10≤1 := by omega
          have hHead : t=4+(9+u)/10 := by
            simpa only [hNine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hMapL
          omega
        · omega
      have hMod : (g+1)%10=g-9 := by omega
      have hQuot : (g+u)/10=1 := by omega
      exact Or.inr ⟨by omega,hTen⟩
  have hGLinear := hLeft.1
  have hGRelation := hLeft.2
  clear hg ha hb hMapL hMapT hMapJ hT hJ hLeft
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
