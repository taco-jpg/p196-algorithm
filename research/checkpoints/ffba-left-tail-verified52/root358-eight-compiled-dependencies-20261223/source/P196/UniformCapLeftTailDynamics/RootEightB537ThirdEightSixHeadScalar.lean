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
  have ht9 : 9≤t := by
    clear hx hs hu hw hr hk hX htUpper hJ hjLower hg ha hb
      hMapL hMapT hMapJ hzLower hzUpper
    clear x s g u a w j r b k z
    omega
  have hSourceData :
      10≤x ∧ g+20=2*x+s ∧ g≤17 ∧
      ((g≤8 ∧ t=g+4) ∨ (10≤g ∧ t+5=g)) := by
    clear hv hw hr hk hT htUpper hJ hjLower ha hb hMapT hMapJ hzLower hzUpper
    clear v a w j r b k z
    have hx9 : 9≤x := by omega
    have hxNe : x≠9 := by
      intro hxEq
      have hsOne : s=1 := by omega
      have hgNine : g=9 := by omega
      have htSmall : t≤4 := by omega
      omega
    have hxTen : 10≤x := by omega
    have hxDiv : x/10=1 := by omega
    have hxMod : x%10+10=x := by omega
    have hxsMod : (x+s)%10+10=x+s := by omega
    have hgLinear : g+20=2*x+s := by omega
    have hgSeventeen : g≤17 := by omega
    refine ⟨hxTen,hgLinear,hgSeventeen,?_⟩
    by_cases hgLow : g≤8
    · have hRem : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      have hQuot : (g+u)/10=0 := by omega
      exact Or.inl ⟨hgLow,by omega⟩
    · have hgNe : g≠9 := by
        intro hgNine
        have htSmall : t≤4 := by omega
        omega
      have hgTen : 10≤g := by omega
      have hQuot : (g+u)/10=1 := by omega
      have hForward : (g+1)/10=1 := by omega
      have hRem : (g+1)%10+10=g+1 := by omega
      exact Or.inr ⟨hgTen,by omega⟩
  have ht12 : t≤12 := by
    clear hx hs hu hv hw hr hk hX hT htUpper hJ hjLower hg ha hb
      hMapL hMapT hMapJ hzLower hzUpper ht9
    clear u v a w j r b k z
    omega
  have hXRows :
      (t=9 → (x=12 ∧ s=1) ∨ (x=17 ∧ s=0)) ∧
      (t=10 → (x=13 ∧ s=0) ∨ (x=17 ∧ s=1)) := by
    clear hx hu hv hw hr hk hX hT htUpper hJ hjLower hg ha hb
      hMapL hMapT hMapJ hzLower hzUpper ht9 ht12
    clear u v a w j r b k z
    constructor <;> intro htFixed <;> omega
  have hJRows : (j=5 ∧ z=6+r) ∨ (j=6 ∧ r=0 ∧ z=8) := by
    clear hSourceData hXRows hMapL hMapT hg ha hX hT hx hs hu hv hw htUpper ht12 ht9
    clear x s g u t v a w
    have hjFour : 4≤j := by omega
    have hjNine : j≤9 := by omega
    have hjNeNine : j≠9 := by
      intro h9
      have hrZero : r=0 := by omega
      have hbNine : b=9 := by omega
      have hzLarge : 13≤z := by omega
      omega
    have hjEight : j≤8 := by omega
    have hjOne : (j+1)%10=j+1 := Nat.mod_eq_of_lt (by omega)
    have hjR : (j+r)%10=j+r := Nat.mod_eq_of_lt (by omega)
    have hbLinear : b=2*j+1+r := by omega
    have hjNeFour : j≠4 := by
      intro h4
      by_cases hrZero : r=0
      · have hbNine : b=9 := by omega
        have hzLarge : 13≤z := by omega
        omega
      · have hrOne : r=1 := by omega
        have hbTen : b=10 := by omega
        have hbQuot : (b+k)/10=1 := by omega
        have hzFive : z=5 := by omega
        omega
    have hjFive : 5≤j := by omega
    have hbLow : 11≤b := by omega
    have hbHigh : b≤18 := by omega
    have hbDiv : b/10=1 := by omega
    have hbRem : b%10+10=b := by omega
    have hbQuot : (b+k)/10=1 := by omega
    have hzLinear : z+5=b := by omega
    omega
  have hjSmall : j≤6 := by
    rcases hJRows with ⟨hjFive,hz⟩ | ⟨hjSix,hrZero,hz⟩
    · simpa only [hjFive] using (show (5:Nat)≤6 by decide)
    · simpa only [hjSix] using (show (6:Nat)≤6 by decide)
  have hTVRows : (t=9 ∧ v=1 ∧ j=5) ∨ (t=10 ∧ v=0 ∧ j=6) := by
    clear hSourceData hXRows hJRows hMapL hg hX hx hs hu hr hk hJ hjLower
      hb hMapJ hzLower hzUpper
    clear x s g u r b k z
    by_cases htNine : t=9
    · have hvOne : v=1 := by omega
      have haZero : a=0 := by omega
      have hjFive : j=5 := by omega
      exact Or.inl ⟨htNine,hvOne,hjFive⟩
    · have htTen : 10≤t := by omega
      have htDiv : (t+1)/10=1 := by omega
      have htMod : (t+1)%10+10=t+1 := by omega
      have htvMod : (t+v)%10+10=t+v := by omega
      have haLinear : a+19=2*t+v := by omega
      have haSix : a≤6 := by omega
      have haMod : a%10=a := Nat.mod_eq_of_lt (by omega)
      have haQuot : (a+w)/10=0 := by omega
      have hjLinear : j=a+5 := by omega
      exact Or.inr ⟨by omega,by omega,by omega⟩
  rcases hTVRows with ⟨htNine,hvOne,hjFive⟩ | ⟨htTen,hvZero,hjSix⟩
  · rcases hJRows with hFive | hSix
    · exact Or.inl ⟨htNine,hvOne,hjFive,hFive.2,hXRows.1 htNine⟩
    · exact False.elim ((show (5:Nat)≠6 by decide)
        (hjFive.symm.trans hSix.1))
  · rcases hJRows with hFive | hSix
    · exact False.elim ((show (6:Nat)≠5 by decide)
        (hjSix.symm.trans hFive.1))
    · exact Or.inr ⟨htTen,hvZero,hjSix,hSix.2.1,hSix.2.2,hXRows.2 htTen⟩

#print axioms third_eight_six_head_scalar
end B537ThirdEightSixHeadScalar
end UniformCapLeftTailDynamics
