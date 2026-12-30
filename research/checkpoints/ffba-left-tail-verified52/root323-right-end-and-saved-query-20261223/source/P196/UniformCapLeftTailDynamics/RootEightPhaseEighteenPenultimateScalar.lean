import Std
import Lean.Elab.Tactic.Omega

/-! Exact right-end pullback from the phase19 terminal4/8 alternatives
to the penultimate coefficient of the SAME phase17 word.
The original prefix carry and the aligned-prefix carry stay distinct.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseEighteenPenultimateScalar

def PhaseEighteenPenultimateCase (e f g c s : Nat) : Prop :=
  (e=10 ∧ f=1 ∧ g=2 ∧ c=0 ∧ s=4) ∨
  (e=12 ∧ f=1 ∧ g=6 ∧ c=0 ∧ s=8) ∨
  (e=15 ∧ f=0 ∧ g=11 ∧ c=1 ∧ s=4) ∨
  (e=17 ∧ f=0 ∧ g=15 ∧ c=1 ∧ s=8)

private theorem phase18_aligned_penultimate_linear
    (e f g : Nat) (he : e≤18) (hf : f≤1)
    (hForward : (e+f)/10=1)
    (hAligned : g=(e+f)%10+(e+1)%10) :
    (e=9 ∧ f=1 ∧ g=0) ∨
      (10≤e ∧ g+19=2*e+f ∧ g≤18) := by
  have he9 : 9≤e := by omega
  by_cases he10 : 10≤e
  · have hFirst : (e+f)%10+10=e+f := by omega
    have hSecond : (e+1)%10+10=e+1 := by omega
    exact Or.inr ⟨he10,by omega,by omega⟩
  · have heq : e=9 := by omega
    have hfq : f=1 := by omega
    have hg0 : g=0 := by
      simpa only [heq,hfq,Nat.reduceAdd,Nat.reduceMod] using hAligned
    exact Or.inl ⟨heq,hfq,hg0⟩

theorem phase18_penultimate_four_cases
    (e f g d c s : Nat) (he : e≤18) (hf : f≤1) (hd : d≤1)
    (hForward : (e+f)/10=1)
    (hAligned : g=(e+f)%10+(e+1)%10)
    (hCarry : c=(g+d)/10)
    (hLast : s=2+c+g%10)
    (hTerminal : s=4 ∨ s=8) :
    PhaseEighteenPenultimateCase e f g c s := by
  have hAlignment :=
    phase18_aligned_penultimate_linear e f g he hf hForward hAligned
  clear hForward hAligned
  rcases hAlignment with ⟨he9,hf1,hg0⟩ | ⟨he10,hgLinear,hg18⟩
  · have hdSmall : d<10 := by omega
    have hc0 : c=0 := by
      simpa only [hg0,Nat.zero_add,Nat.div_eq_of_lt hdSmall] using hCarry
    have hs2 : s=2 := by
      simpa only [hg0,hc0,Nat.reduceMod,Nat.reduceAdd] using hLast
    rcases hTerminal with hs4 | hs8 <;> omega
  · by_cases hgSmall : g<10
    · have hMod : g%10=g := Nat.mod_eq_of_lt hgSmall
      have hg6 : g≤6 := by
        rcases hTerminal with hs4 | hs8 <;> omega
      have hDivSmall : g+d<10 := by omega
      have hc0 : c=0 := by
        simpa only [Nat.div_eq_of_lt hDivSmall] using hCarry
      rcases hTerminal with hs4 | hs8
      · have hg2 : g=2 := by omega
        have hPair : e=10 ∧ f=1 := by omega
        exact Or.inl ⟨hPair.1,hPair.2,hg2,hc0,hs4⟩
      · have hg6 : g=6 := by omega
        have hPair : e=12 ∧ f=1 := by omega
        exact Or.inr (Or.inl ⟨hPair.1,hPair.2,hg6,hc0,hs8⟩)
    · have hg10 : 10≤g := by omega
      have hQuot : (g+d)/10=1 := by omega
      have hc1 : c=1 := hCarry.trans hQuot
      have hMod : g%10+10=g := by omega
      rcases hTerminal with hs4 | hs8
      · have hg11 : g=11 := by omega
        have hPair : e=15 ∧ f=0 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hPair.1,hPair.2,hg11,hc1,hs4⟩))
      · have hg15 : g=15 := by omega
        have hPair : e=17 ∧ f=0 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨hPair.1,hPair.2,hg15,hc1,hs8⟩))

#print axioms phase18_aligned_penultimate_linear
#print axioms phase18_penultimate_four_cases
end PhaseEighteenPenultimateScalar
end UniformCapLeftTailDynamics
