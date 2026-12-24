import P196.UniformCapLeftTailDynamics.RootThirdArithmetic
import P196.UniformLeftTemporal.Returning

/-! The same three actual TwoTailStep equations instantiate the scalar result.

Resource split of source8026530e after its compiler reached the1200-second
wall limit with no diagnostic. Statements and proof bodies are unchanged;
three former private helpers use RootThirdInternal for cross-module reuse.
Compilation and official replay of this split remain pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace RootThirdInternal

theorem opening_pair62_three_edges
    (w0 k0 w1 k1 w2 k2 z1 x1 z2 x2 z3 x3 : Nat)
    (h0 : TwoTailStep true false 2 6 2 w0 k0 z1 x1)
    (h1 : TwoTailStep false false 4 z1 x1 w1 k1 z2 x2)
    (h2 : TwoTailStep true false 8 z2 x2 w2 k2 z3 x3)
    (h2last : x2=8 ∨ x2=17) (h3last : x3=12 ∨ x3=16) :
    w0∈[6,8,9,15,17] ∧ (w0=9 → k0=1) := by
  dsimp only [TwoTailStep] at h0
  rcases h0 with ⟨_,_,_,hw0,hk0,_,_,_,hx1,hz1⟩
  let a0 := (w0+k0)/10
  have ha0 : a0≤1 := by dsimp [a0]; omega
  have hb0 : (6+a0)/10=0 := by omega
  have hx1' := hx1 rfl
  change x1=(2+(6+a0)/10)%10+6 at hx1'
  rw [hb0] at hx1'
  have hx1val : x1=8 := by omega
  change z1=(6+a0)%10+w0%10 at hz1
  have hsmall0 : 6+a0<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall0] at hz1
  rw [hx1val] at h1
  dsimp only [TwoTailStep] at h1
  rcases h1 with ⟨_,hz1B,_,hw1,hk1,_,_,_,hx2,hz2⟩
  let a1 := (w1+k1)/10
  let b1 := (z1+a1)/10
  have ha1 : a1≤1 := by dsimp [a1]; omega
  have hb1 : b1≤1 := by dsimp [b1]; omega
  have hx2' := hx2 rfl
  change x2=(8+b1)%10+8 at hx2'
  have hx2val : x2=16+b1 := by omega
  have hx2seventeen : x2=17 := by
    rcases h2last with hx8 | hx17
    · omega
    · exact hx17
  have hb1one : (z1+a1)/10=1 := by
    change b1=1
    omega
  change z2=(z1+a1)%10+z1%10 at hz2
  rw [hx2seventeen] at h2
  dsimp only [TwoTailStep] at h2
  rcases h2 with ⟨_,hz2B,_,hw2,hk2,_,_,_,hx3,_⟩
  let a2 := (w2+k2)/10
  let b2 := (z2+a2)/10
  have ha2 : a2≤1 := by dsimp [a2]; omega
  have hb2 : b2≤1 := by dsimp [b2]; omega
  have hx3' := hx3 rfl
  change x3=(17+b2)%10+(z2+1)%10 at hx3'
  have hmod : (17+b2)%10=7+b2 := by omega
  rw [hmod] at hx3'
  exact root_third_arithmetic w0 k0 z1 a1 z2 a2 x3
    hw0 hk0 ha1 ha2 hz1 hb1one hz2 hx3' h3last

end RootThirdInternal

#print axioms RootThirdInternal.opening_pair62_three_edges
end UniformCapLeftTailDynamics
