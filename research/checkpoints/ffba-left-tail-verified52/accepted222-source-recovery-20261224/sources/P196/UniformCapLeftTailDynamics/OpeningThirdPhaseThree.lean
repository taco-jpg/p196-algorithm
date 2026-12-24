import P196.UniformCapLeftTailDynamics.OpeningThirdLists

/-! The actual phase-three last coefficient, with only the local scalar
bounds visible to the arithmetic proof. The actual inlet is retained. -/
namespace UniformCapLeftTailDynamics.OpeningThirdInternal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase3_last_formula (a z w k z' x : Nat) (ha : a≤1)
    (h : TwoTailStep false false 16 z (12+a) w k z' x) :
    (w+k)/10≤1 ∧ x=5+2*a+(z+(w+k)/10)/10 := by
  dsimp only [TwoTailStep] at h
  rcases h with ⟨_,hz,_,hw,hk,_,_,_,hx,_⟩
  have hc : (w+k)/10≤1 := by omega
  have hb : (z+(w+k)/10)/10≤1 := by omega
  have hx' := hx rfl
  change x=(12+a+(z+(w+k)/10)/10)%10+(12+a+1)%10 at hx'
  have hl : (12+a+(z+(w+k)/10)/10)%10=2+a+(z+(w+k)/10)/10 := by
    omega
  have hh : (12+a+1)%10=3+a := by omega
  rw [hl,hh] at hx'
  exact ⟨hc,by omega⟩

/-- The third-cell outlet and next last coefficient are read from the
same actual phase-three row. No carry is selected independently. -/
theorem returning_phase3_last_formula (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 3≤(Q 0).length)
    (a : Nat) (ha : a≤1) (hx3 : tail0 (Q 3)=12+a) :
    let a3 := (tail2 (Q 3)+exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)/10
    a3≤1 ∧ tail0 (Q 4)=5+2*a+(tail1 (Q 3)+a3)/10 := by
  dsimp only
  have hp := returning_left_two_tail 0 Q h hwidth 3 (by decide)
  change TwoTailStep false false 16 (tail1 (Q 3)) (tail0 (Q 3))
    (tail2 (Q 3)) (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
    (tail1 (Q 4)) (tail0 (Q 4)) at hp
  rw [hx3] at hp
  exact phase3_last_formula a _ _ _ _ _ ha hp

#print axioms returning_phase3_last_formula
end UniformCapLeftTailDynamics.OpeningThirdInternal
