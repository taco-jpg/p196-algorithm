import P196.UniformCapLeftTailDynamics.OpeningThirdLists

/-! The actual phase-two pair, with arithmetic isolated from unrelated
opening and closing equations. No finite certificate is recomputed. -/
namespace UniformCapLeftTailDynamics.OpeningThirdInternal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase2_pair_formula (a w k z x : Nat) (ha : a≤1)
    (h : TwoTailStep true false 8 (4+a) 17 w k z x) :
    k≤1 ∧ x=12+a ∧ z=4+a+(w+k)/10+w%10 := by
  dsimp only [TwoTailStep] at h
  rcases h with ⟨_,_,_,hw,hk,_,_,_,hx,hz⟩
  have hc : (w+k)/10≤1 := by omega
  have hb : (4+a+(w+k)/10)/10=0 := by omega
  have hh : (4+a+1)/10=0 := by omega
  have hlB : 4+a+(w+k)/10<10 := by omega
  have hhB : 4+a+1<10 := by omega
  have hx' := hx rfl
  change x=(17+(4+a+(w+k)/10)/10)%10+(4+a+1)%10 at hx'
  rw [hb,Nat.add_zero,Nat.mod_eq_of_lt hhB] at hx'
  change z=(4+a+(w+k)/10)%10+(w+(4+a+1)/10)%10 at hz
  rw [hh,Nat.add_zero,Nat.mod_eq_of_lt hlB] at hz
  exact ⟨hk,by omega,hz⟩

/-- The same actual phase-two inlet supplies the bound and both pair
equations. The source third coefficient is the true tail2 of Q2. -/
theorem returning_phase2_pair_formula (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 3≤(Q 0).length)
    (a : Nat) (ha : a≤1)
    (hz2 : tail1 (Q 2)=4+a) (hx2 : tail0 (Q 2)=17) :
    let k2 := exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn
    k2≤1 ∧ tail0 (Q 3)=12+a ∧
      tail1 (Q 3)=4+a+(tail2 (Q 2)+k2)/10+tail2 (Q 2)%10 := by
  dsimp only
  have hp := returning_left_two_tail 0 Q h hwidth 2 (by decide)
  change TwoTailStep true false 8 (tail1 (Q 2)) (tail0 (Q 2))
    (tail2 (Q 2)) (exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn)
    (tail1 (Q 3)) (tail0 (Q 3)) at hp
  rw [hz2,hx2] at hp
  exact phase2_pair_formula a _ _ _ _ ha hp

#print axioms returning_phase2_pair_formula
end UniformCapLeftTailDynamics.OpeningThirdInternal
