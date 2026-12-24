import P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs
import Lean.PrivateName

/-! Reuse the existing same-row late-data collector to retain the
phase-eleven outlet in the actual five/zero phase-nine branch. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "existingPhaseNineOtherLateData" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs
    `UniformCapLeftTailDynamics.actual_other_late_data))

theorem returning_phase9_five_zero_outlet11_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hw9 : tail2 (Q 9)=5) (hz9 : tail1 (Q 9)=4)
    (hx9 : tail0 (Q 9)=12) (hk9 : thirdInlet Q 9=0) :
    tail2 (Q 10)=10 ∧ tail1 (Q 10)=9 ∧
      tail0 (Q 11)=15 ∧ tail1 (Q 11)=0 ∧ thirdOutlet Q 11=1 := by
  have ha9 : thirdOutlet Q 9=0 := by
    simp [thirdOutlet,hw9,hk9]
  have hreset : (tail1 (Q 9)+thirdOutlet Q 9)/10=0 := by
    simpa only [hz9,ha9] using (show (4+0 : Nat)/10=0 by decide)
  have d := existingPhaseNineOtherLateData Q h hw hx9 hreset
  rcases d with ⟨_,_,_,hk10,_,ha11,ha12,hW10,hZ10,hX11,hZ11,
    hX12,hZ12,hX13,_,hD13⟩
  rw [hw9,hk9,hz9] at hW10
  change tail2 (Q 10)=10 at hW10
  rw [hz9,ha9] at hZ10
  change tail1 (Q 10)=9 at hZ10
  have ha10 : thirdOutlet Q 10=1 := by
    dsimp only [thirdOutlet]
    rw [hW10]
    omega
  rw [hZ10,ha10] at hX11
  change tail0 (Q 11)=15 at hX11
  rw [hZ10,ha10,hW10] at hZ11
  change tail1 (Q 11)=0 at hZ11
  rw [hX11,hZ11] at hX12 hZ12
  have ha111 : thirdOutlet Q 11=1 := by
    by_contra hne
    have hzero : thirdOutlet Q 11=0 := by omega
    rw [hzero] at hX12 hZ12
    change tail0 (Q 12)=11 at hX12
    change tail1 (Q 12)=1 at hZ12
    rw [hX12,hZ12] at hX13
    have hq12 : (1+thirdOutlet Q 12)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hq12] at hX13
    change tail0 (Q 13)=3 at hX13
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD13
    omega
  exact ⟨hW10,hZ10,hX11,hZ11,ha111⟩

#print axioms returning_phase9_five_zero_outlet11_one
end UniformCapLeftTailDynamics
