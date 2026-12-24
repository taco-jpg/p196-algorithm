import P196.UniformCapLeftTailDynamics.OpeningSixthMiddleEdges
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! Actual phase-eight and phase-nine equations and the already verified
last-cell domains. These helpers do not recompute a temporal domain. -/
namespace UniformCapLeftTailDynamics.OpeningSixthContinuationInternal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

structure Phase8Data (Q : Nat → List Nat) : Prop where
  inlet_bound : thirdInlet Q 8≤1
  outlet_bound : thirdOutlet Q 8≤1
  next_second_bound : tail1 (Q 9)≤18
  next_second : tail1 (Q 9)=
    (tail1 (Q 8)+thirdOutlet Q 8)%10+(tail2 (Q 8)+tail1 (Q 8)/10)%10
  next_last : tail0 (Q 9)=8+secondOutlet Q 8+tail1 (Q 8)%10
  next_last_domain : tail0 (Q 9)=12 ∨ tail0 (Q 9)=16

theorem phase8_values (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hx8 : tail0 (Q 8)=8) :
    Phase8Data Q := by
  have hs := returning_left_two_tail 0 Q h (by omega) 8 (by decide)
  change TwoTailStep true false 8 (tail1 (Q 8)) (tail0 (Q 8))
    (tail2 (Q 8)) (thirdInlet Q 8) (tail1 (Q 9)) (tail0 (Q 9)) at hs
  rw [hx8] at hs
  dsimp only [TwoTailStep] at hs
  rcases hs with ⟨_,hz8,_,hw8,hk,hz9,_,_,hx,hz⟩
  have ha : thirdOutlet Q 8≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hb : secondOutlet Q 8≤1 := by
    dsimp only [secondOutlet]
    omega
  have hx' := hx rfl
  change tail0 (Q 9)=(8+secondOutlet Q 8)%10+tail1 (Q 8)%10 at hx'
  change tail1 (Q 9)=(tail1 (Q 8)+thirdOutlet Q 8)%10+
    (tail2 (Q 8)+tail1 (Q 8)/10)%10 at hz
  have hx'' : tail0 (Q 9)=8+secondOutlet Q 8+tail1 (Q 8)%10 := by omega
  have hd := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨9,by decide⟩ : Fin 228)
  change tail0 (Q 9)∈UniformCapLeftTailDomains.admissibleLast 0 9 at hd
  have hD : UniformCapLeftTailDomains.admissibleLast 0 9=[12,16] := by decide +kernel
  rw [hD] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  exact ⟨hk,ha,hz9,hz,hx'',hd⟩

structure Phase9Data (Q : Nat → List Nat) : Prop where
  outlet_bound : thirdOutlet Q 9≤1
  next_last : tail0 (Q 10)=(12+secondOutlet Q 9)%10+3
  next_last_domain : tail0 (Q 10)=5 ∨ tail0 (Q 10)=14

theorem phase9_values (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hx9 : tail0 (Q 9)=12) :
    Phase9Data Q := by
  have hs := returning_left_two_tail 0 Q h (by omega) 9 (by decide)
  change TwoTailStep false false 16 (tail1 (Q 9)) (tail0 (Q 9))
    (tail2 (Q 9)) (thirdInlet Q 9) (tail1 (Q 10)) (tail0 (Q 10)) at hs
  rw [hx9] at hs
  dsimp only [TwoTailStep] at hs
  rcases hs with ⟨_,_,_,hw9,hk,_,_,_,hx,_⟩
  have ha : thirdOutlet Q 9≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hx' := hx rfl
  change tail0 (Q 10)=(12+secondOutlet Q 9)%10+3 at hx'
  have hd := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨10,by decide⟩ : Fin 228)
  change tail0 (Q 10)∈UniformCapLeftTailDomains.admissibleLast 0 10 at hd
  have hD : UniformCapLeftTailDomains.admissibleLast 0 10=[5,14] := by decide +kernel
  rw [hD] at hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  exact ⟨ha,hx',hd⟩

#print axioms phase8_values
#print axioms phase9_values
end UniformCapLeftTailDynamics.OpeningSixthContinuationInternal
