import P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixArithmetic

/-! Actual phases nine through twelve, using existing last-cell domains.
The two forced third outlets are not substituted for prefix3 inlets. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal RootEightPhaseFourSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase9_small_second_pair
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hzlo : 3≤tail1 (Q 9))
    (hzhi : tail1 (Q 9)≤5) (hx9 : tail0 (Q 9)=12) :
    tail1 (Q 9)=4 ∧ thirdOutlet Q 9=0 ∧ thirdOutlet Q 10=1 ∧
    LatePair (tail2 (Q 9)) (thirdInlet Q 9) := by
  have hQ9 : 4≤(Q 9).length := by
    rw [returning_left_constant_width 0 Q h 9 (by decide)]
    omega
  have hs9 := returning_three_tail 0 Q h hw 9 (by decide)
  change ThreeTailStep false false 16 (tail3 (Q 9)) (tail2 (Q 9))
    (tail1 (Q 9)) (tail0 (Q 9)) (fourthInlet Q 9)
    (tail2 (Q 10)) (tail1 (Q 10)) (tail0 (Q 10)) at hs9
  rw [hx9] at hs9
  dsimp only [ThreeTailStep] at hs9
  have hin9 := prefix3_exit (Q 9) hQ9 (tableFrame 9).lowIn
  change thirdInlet Q 9=(tail3 (Q 9)+fourthInlet Q 9)/10 at hin9
  rw [←hin9] at hs9
  rcases hs9 with ⟨_,_,hw10,hp9,hW10⟩
  change tail2 (Q 10)=(tail2 (Q 9)+thirdInlet Q 9)%10+
    (tail2 (Q 9)+(tail1 (Q 9)+1)/10)%10 at hW10
  have hhigh9 : (tail1 (Q 9)+1)/10=0 := by omega
  rw [hhigh9,Nat.add_zero] at hW10
  dsimp only [TwoTailStep] at hp9
  rcases hp9 with ⟨_,_,_,hw9,hk9,_,_,_,hx10,hZ10⟩
  have hb9 : thirdOutlet Q 9≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hreset9 : (tail1 (Q 9)+thirdOutlet Q 9)/10=0 := by omega
  have hx10' := hx10 rfl
  change tail0 (Q 10)=(12+(tail1 (Q 9)+thirdOutlet Q 9)/10)%10+3 at hx10'
  rw [hreset9] at hx10'
  change tail0 (Q 10)=5 at hx10'
  change tail1 (Q 10)=(tail1 (Q 9)+thirdOutlet Q 9)%10+
    (tail1 (Q 9)+1)%10 at hZ10
  have hp10 := returning_left_two_tail 0 Q h (by omega) 10 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 10)) (tail0 (Q 10))
    (tail2 (Q 10)) (thirdInlet Q 10)
    (tail1 (Q 11)) (tail0 (Q 11)) at hp10
  rw [hx10'] at hp10
  dsimp only [TwoTailStep] at hp10
  rcases hp10 with ⟨_,_,_,_,hk10,_,_,_,hx11,hZ11⟩
  have hX11 := hx11 rfl
  change tail0 (Q 11)=(5+(tail1 (Q 10)+thirdOutlet Q 10)/10)%10+
    tail1 (Q 10)%10 at hX11
  change tail1 (Q 11)=(tail1 (Q 10)+thirdOutlet Q 10)%10+
    (tail2 (Q 10)+tail1 (Q 10)/10)%10 at hZ11
  have hp11 := returning_left_two_tail 0 Q h (by omega) 11 (by decide)
  change TwoTailStep false false 10 (tail1 (Q 11)) (tail0 (Q 11))
    (tail2 (Q 11)) (thirdInlet Q 11)
    (tail1 (Q 12)) (tail0 (Q 12)) at hp11
  dsimp only [TwoTailStep] at hp11
  rcases hp11 with ⟨_,_,_,hw11,hk11,_,_,_,hx12,hZ12⟩
  have hj11 : thirdOutlet Q 11≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hX12 := hx12 rfl
  change tail0 (Q 12)=(tail0 (Q 11)+
    (tail1 (Q 11)+thirdOutlet Q 11)/10)%10+(tail0 (Q 11)+1)%10 at hX12
  change tail1 (Q 12)=(tail1 (Q 11)+thirdOutlet Q 11)%10+
    (tail1 (Q 11)+(tail0 (Q 11)+1)/10)%10 at hZ12
  have hp12 := returning_left_two_tail 0 Q h (by omega) 12 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 12)) (tail0 (Q 12))
    (tail2 (Q 12)) (thirdInlet Q 12)
    (tail1 (Q 13)) (tail0 (Q 13)) at hp12
  dsimp only [TwoTailStep] at hp12
  rcases hp12 with ⟨_,_,_,hw12,hk12,_,_,_,hx13,_⟩
  have hj12 : thirdOutlet Q 12≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hX13 := hx13 rfl
  change tail0 (Q 13)=(tail0 (Q 12)+
    (tail1 (Q 12)+thirdOutlet Q 12)/10)%10+
    (tail1 (Q 12)+tail0 (Q 12)/10)%10 at hX13
  have hD11 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨11,by decide⟩ : Fin 228)
  change tail0 (Q 11)∈UniformCapLeftTailDomains.admissibleLast 0 11 at hD11
  have hd11 : UniformCapLeftTailDomains.admissibleLast 0 11=[10,15] := by
    decide +kernel
  rw [hd11] at hD11
  have hD12 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨12,by decide⟩ : Fin 228)
  change tail0 (Q 12)∈UniformCapLeftTailDomains.admissibleLast 0 12 at hD12
  have hd12 : UniformCapLeftTailDomains.admissibleLast 0 12=[2,11] := by
    decide +kernel
  rw [hd12] at hD12
  have hD13 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨13,by decide⟩ : Fin 228)
  change tail0 (Q 13)∈UniformCapLeftTailDomains.admissibleLast 0 13 at hD13
  have hd13 : UniformCapLeftTailDomains.admissibleLast 0 13=[4,8] := by
    decide +kernel
  rw [hd13] at hD13
  exact late_pair_forced
    (tail2 (Q 9)) (tail1 (Q 9)) (thirdInlet Q 9)
    (tail2 (Q 10)) (tail1 (Q 10)) (thirdInlet Q 10)
    (tail0 (Q 11)) (tail1 (Q 11)) (thirdOutlet Q 11)
    (tail0 (Q 12)) (tail1 (Q 12)) (thirdOutlet Q 12)
    (tail0 (Q 13)) hw9 hzlo hzhi hk9 hw10 hk10 hj11 hj12
    hW10 hZ10 hX11 hZ11 hX12 hZ12 hX13 hD11 hD12 hD13

#print axioms returning_phase9_small_second_pair
end UniformCapLeftTailDynamics
