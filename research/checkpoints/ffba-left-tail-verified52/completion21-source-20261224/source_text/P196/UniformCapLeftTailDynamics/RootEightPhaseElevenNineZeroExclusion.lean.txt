import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.OpeningSixthEarlyEdges
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! Actual phase-eleven nine/zero/fifteen with inlet one cannot occur.
The same actual rows reach phase-fourteen last nine, excluded by the
already verified return domain. No free-port or replacement-return step. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase11_nine_zero_fifteen_one_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hw11 : tail2 (Q 11)=9) (hz11 : tail1 (Q 11)=0)
    (hx11 : tail0 (Q 11)=15) (hk11 : thirdInlet Q 11=1) : False := by
  have hw11len : 4≤(Q 11).length := by
    rw [returning_left_constant_width 0 Q h 11 (by decide)]
    omega
  have hp311 := prefix3_exit (Q 11) hw11len (tableFrame 11).lowIn
  change thirdInlet Q 11=(tail3 (Q 11)+fourthInlet Q 11)/10 at hp311
  have h11 := returning_three_tail 0 Q h hw 11 (by decide)
  change ThreeTailStep false false 10 (tail3 (Q 11)) (tail2 (Q 11))
    (tail1 (Q 11)) (tail0 (Q 11)) (fourthInlet Q 11)
    (tail2 (Q 12)) (tail1 (Q 12)) (tail0 (Q 12)) at h11
  rw [hw11,hz11,hx11] at h11
  dsimp only [ThreeTailStep] at h11
  rw [←hp311,hk11] at h11
  rcases h11 with ⟨_,_,_,hpair11,hW12⟩
  change tail2 (Q 12)=9 at hW12
  dsimp only [TwoTailStep] at hpair11
  rcases hpair11 with ⟨_,_,_,_,_,_,_,_,hX12,hZ12⟩
  have hx12 := hX12 rfl
  change tail0 (Q 12)=11 at hx12
  change tail1 (Q 12)=2 at hZ12
  have h12 := returning_left_two_tail 0 Q h (by omega) 12 (by decide)
  change TwoTailStep true false 2 (tail1 (Q 12)) (tail0 (Q 12))
    (tail2 (Q 12)) (thirdInlet Q 12)
    (tail1 (Q 13)) (tail0 (Q 13)) at h12
  rw [hW12,hZ12,hx12] at h12
  dsimp only [TwoTailStep] at h12
  rcases h12 with ⟨_,_,_,_,hk12,_,_,_,hX13,hZ13⟩
  let a : Nat := (9+thirdInlet Q 12)/10
  have ha : a≤1 := by dsimp only [a]; omega
  have hx13 := hX13 rfl
  change tail0 (Q 13)=(11+(2+a)/10)%10+3 at hx13
  change tail1 (Q 13)=(2+a)%10+9 at hZ13
  have hq : (2+a)/10=0 := by omega
  have hm : (2+a)%10=2+a := Nat.mod_eq_of_lt (by omega)
  rw [hq] at hx13
  change tail0 (Q 13)=4 at hx13
  rw [hm] at hZ13
  have hz13lo : 11≤tail1 (Q 13) := by omega
  have hz13hi : tail1 (Q 13)≤12 := by omega
  have h13 := returning_left_two_tail 0 Q h (by omega) 13 (by decide)
  change TwoTailStep false false 4 (tail1 (Q 13)) (tail0 (Q 13))
    (tail2 (Q 13)) (thirdInlet Q 13)
    (tail1 (Q 14)) (tail0 (Q 14)) at h13
  rw [hx13] at h13
  dsimp only [TwoTailStep] at h13
  rcases h13 with ⟨_,_,_,hw13,hk13,_,_,_,hX14,_⟩
  have ha13 : thirdOutlet Q 13≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hx14 := hX14 rfl
  change tail0 (Q 14)=(4+(tail1 (Q 13)+thirdOutlet Q 13)/10)%10+4 at hx14
  have hq13 : (tail1 (Q 13)+thirdOutlet Q 13)/10=1 := by omega
  rw [hq13] at hx14
  change tail0 (Q 14)=9 at hx14
  have hd14 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨14,by decide⟩ : Fin 228)
  change tail0 (Q 14)∈UniformCapLeftTailDomains.admissibleLast 0 14 at hd14
  have hdom : UniformCapLeftTailDomains.admissibleLast 0 14=[8,17] := by
    decide +kernel
  rw [hdom,hx14] at hd14
  simp at hd14

#print axioms returning_phase11_nine_zero_fifteen_one_rejected
end UniformCapLeftTailDynamics
