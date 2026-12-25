import P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic

/-! The two remaining phase-nine pairs use the SAME original physical rows.
All quantities in the arithmetic consumers are actual coefficients or actual exits. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal PhaseNineOtherArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private structure OtherLateData (Q : Nat → List Nat) : Prop where
  third9_bound : tail2 (Q 9)≤18
  inlet9_bound : thirdInlet Q 9≤1
  third10_bound : tail2 (Q 10)≤18
  inlet10_bound : thirdInlet Q 10≤1
  outlet10_bound : thirdOutlet Q 10≤1
  outlet11_bound : thirdOutlet Q 11≤1
  outlet12_bound : thirdOutlet Q 12≤1
  third10 : tail2 (Q 10)=(tail2 (Q 9)+thirdInlet Q 9)%10+
    (tail2 (Q 9)+(tail1 (Q 9)+1)/10)%10
  second10 : tail1 (Q 10)=(tail1 (Q 9)+thirdOutlet Q 9)%10+
    (tail1 (Q 9)+1)%10
  last11 : tail0 (Q 11)=(5+(tail1 (Q 10)+thirdOutlet Q 10)/10)%10+
    tail1 (Q 10)%10
  second11 : tail1 (Q 11)=(tail1 (Q 10)+thirdOutlet Q 10)%10+
    (tail2 (Q 10)+tail1 (Q 10)/10)%10
  last12 : tail0 (Q 12)=(tail0 (Q 11)+
    (tail1 (Q 11)+thirdOutlet Q 11)/10)%10+(tail0 (Q 11)+1)%10
  second12 : tail1 (Q 12)=(tail1 (Q 11)+thirdOutlet Q 11)%10+
    (tail1 (Q 11)+(tail0 (Q 11)+1)/10)%10
  last13 : tail0 (Q 13)=(tail0 (Q 12)+
    (tail1 (Q 12)+thirdOutlet Q 12)/10)%10+
    (tail1 (Q 12)+tail0 (Q 12)/10)%10
  domain12 : tail0 (Q 12)∈[2,11]
  domain13 : tail0 (Q 13)∈[4,8]

private theorem actual_other_late_data
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hx9 : tail0 (Q 9)=12)
    (hreset : (tail1 (Q 9)+thirdOutlet Q 9)/10=0) :
    OtherLateData Q := by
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
  dsimp only [TwoTailStep] at hp9
  rcases hp9 with ⟨_,_,_,hw9,hk9,_,_,_,hx10,hZ10⟩
  have hx10' := hx10 rfl
  change tail0 (Q 10)=(12+(tail1 (Q 9)+thirdOutlet Q 9)/10)%10+3 at hx10'
  rw [hreset] at hx10'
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
  have ha10 : thirdOutlet Q 10≤1 := by
    dsimp only [thirdOutlet]
    omega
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
  have ha11 : thirdOutlet Q 11≤1 := by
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
  have ha12 : thirdOutlet Q 12≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hX13 := hx13 rfl
  change tail0 (Q 13)=(tail0 (Q 12)+
    (tail1 (Q 12)+thirdOutlet Q 12)/10)%10+
    (tail1 (Q 12)+tail0 (Q 12)/10)%10 at hX13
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
  exact ⟨hw9,hk9,hw10,hk10,ha10,ha11,ha12,hW10,hZ10,
    hX11,hZ11,hX12,hZ12,hX13,hD12,hD13⟩

theorem returning_phase9_six_pair
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hz9 : tail1 (Q 9)=6)
    (hx9 : tail0 (Q 9)=12) (hout9 : thirdOutlet Q 9=1) :
    SixPair (tail2 (Q 9)) (thirdInlet Q 9) (thirdOutlet Q 10) ∧
    thirdOutlet Q 11=1 := by
  have hreset : (tail1 (Q 9)+thirdOutlet Q 9)/10=0 := by
    simpa only [hz9,hout9] using (show (6+1 : Nat)/10=0 by decide)
  have d := actual_other_late_data Q h hw hx9 hreset
  have hW10 := d.third10
  rw [hz9] at hW10
  change tail2 (Q 10)=(tail2 (Q 9)+thirdInlet Q 9)%10+
    tail2 (Q 9)%10 at hW10
  have hz10 := d.second10
  rw [hz9,hout9] at hz10
  change tail1 (Q 10)=14 at hz10
  have hx11 := d.last11
  rw [hz10] at hx11
  have hq : (14+thirdOutlet Q 10)/10=1 := by
    have := d.outlet10_bound
    omega
  rw [hq] at hx11
  change tail0 (Q 11)=10 at hx11
  have hz11 := d.second11
  rw [hz10] at hz11
  have hm : (14+thirdOutlet Q 10)%10=4+thirdOutlet Q 10 := by
    have := d.outlet10_bound
    omega
  rw [hm] at hz11
  change tail1 (Q 11)=4+thirdOutlet Q 10+(tail2 (Q 10)+1)%10 at hz11
  have hx12 := d.last12
  rw [hx11] at hx12
  change tail0 (Q 12)=(10+(tail1 (Q 11)+thirdOutlet Q 11)/10)%10+1 at hx12
  have hz12 := d.second12
  rw [hx11] at hz12
  change tail1 (Q 12)=(tail1 (Q 11)+thirdOutlet Q 11)%10+
    (tail1 (Q 11)+1)%10 at hz12
  exact late_six_pair (tail2 (Q 9)) (thirdInlet Q 9)
    (tail2 (Q 10)) (thirdInlet Q 10) (tail1 (Q 11)) (thirdOutlet Q 11)
    (tail0 (Q 12)) (tail1 (Q 12)) (thirdOutlet Q 12) (tail0 (Q 13))
    d.third9_bound d.inlet9_bound d.third10_bound d.inlet10_bound
    d.outlet11_bound d.outlet12_bound hout9 hW10 hz11 hx12 hz12
    d.last13 d.domain12 d.domain13

theorem returning_phase9_nine_pair
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hz9 : tail1 (Q 9)=9)
    (hx9 : tail0 (Q 9)=12) (hout9 : thirdOutlet Q 9=0)
    (hout10 : thirdOutlet Q 10=1) :
    NinePair (tail2 (Q 9)) (thirdInlet Q 9) (thirdOutlet Q 11) := by
  have hreset : (tail1 (Q 9)+thirdOutlet Q 9)/10=0 := by
    simpa only [hz9,hout9] using (show (9+0 : Nat)/10=0 by decide)
  have d := actual_other_late_data Q h hw hx9 hreset
  have hW10 := d.third10
  rw [hz9] at hW10
  change tail2 (Q 10)=(tail2 (Q 9)+thirdInlet Q 9)%10+
    (tail2 (Q 9)+1)%10 at hW10
  have hz10 := d.second10
  rw [hz9,hout9] at hz10
  change tail1 (Q 10)=9 at hz10
  have hx11 := d.last11
  rw [hz10,hout10] at hx11
  change tail0 (Q 11)=15 at hx11
  have hz11 := d.second11
  rw [hz10,hout10] at hz11
  change tail1 (Q 11)=0+(tail2 (Q 10)+0)%10 at hz11
  have hz11' : tail1 (Q 11)=tail2 (Q 10)%10 := by
    simpa only [Nat.zero_add,Nat.add_zero] using hz11
  have hx12 := d.last12
  rw [hx11] at hx12
  change tail0 (Q 12)=(15+(tail1 (Q 11)+thirdOutlet Q 11)/10)%10+6 at hx12
  have hz12 := d.second12
  rw [hx11] at hz12
  change tail1 (Q 12)=(tail1 (Q 11)+thirdOutlet Q 11)%10+
    (tail1 (Q 11)+1)%10 at hz12
  exact late_nine_pair (tail2 (Q 9)) (thirdInlet Q 9)
    (tail2 (Q 10)) (thirdInlet Q 10) (tail1 (Q 11)) (thirdOutlet Q 11)
    (tail0 (Q 12)) (tail1 (Q 12)) (thirdOutlet Q 12) (tail0 (Q 13))
    d.third9_bound d.inlet9_bound d.third10_bound d.inlet10_bound
    d.outlet11_bound d.outlet12_bound hout9 hout10 hW10 hz11' hx12 hz12
    d.last13 d.domain12 d.domain13

#print axioms returning_phase9_six_pair
#print axioms returning_phase9_nine_pair
end UniformCapLeftTailDynamics
