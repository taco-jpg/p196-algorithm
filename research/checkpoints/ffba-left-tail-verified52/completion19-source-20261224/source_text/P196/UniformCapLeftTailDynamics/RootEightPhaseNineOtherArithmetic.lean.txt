import P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate

/-! New phase-nine second6/9 arithmetic, using original D12/D13 domains.
The previously accepted second3..5 case is not reproved here. -/
namespace UniformCapLeftTailDynamics.PhaseNineOtherArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def SixPair (w c a10 : Nat) : Prop :=
  (w=12 ∧ c=1 ∧ a10=0) ∨ (w=13 ∧ c=1 ∧ a10=0) ∨
  (w=17 ∧ c=0 ∧ a10=1) ∨ (w=18 ∧ c=0 ∧ a10=1)

def NinePair (w c a11 : Nat) : Prop :=
  (w=4 ∧ c=1 ∧ a11=1) ∨ (w=5 ∧ c=1 ∧ a11=1) ∨
  (w=7 ∧ c=0 ∧ a11=0) ∨ (w=8 ∧ c=0 ∧ a11=0)

theorem late_six_pair
    (w c w10 c10 z11 a11 x12 z12 a12 x13 : Nat)
    (hw : w≤18) (hc : c≤1) (hw10 : w10≤18) (hc10 : c10≤1)
    (ha11 : a11≤1) (ha12 : a12≤1)
    (hout : (w+c)/10=1)
    (hW10 : w10=(w+c)%10+w%10)
    (hZ11 : z11=4+(w10+c10)/10+(w10+1)%10)
    (hX12 : x12=(10+(z11+a11)/10)%10+1)
    (hZ12 : z12=(z11+a11)%10+(z11+1)%10)
    (hX13 : x13=(x12+(z12+a12)/10)%10+(z12+x12/10)%10)
    (hD12 : x12∈[2,11]) (hD13 : x13∈[4,8]) :
    SixPair w c ((w10+c10)/10) ∧ a11=1 := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD12 hD13
  unfold SixPair
  omega

theorem late_nine_pair
    (w c w10 c10 z11 a11 x12 z12 a12 x13 : Nat)
    (hw : w≤18) (hc : c≤1) (hw10 : w10≤18) (hc10 : c10≤1)
    (ha11 : a11≤1) (ha12 : a12≤1)
    (hout : (w+c)/10=0) (hout10 : (w10+c10)/10=1)
    (hW10 : w10=(w+c)%10+(w+1)%10)
    (hZ11 : z11=w10%10)
    (hX12 : x12=(15+(z11+a11)/10)%10+6)
    (hZ12 : z12=(z11+a11)%10+(z11+1)%10)
    (hX13 : x13=(x12+(z12+a12)/10)%10+(z12+x12/10)%10)
    (hD12 : x12∈[2,11]) (hD13 : x13∈[4,8]) :
    NinePair w c a11 := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD12 hD13
  unfold NinePair
  omega

#print axioms late_six_pair
#print axioms late_nine_pair
end UniformCapLeftTailDynamics.PhaseNineOtherArithmetic
