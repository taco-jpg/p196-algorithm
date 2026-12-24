import P196.UniformCapLeftTailDynamics.OpeningSixthProjection

/-! Actual phase-four and phase-five equations, factored so each arithmetic
proof sees one physical edge. All ports refer to the same returning family. -/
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

def thirdInlet (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (prefix3 (Q t)) (tableFrame t).lowIn

def fourthInlet (Q : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry (prefix4 (Q t)) (tableFrame t).lowIn

def thirdOutlet (Q : Nat → List Nat) (t : Nat) : Nat :=
  (tail2 (Q t)+thirdInlet Q t)/10

structure Phase4Data (Q : Nat → List Nat) (j : Nat) : Prop where
  fourth_bound : tail3 (Q 4)≤18
  inlet_bound : fourthInlet Q 4≤1
  next_third_bound : tail2 (Q 5)≤18
  next_third : tail2 (Q 5)=
    j+(tail3 (Q 4)+fourthInlet Q 4)/10+(tail3 (Q 4)+1)%10
  next_second : tail1 (Q 5)=j
  next_last : tail0 (Q 5)=15

theorem phase4_values (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (j : Nat) (hj : j≤2)
    (hw4 : tail2 (Q 4)=j+10)
    (hz4 : tail1 (Q 4)=9) (hx4 : tail0 (Q 4)=5) :
    Phase4Data Q j := by
  have hs := returning_three_tail 0 Q h hw 4 (by decide)
  change ThreeTailStep true false 14 (tail3 (Q 4)) (tail2 (Q 4))
    (tail1 (Q 4)) (tail0 (Q 4)) (fourthInlet Q 4)
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5)) at hs
  rw [hw4,hz4,hx4] at hs
  dsimp only [ThreeTailStep] at hs
  rcases hs with ⟨hv,hd,hw5,hp,ht⟩
  have hk : (tail3 (Q 4)+fourthInlet Q 4)/10≤1 := by omega
  have ha : (j+10+(tail3 (Q 4)+fourthInlet Q 4)/10)/10=1 := by omega
  have hdiv : (j+10)/10=1 := by omega
  have hmod : (j+10)%10=j := by omega
  change tail2 (Q 5)=(j+10+(tail3 (Q 4)+fourthInlet Q 4)/10)%10+
    (tail3 (Q 4)+(j+10)/10)%10 at ht
  rw [hdiv] at ht
  have ht' : tail2 (Q 5)=
      j+(tail3 (Q 4)+fourthInlet Q 4)/10+(tail3 (Q 4)+1)%10 := by
    omega
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx,hz⟩
  have hx' := hx rfl
  change tail0 (Q 5)=
    (5+(9+(j+10+(tail3 (Q 4)+fourthInlet Q 4)/10)/10)/10)%10+9 at hx'
  change tail1 (Q 5)=
    (9+(j+10+(tail3 (Q 4)+fourthInlet Q 4)/10)/10)%10+(j+10)%10 at hz
  rw [ha] at hx' hz
  change tail0 (Q 5)=15 at hx'
  rw [hmod] at hz
  change tail1 (Q 5)=0+j at hz
  exact ⟨hv,hd,hw5,ht',by simpa only [Nat.zero_add] using hz,hx'⟩

structure Phase5Data (Q : Nat → List Nat) (j : Nat) : Prop where
  next_fourth_bound : tail3 (Q 6)≤18
  next_third_bound : tail2 (Q 6)≤18
  source_third_bound : tail2 (Q 5)≤18
  prefix_bound : fourthInlet Q 5≤1
  inlet_bound : thirdInlet Q 5≤1
  inlet_eq : thirdInlet Q 5=(tail3 (Q 5)+fourthInlet Q 5)/10
  outlet_bound : thirdOutlet Q 5≤1
  next_fourth : tail3 (Q 6)=
    (tail3 (Q 5)+fourthInlet Q 5)%10+(tail3 (Q 5)+tail2 (Q 5)/10)%10
  next_third : tail2 (Q 6)=(tail2 (Q 5)+thirdInlet Q 5)%10+tail2 (Q 5)%10
  next_second : tail1 (Q 6)=2*j+thirdOutlet Q 5+1
  next_last : tail0 (Q 6)=11

theorem phase5_values (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (j : Nat) (hj : j≤2)
    (hz5 : tail1 (Q 5)=j) (hx5 : tail0 (Q 5)=15) :
    Phase5Data Q j := by
  have hw5 : 5≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    exact hw
  have hp4 := prefix4_exit (Q 5) hw5 (tableFrame 5).lowIn
  change fourthInlet Q 5=
    (tail4 (Q 5)+exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)/10 at hp4
  have hp3 := prefix3_exit (Q 5) (Nat.le_trans (by decide : 4≤5) hw5)
    (tableFrame 5).lowIn
  change thirdInlet Q 5=(tail3 (Q 5)+fourthInlet Q 5)/10 at hp3
  have hs := returning_four_tail 0 Q h hw 5 (by decide)
  change FourTailStep false false 10 (tail4 (Q 5)) (tail3 (Q 5))
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5))
    (exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)
    (tail3 (Q 6)) (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at hs
  rw [hz5,hx5] at hs
  dsimp only [FourTailStep] at hs
  rw [←hp4] at hs
  rcases hs with ⟨_,_,hv6,ht,hv⟩
  change tail3 (Q 6)=(tail3 (Q 5)+fourthInlet Q 5)%10+
    (tail3 (Q 5)+(tail2 (Q 5)+(j+1)/10)/10)%10 at hv
  have hhigh : (j+1)/10=0 := by omega
  rw [hhigh,Nat.add_zero] at hv
  dsimp only [ThreeTailStep] at ht
  rw [←hp3] at ht
  rcases ht with ⟨_,hb,hw6,hp,hw6eq⟩
  change tail2 (Q 6)=(tail2 (Q 5)+thirdInlet Q 5)%10+
    (tail2 (Q 5)+(j+1)/10)%10 at hw6eq
  rw [hhigh,Nat.add_zero] at hw6eq
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,hw5B,hk,_,_,_,hx,hz⟩
  have ha : thirdOutlet Q 5≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hb0 : (j+thirdOutlet Q 5)/10=0 := by omega
  have hx' := hx rfl
  change tail0 (Q 6)=(15+(j+thirdOutlet Q 5)/10)%10+6 at hx'
  change tail1 (Q 6)=(j+thirdOutlet Q 5)%10+(j+1)%10 at hz
  rw [hb0] at hx'
  change tail0 (Q 6)=11 at hx'
  have hz' : tail1 (Q 6)=2*j+thirdOutlet Q 5+1 := by omega
  exact ⟨hv6,hw6,hw5B,hb,hk,hp3,ha,hv,hw6eq,hz',hx'⟩

#print axioms phase4_values
#print axioms phase5_values
end UniformCapLeftTailDynamics.OpeningSixthContinuationInternal
