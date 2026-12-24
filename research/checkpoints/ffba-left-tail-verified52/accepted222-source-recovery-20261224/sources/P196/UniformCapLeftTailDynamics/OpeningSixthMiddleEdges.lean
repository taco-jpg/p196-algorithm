import P196.UniformCapLeftTailDynamics.OpeningSixthEarlyEdges

/-! Actual phase-six and phase-seven equations with shared prefix exits.
No port is selected independently of its actual source row. -/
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

def secondOutlet (Q : Nat → List Nat) (t : Nat) : Nat :=
  (tail1 (Q t)+thirdOutlet Q t)/10

structure Phase6Data (Q : Nat → List Nat) : Prop where
  fourth_bound : tail3 (Q 6)≤18
  prefix_bound : fourthInlet Q 6≤1
  inlet_bound : thirdInlet Q 6≤1
  inlet_eq : thirdInlet Q 6=(tail3 (Q 6)+fourthInlet Q 6)/10
  next_third_bound : tail2 (Q 7)≤18
  next_third : tail2 (Q 7)=
    (tail2 (Q 6)+thirdInlet Q 6)%10+(tail3 (Q 6)+tail2 (Q 6)/10)%10
  next_second : tail1 (Q 7)=
    tail1 (Q 6)+thirdOutlet Q 6+tail2 (Q 6)%10
  next_last : tail0 (Q 7)=tail1 (Q 6)+2
  next_last_bound : tail0 (Q 7)≤8

theorem phase6_values (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hz6 : tail1 (Q 6)≤6) (hx6 : tail0 (Q 6)=11) :
    Phase6Data Q := by
  have hw6 : 4≤(Q 6).length := by
    rw [returning_left_constant_width 0 Q h 6 (by decide)]
    omega
  have hp3 := prefix3_exit (Q 6) hw6 (tableFrame 6).lowIn
  change thirdInlet Q 6=(tail3 (Q 6)+fourthInlet Q 6)/10 at hp3
  have hs := returning_three_tail 0 Q h hw 6 (by decide)
  change ThreeTailStep true false 2 (tail3 (Q 6)) (tail2 (Q 6))
    (tail1 (Q 6)) (tail0 (Q 6)) (fourthInlet Q 6)
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7)) at hs
  rw [hx6] at hs
  dsimp only [ThreeTailStep] at hs
  rw [←hp3] at hs
  rcases hs with ⟨hv,hb,hw7,hp,ht⟩
  have hhigh : (tail1 (Q 6)+1)/10=0 := by omega
  change tail2 (Q 7)=(tail2 (Q 6)+thirdInlet Q 6)%10+
    (tail3 (Q 6)+(tail2 (Q 6)+(tail1 (Q 6)+1)/10)/10)%10 at ht
  rw [hhigh,Nat.add_zero] at ht
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,hw6B,hk,_,_,_,hx,hz⟩
  have ha : thirdOutlet Q 6≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hlow : (tail1 (Q 6)+thirdOutlet Q 6)/10=0 := by omega
  have hx' := hx rfl
  change tail0 (Q 7)=(11+(tail1 (Q 6)+thirdOutlet Q 6)/10)%10+
    (tail1 (Q 6)+1)%10 at hx'
  change tail1 (Q 7)=(tail1 (Q 6)+thirdOutlet Q 6)%10+
    (tail2 (Q 6)+(tail1 (Q 6)+1)/10)%10 at hz
  rw [hlow] at hx'
  rw [hhigh,Nat.add_zero] at hz
  have hx'' : tail0 (Q 7)=tail1 (Q 6)+2 := by omega
  have hz' : tail1 (Q 7)=tail1 (Q 6)+thirdOutlet Q 6+tail2 (Q 6)%10 := by
    omega
  have hxB : tail0 (Q 7)≤8 := by omega
  exact ⟨hv,hb,hk,hp3,hw7,ht,hz',hx'',hxB⟩

structure Phase7Data (Q : Nat → List Nat) : Prop where
  inlet_bound : thirdInlet Q 7≤1
  outlet_bound : thirdOutlet Q 7≤1
  second_outlet_bound : secondOutlet Q 7≤1
  next_third_bound : tail2 (Q 8)≤18
  next_second_bound : tail1 (Q 8)≤18
  next_third : tail2 (Q 8)=
    (tail1 (Q 7)+thirdOutlet Q 7)%10+tail1 (Q 7)%10
  next_second : tail1 (Q 8)=2*tail0 (Q 7)+secondOutlet Q 7
  next_last : tail0 (Q 8)=8

theorem phase7_values (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hx7 : tail0 (Q 7)≤8) :
    Phase7Data Q := by
  have hw7 : 4≤(Q 7).length := by
    rw [returning_left_constant_width 0 Q h 7 (by decide)]
    omega
  have hp3 := prefix3_exit (Q 7) hw7 (tableFrame 7).lowIn
  change thirdInlet Q 7=(tail3 (Q 7)+fourthInlet Q 7)/10 at hp3
  have hs := returning_three_tail 0 Q h hw 7 (by decide)
  change ThreeTailStep false true 4 (tail3 (Q 7)) (tail2 (Q 7))
    (tail1 (Q 7)) (tail0 (Q 7)) (fourthInlet Q 7)
    (tail2 (Q 8)) (tail1 (Q 8)) (tail0 (Q 8)) at hs
  dsimp only [ThreeTailStep] at hs
  rw [←hp3] at hs
  rcases hs with ⟨_,_,hw8,hp,ht⟩
  have hhigh : tail0 (Q 7)/10=0 := by omega
  change tail2 (Q 8)=(tail1 (Q 7)+thirdOutlet Q 7)%10+
    (tail1 (Q 7)+tail0 (Q 7)/10)%10 at ht
  rw [hhigh,Nat.add_zero] at ht
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,hz7,_,hw7B,hk,hz8,_,hx,_,hz⟩
  have ha : thirdOutlet Q 7≤1 := by
    dsimp only [thirdOutlet]
    omega
  have hb : secondOutlet Q 7≤1 := by
    dsimp only [secondOutlet]
    omega
  have he : (tail0 (Q 7)+secondOutlet Q 7)/10=0 := by omega
  change tail0 (Q 8)=(4+(tail0 (Q 7)+secondOutlet Q 7)/10)%10+4 at hx
  change tail1 (Q 8)=(tail0 (Q 7)+secondOutlet Q 7)%10+tail0 (Q 7)%10 at hz
  rw [he] at hx
  change tail0 (Q 8)=8 at hx
  have hz' : tail1 (Q 8)=2*tail0 (Q 7)+secondOutlet Q 7 := by omega
  exact ⟨hk,ha,hb,hw8,hz8,ht,hz',hx⟩

#print axioms phase6_values
#print axioms phase7_values
end UniformCapLeftTailDynamics.OpeningSixthContinuationInternal
