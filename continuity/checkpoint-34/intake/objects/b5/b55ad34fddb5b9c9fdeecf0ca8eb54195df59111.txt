import P196.UniformCapLeftTailDynamics.RootEightB581DRemainingLateWitnesses

/-! Complete late witnesses with phase37 head11 and the stronger prefix bounds.
The earlier phase30/32/34/36 maps are not supplied. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DRemainingLateWitnesses
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtySevenElevenLateWitnesses

def Z11 : List Nat := [11,10,6,5,8,4,8,11,3,0,2]
def U11 : List Nat := [7,5,5,5,8,15,16,10,9,7,4,12]
def T11 : List Nat := [9,7,2,2,9,10,7,6,11,5,5,15]
def S11 : List Nat := [11,12,14,9,9,14,9,6,10,6,4,4,4]
def P11 : List Nat := [7,10,7,1,0,10,9,4,5,4,12,16,16]
def L11 : List Nat := [13,7,6,8,3,1,10,9,0,0,15,10,10,10]
def H11 : List Nat := [15,12,9,10,13,9,3,9,10,2,3,4,4,4]
def N11 : List Nat := [13,8,9,6,2,9,16,17,17,9,5,11,14,16,16]
def V11 : List Nat := [17,15,17,12,8,15,3,11,13,6,3,6,4,6,10]

theorem source_eleven_with_phase37_eleven :
    CompleteSegment Z11 U11 T11 S11 P11 L11 H11 N11 V11 ∧
    Z11.headD 0=11 ∧
    (10≤Z11.tail.headD 0 ∧ Z11.tail.headD 0≤14) ∧
    (Z11.tail.headD 0=14 → Z11.tail.tail.headD 0≤12) ∧
    U11.headD 0=7 ∧ T11.headD 0=9 ∧ S11.headD 0=11 := by
  refine ⟨?_,by decide⟩
  exact
    { bounded37 := by change bounded [11,10,6,5,8,4,8,11,3,0,2]; simp [bounded]
      bounded39 := by change bounded [7,5,5,5,8,15,16,10,9,7,4,12]; simp [bounded]
      bounded41 := by change bounded [9,7,2,2,9,10,7,6,11,5,5,15]; simp [bounded]
      bounded43 := by change bounded [11,12,14,9,9,14,9,6,10,6,4,4,4]; simp [bounded]
      bounded45 := by change bounded [7,10,7,1,0,10,9,4,5,4,12,16,16]; simp [bounded]
      bounded47 := by change bounded [13,7,6,8,3,1,10,9,0,0,15,10,10,10]; simp [bounded]
      bounded49 := by change bounded [15,12,9,10,13,9,3,9,10,2,3,4,4,4]; simp [bounded]
      bounded51 := by change bounded [13,8,9,6,2,9,16,17,17,9,5,11,14,16,16]; simp [bounded]
      bounded53 := by change bounded [17,15,17,12,8,15,3,11,13,6,3,6,4,6,10]; simp [bounded]
      image38 := by change bounded [4,1,13,10,16,8,17,2,7,0,4]; simp [bounded]
      image40 := by change bounded [15,10,10,10,17,11,14,1,9,15,9,5]; simp [bounded]
      image42 := by change bounded [18,14,4,5,9,0,15,13,2,11,11,11]; simp [bounded]
      image44 := by change bounded [4,6,10,0,0,9,9,14,0,13,8,8,8]; simp [bounded]
      image46 := by change bounded [16,0,15,2,1,0,9,9,10,9,5,14,14]; simp [bounded]
      image48 := by change bounded [6,15,12,16,6,3,0,9,1,1,11,2,2,2]; simp [bounded]
      image50 := by change bounded [12,6,0,2,7,9,8,9,0,5,6,8,8,8]; simp [bounded]
      image52 := by change bounded [7,17,18,12,5,9,13,16,15,9,12,3,10,14,14]; simp [bounded]
      nonempty37 := by decide
      nonempty39 := by decide
      nonempty41 := by decide
      nonempty43 := by decide
      nonempty45 := by decide
      nonempty47 := by decide
      nonempty49 := by decide
      nonempty51 := by decide
      nonempty53 := by decide
      head37_lower := by decide
      head37_upper := by decide
      reverse37 := by decide
      reverse39 := by decide
      reverse43 := by decide
      reverse45 := by decide
      reverse47 := by decide
      forward49 := by decide
      reverse51 := by decide
      image52_reverse := by decide
      reverse53 := by decide
      forward53 := by decide
      phase38 := by decide
      phase40 := by decide
      phase42 := by decide
      phase44 := by decide
      phase46 := by decide
      phase48 := by decide
      phase50 := by decide
      phase52 := by decide
      state37 := ⟨[5,5,1,4,13,0,17,3,0,0,2,11,8],0,6,by simp [bounded],by decide,by decide,by decide⟩
      state41 := ⟨[6,1,1,1,8,2,5,1,9,15,9,5,5,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state43 := ⟨[3,9,5,4,5,9,0,6,4,2,2,2,2,2,8],0,8,by simp [bounded],by decide,by decide,by decide⟩
      state45 := ⟨[4,6,1,0,0,9,9,14,0,4,8,8,8,8,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state47 := ⟨[7,0,6,2,1,0,9,9,10,9,5,5,5,5,8],0,6,by simp [bounded],by decide,by decide,by decide⟩
      state49 := ⟨[6,6,3,7,6,3,0,9,1,1,2,2,2,2,2,8],0,9,by simp [bounded],by decide,by decide,by decide⟩ }

def Z12 : List Nat := [11,11,7,4,11,16,8,8,14,8,4,4]
def U12 : List Nat := [7,7,9,5,13,7,12,16,16,16,16,16,16]
def T12 : List Nat := [9,11,14,11,8,13,12,10,10,10,10,10,10]
def S12 : List Nat := [12,3,13,4,4,12,16,13,8,4,4,4,4,4]
def P12 : List Nat := [8,13,14,15,18,14,10,12,15,16,16,16,16,16]
def L12 : List Nat := [15,16,8,4,12,10,3,8,9,8,10,10,10,10,10]
def H12 : List Nat := [11,6,12,7,15,6,8,14,16,17,9,3,4,4,4]
def N12 : List Nat := [13,8,8,9,11,8,5,12,8,5,11,5,17,15,16,16]
def V12 : List Nat := [17,15,16,7,12,10,10,6,12,10,4,5,9,9,8,10]

theorem source_twelve_with_phase37_eleven :
    CompleteSegment Z12 U12 T12 S12 P12 L12 H12 N12 V12 ∧
    Z12.headD 0=11 ∧
    (10≤Z12.tail.headD 0 ∧ Z12.tail.headD 0≤14) ∧
    (Z12.tail.headD 0=14 → Z12.tail.tail.headD 0≤12) ∧
    U12.headD 0=7 ∧ T12.headD 0=9 ∧ S12.headD 0=12 := by
  refine ⟨?_,by decide⟩
  exact
    { bounded37 := by change bounded [11,11,7,4,11,16,8,8,14,8,4,4]; simp [bounded]
      bounded39 := by change bounded [7,7,9,5,13,7,12,16,16,16,16,16,16]; simp [bounded]
      bounded41 := by change bounded [9,11,14,11,8,13,12,10,10,10,10,10,10]; simp [bounded]
      bounded43 := by change bounded [12,3,13,4,4,12,16,13,8,4,4,4,4,4]; simp [bounded]
      bounded45 := by change bounded [8,13,14,15,18,14,10,12,15,16,16,16,16,16]; simp [bounded]
      bounded47 := by change bounded [15,16,8,4,12,10,3,8,9,8,10,10,10,10,10]; simp [bounded]
      bounded49 := by change bounded [11,6,12,7,15,6,8,14,16,17,9,3,4,4,4]; simp [bounded]
      bounded51 := by change bounded [13,8,8,9,11,8,5,12,8,5,11,5,17,15,16,16]; simp [bounded]
      bounded53 := by change bounded [17,15,16,7,12,10,10,6,12,10,4,5,9,9,8,10]; simp [bounded]
      image38 := by change bounded [4,3,15,9,3,13,17,17,8,17,8,8]; simp [bounded]
      image40 := by change bounded [15,14,18,11,6,16,5,14,14,14,14,14,14]; simp [bounded]
      image42 := by change bounded [9,3,10,3,18,7,6,2,2,2,2,2,2]; simp [bounded]
      image44 := by change bounded [5,8,6,9,9,5,14,7,17,8,8,8,8,8]; simp [bounded]
      image46 := by change bounded [18,7,10,12,18,10,2,6,12,14,14,14,14,14]; simp [bounded]
      image48 := by change bounded [11,13,17,9,5,1,7,16,18,17,1,2,2,2,2]; simp [bounded]
      image50 := by change bounded [3,14,4,16,10,13,17,9,14,15,9,7,8,8,8]; simp [bounded]
      image52 := by change bounded [7,17,17,9,2,17,11,4,17,11,2,12,15,12,14,14]; simp [bounded]
      nonempty37 := by decide
      nonempty39 := by decide
      nonempty41 := by decide
      nonempty43 := by decide
      nonempty45 := by decide
      nonempty47 := by decide
      nonempty49 := by decide
      nonempty51 := by decide
      nonempty53 := by decide
      head37_lower := by decide
      head37_upper := by decide
      reverse37 := by decide
      reverse39 := by decide
      reverse43 := by decide
      reverse45 := by decide
      reverse47 := by decide
      forward49 := by decide
      reverse51 := by decide
      image52_reverse := by decide
      reverse53 := by decide
      forward53 := by decide
      phase38 := by decide
      phase40 := by decide
      phase42 := by decide
      phase44 := by decide
      phase46 := by decide
      phase48 := by decide
      phase50 := by decide
      phase52 := by decide
      state37 := ⟨[14,15,1,3,17,17,0,8,6,11,11,2,11,8],0,7,by simp [bounded],by decide,by decide,by decide⟩
      state41 := ⟨[6,5,9,2,6,7,5,5,5,5,5,5,5,5,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state43 := ⟨[13,9,3,1,3,9,7,6,2,2,2,2,2,2,2,8],0,9,by simp [bounded],by decide,by decide,by decide⟩
      state45 := ⟨[5,8,6,9,9,5,5,7,8,8,8,8,8,8,8,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state47 := ⟨[9,7,1,3,9,1,2,6,3,5,5,5,5,5,5,8],0,6,by simp [bounded],by decide,by decide,by decide⟩
      state49 := ⟨[2,4,17,9,5,1,7,7,9,8,1,2,2,2,2,2,8],0,9,by simp [bounded],by decide,by decide,by decide⟩ }

end B581DPhaseThirtySevenElevenLateWitnesses
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtySevenElevenLateWitnesses.source_eleven_with_phase37_eleven
#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtySevenElevenLateWitnesses.source_twelve_with_phase37_eleven
