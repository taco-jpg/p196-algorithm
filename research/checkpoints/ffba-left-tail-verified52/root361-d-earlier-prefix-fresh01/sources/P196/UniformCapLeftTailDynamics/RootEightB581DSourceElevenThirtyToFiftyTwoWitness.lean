import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyTwoThirtySixHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB581DRemainingLateWitnesses

/-! A complete local30-52 example with the original33/35 forward carries.
The original phase28 map, its phase29 source state and ReturningLeftCap
are not supplied. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyTwoThirtySixHeadCut B581DRemainingLateWitnesses
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DSourceElevenThirtyToFiftyTwoWitness

def R29 : List Nat := [4,9,4,3,0,4,7]
def W31 : List Nat := [11,17,17,14,6,8,14,8]
def V33 : List Nat := [7,10,14,7,4,12,16,16]
def P35 : List Nat := [12,8,11,5,5,15,10,10]
def Z37 : List Nat := [11,14,11,4,4,4,4,4]
def U39 : List Nat := [7,5,4,12,17,16,16,16,16]
def T41 : List Nat := [9,7,0,15,12,12,10,10,10]
def S43 : List Nat := [11,12,14,6,3,8,12,8,4,4]
def P45 : List Nat := [7,10,16,3,10,14,12,12,16,16]
def L47 : List Nat := [13,8,5,12,9,2,7,12,11,10,10]
def H49 : List Nat := [15,14,10,6,13,14,11,11,9,6,4]
def N51 : List Nat := [13,8,4,2,6,12,8,5,7,13,3,12]
def V53 : List Nat := [17,15,16,12,8,8,12,9,7,12,14,13]

theorem complete_thirty_to_fifty_two_local_witness :
    DPhaseThirtySixHeadData W31 V33 P35 Z37 ∧
    CompleteSegment Z37 U39 T41 S43 P45 L47 H49 N51 V53 ∧
    Terminal16State (W31++[10]) 3 ∧
    Terminal16State (V33++[16,16]) 4 ∧
    Terminal16State (P35++[10,13]) 5 ∧
    bounded R29 ∧ bounded (aligned R29 0 1) ∧
    R29=4::9::R29.drop 2 ∧
    exitCarry R29.reverse 1=0 ∧ exitCarry R29.tail.reverse 1=0 ∧
    paddedScan (aligned R29 0 1) 1 0
      (2+exitCarry (aligned R29 0 1).reverse 0) 2=W31 ∧
    paddedScan (aligned W31 0 0) 1 0
      (3+exitCarry (aligned W31 0 0).reverse 0) 8=V33++[16] ∧
    paddedScan (aligned V33 1 1) 0 1
      (5+exitCarry (aligned V33 1 1).reverse 1) 4=P35++[10] ∧
    paddedScan (aligned P35 1 1) 0 0
      (5+exitCarry P35.reverse 1+exitCarry (aligned P35 1 1).reverse 0)
      2=Z37++[4] ∧
    exitCarry V33 1=1 ∧ exitCarry P35 1=1 ∧
    W31.tail.headD 0=17 ∧ Z37.headD 0=11 ∧
    U39.headD 0=7 ∧ T41.headD 0=9 ∧ S43.headD 0=11 := by
  have hLate : CompleteSegment Z37 U39 T41 S43 P45 L47 H49 N51 V53 :=
    { bounded37 := by change bounded [11,14,11,4,4,4,4,4]; simp [bounded]
      bounded39 := by change bounded [7,5,4,12,17,16,16,16,16]; simp [bounded]
      bounded41 := by change bounded [9,7,0,15,12,12,10,10,10]; simp [bounded]
      bounded43 := by change bounded [11,12,14,6,3,8,12,8,4,4]; simp [bounded]
      bounded45 := by change bounded [7,10,16,3,10,14,12,12,16,16]; simp [bounded]
      bounded47 := by change bounded [13,8,5,12,9,2,7,12,11,10,10]; simp [bounded]
      bounded49 := by change bounded [15,14,10,6,13,14,11,11,9,6,4]; simp [bounded]
      bounded51 := by change bounded [13,8,4,2,6,12,8,5,7,13,3,12]; simp [bounded]
      bounded53 := by change bounded [17,15,16,12,8,8,12,9,7,12,14,13]; simp [bounded]
      image38 := by change bounded [4,10,3,9,8,8,8,8]; simp [bounded]
      image40 := by change bounded [15,10,9,5,16,14,14,14,14]; simp [bounded]
      image42 := by change bounded [18,14,1,11,6,6,2,2,2]; simp [bounded]
      image44 := by change bounded [4,6,9,13,6,17,4,17,8,8]; simp [bounded]
      image46 := by change bounded [16,1,13,8,1,10,6,6,14,14]; simp [bounded]
      image48 := by change bounded [6,17,11,4,9,5,15,5,4,2,2]; simp [bounded]
      image50 := by change bounded [12,10,1,14,7,10,4,3,9,13,8]; simp [bounded]
      image52 := by change bounded [7,17,8,4,13,4,17,10,15,6,8,5]; simp [bounded]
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
      state37 := ⟨[14,18,11,2,11,11,11,2,11,8],0,7,by simp [bounded],by decide,by decide,by decide⟩
      state41 := ⟨[6,10,9,5,7,5,5,5,5,5,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state43 := ⟨[3,9,5,1,2,6,6,2,2,2,2,8],0,8,by simp [bounded],by decide,by decide,by decide⟩
      state45 := ⟨[4,6,9,13,6,8,4,8,8,8,8,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
      state47 := ⟨[7,1,4,8,1,1,6,6,5,5,5,8],0,6,by simp [bounded],by decide,by decide,by decide⟩
      state49 := ⟨[6,8,2,4,9,5,6,5,4,2,2,2,8],0,9,by simp [bounded],by decide,by decide,by decide⟩ }
  have hWState : Terminal16State (W31++[10]) 3 := ⟨[8,9,8,6,0,8,6,2,8],0,3,by simp [bounded],by decide,by decide,by decide⟩
  have hVState : Terminal16State (V33++[16,16]) 4 := ⟨[3,7,7,0,4,8,8,8,8,8],0,4,by simp [bounded],by decide,by decide,by decide⟩
  have hPState : Terminal16State (P35++[10,13]) 5 := ⟨[7,1,9,15,9,5,5,5,5,8],0,5,by simp [bounded],by decide,by decide,by decide⟩
  have hPReverse : exitCarry P35.reverse 1=1 := by decide
  have hZState : Terminal16State (Z37++[4,10])
      (5+exitCarry P35.reverse 1) := by
    simpa only [hPReverse,Nat.reduceAdd] using hLate.state37
  have hEarlier : DPhaseThirtySixHeadData W31 V33 P35 Z37 :=
    phase32_phase34_phase36_eleven_positive_tail_complete W31 V33 P35 Z37
      (by change bounded [11,17,17,14,6,8,14,8]; simp [bounded])
      (by change bounded [7,10,14,7,4,12,16,16]; simp [bounded])
      (by change bounded [12,8,11,5,5,15,10,10]; simp [bounded])
      (by change bounded [11,14,11,4,4,4,4,4]; simp [bounded])
      (by change bounded [3,16,16,9,13,17,8,17]; simp [bounded])
      (by change bounded [16,1,9,15,9,5,14,14]; simp [bounded])
      (by change bounded [5,18,2,11,11,11,2,2]; simp [bounded])
      (by decide) (by decide) (by decide)
      (by decide) (by decide)
      hWState hVState hPState hZState
      (by decide) (by decide) (by decide)
  refine ⟨hEarlier,hLate,hWState,hVState,hPState,
    (by change bounded [4,9,4,3,0,4,7]; simp [bounded]),
    (by change bounded [8,18,8,6,0,8,15]; simp [bounded]),?_⟩
  decide

end B581DSourceElevenThirtyToFiftyTwoWitness
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DSourceElevenThirtyToFiftyTwoWitness.complete_thirty_to_fifty_two_local_witness
