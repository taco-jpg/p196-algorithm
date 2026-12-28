import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing

/-! A local compatibility witness for the b8 high-port branch.
All displayed phase38/40/42/44 cuts are complete. No phase36 source,
ReturningLeftCap, First228, or original196 occurrence is asserted.
Source only; native compilation is pending. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyEightEightLocalForwardModel
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightSixteenElevenFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def A : List Nat := [10,11,18]
def T : List Nat := [6,6,8,12,12,8,14,10,11,18]
def F : List Nat := [12,6,12,16]
def H : List Nat := [18,4,14,5,14]
def C : List Nat := [8,13,9,10,10]
def Z : List Nat := [5,18,7,0,2,2]
def R : List Nat := [7,14,16,7,2,4]
def E : List Nat := [15,9,13,15,4,8]
def V : List Nat := [8,6,4,10,10,12]

/-- These exact later equations admit this local b8 model.
An exclusion requires additional information from the same trace. -/
theorem complete_local_forward_model :
    bounded A ∧ bounded T ∧ bounded F ∧ bounded H ∧
    bounded C ∧ bounded Z ∧ bounded R ∧ bounded E ∧ bounded V ∧
    exitCarry A.reverse 0=1 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0=0 ∧
    exitCarry T.reverse 0=0 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
      1 0 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
      =[11,6,11,13,10,14,8]++F ∧
    exitCarry F.reverse 0=1 ∧ exitCarry F.reverse 1=1 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned (8::F) 1 1 ∧
    exitCarry (8::F).reverse 1=0 ∧ exitCarry H.reverse 1=1 ∧
    exitCarry C.reverse 1=0 ∧
    elevenFollowingPhase40 9 H=C++[10] ∧
    Z=N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1 ∧
    elevenFollowingPhase42 (2::Z)=(5::R)++[4] ∧
    exitCarry R 0=0 ∧ exitCarry R.reverse 0=0 ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned R 0 0 ∧
    paddedScan E 1 0 (1+exitCarry E.reverse 0) 8=V++[16] ∧
    exitCarry V 0=1 ∧ exitCarry V.reverse 1=0 := by
  decide

#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightLocalForwardModel.complete_local_forward_model
end UniformCapLeftTailDynamics.PhaseThirtyEightEightLocalForwardModel
