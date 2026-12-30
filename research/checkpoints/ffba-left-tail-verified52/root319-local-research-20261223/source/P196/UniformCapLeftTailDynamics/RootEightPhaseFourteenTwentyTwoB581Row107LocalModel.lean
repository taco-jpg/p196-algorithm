import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveFourteenSameWordTerminalState
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenB581ForwardSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixTerminalCut

/-! Exact local row107 model, preserving one concrete word at each phase.
This certifies compatibility only through the displayed phase12--23 maps.
It supplies no ClosingOpeningWholeState, ReturningLeftCap, phase29 entrance,
actual196 Entry, or whole P196 counterexample. Native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwelveFourteenSameWordTerminalState
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFourteenTwentyTwoB581Row107LocalModel

def modelR : List Nat := [9,16,0,9,9,9,14,8]
def modelW : List Nat := [9,2,5,11,18,18,17,16]
def modelB : List Nat := [10,7,3,9,10,8,13,12,14,9,2,5,11,18,18,17,16]

def modelQ : Nat → List Nat
  | 12 => [0,7,3,7,15,9,7,1,1,3,6,9,10,8,10,8,6,2]
  | 13 => [2,7,10,10,13,5,17,8,2,4,9,16,0,9,9,9,14,8]
  | 14 => [4,15,1,2,7,12,14,17,4,9,9,12,2,9,9,9,8,17]
  | 15 => [11,10,7,3,9,10,8,13,12,14,9,2,5,11,18,18,17,16]
  | 16 => [1,15,7,9,0,18,7,6,9,9,5,11,3,18,18,16,14,14]
  | 17 => [4,7,13,16,9,9,16,13,15,18,14,7,5,12,18,16,12,10]
  | 18 => [9,15,7,14,0,0,14,8,12,18,9,15,11,5,18,14,6,2]
  | 19 => [13,5,13,12,5,0,5,13,11,12,9,6,8,7,14,14,11,8]
  | 20 => [7,12,7,5,11,0,11,7,4,5,9,13,16,15,9,10,3,17]
  | 21 => [7,10,10,12,7,2,2,9,11,9,15,3,11,13,6,1,4,11]
  | 22 => [15,1,2,5,15,4,5,9,3,0,11,8,3,7,13,2,9,3]
  | 23 => [7,3,7,11,10,9,14,12,3,2,10,11,10,11,6,11,12,8]
  | _ => []

theorem row107_local_cuts :
    modelB.take 9=b581Prefix ∧ (modelQ 13).take 10=q13B581Row107 ∧
    (modelQ 13).drop 10=modelR ∧ modelB.drop 9=modelW ∧
    exitCarry (aligned modelW 1 1).reverse 1=0 ∧
    exitCarry ((modelQ 17).drop 9).reverse 1=1 := by
  decide +kernel

theorem row107_local_source_terminal :
    Terminal16State (modelQ 13++[4,10]) 2 := by
  refine ⟨modelQ 12++[2,8],0,2,?_,by decide,?_,?_⟩
  · decide +kernel
  · rfl
  · rfl

theorem row107_local_target_terminal :
    Terminal16State modelB 4 := by
  refine ⟨[6,1,2,7,3,5,8,4,9,9,12,2,9,9,9,8,8],0,4,?_,by decide,?_,?_⟩
  · decide +kernel
  · rfl
  · rfl

theorem row107_local_residual_terminal :
    Terminal16State (modelR++[4,10]) 3 := by
  refine ⟨[6,9,10,8,1,8,6,2,2,8],0,3,?_,by decide,?_,?_⟩
  · decide +kernel
  · rfl
  · rfl

theorem row107_local_phase12_complete :
    PhaseTwelvePrefix.phase12Prefix (modelQ 12)=modelQ 13++[4] ∧
    modelQ 13++[4,10,16]=phase38Scan (modelQ 12++[2,8]) 0
      (2+exitCarry (modelQ 12).reverse 0) := by
  decide +kernel

theorem row107_local_phase14_complete :
    modelQ 14=aligned (modelQ 13) 0 0 ∧
    exitCarry (modelQ 13) 0=0 ∧ exitCarry (modelQ 13).reverse 0=0 ∧
    paddedScan (modelQ 14) 0 0 (7+exitCarry (modelQ 14).reverse 0) 8=
      (11::modelB)++[16] ∧ modelQ 15=11::modelB := by
  decide +kernel

theorem row107_local_residual_complete :
    bounded modelR ∧ bounded (aligned modelR 0 0) ∧
    exitCarry modelR.reverse 0=1 ∧ exitCarry (aligned modelR 0 0).reverse 0=1 ∧
    exitCarry modelW.reverse 1=0 ∧
    paddedScan (aligned modelR 0 0) 0 0 0 8=modelW++[16] := by
  decide +kernel

theorem row107_local_phase16_eighteen_trace :
    PhaseSixteenEighteenTrace modelQ modelB := by
  decide +kernel

theorem row107_local_phase19_twenty_three_trace :
    PhaseNineteenHeadTrace modelQ (modelQ 18) := by
  decide +kernel

/-- These exact local data are jointly satisfiable. The missing earlier and
later same-parent links must be used for an actual row107 exclusion. -/
theorem row107_local_joint_compatibility :
    (modelB.take 9=b581Prefix ∧ (modelQ 13).take 10=q13B581Row107) ∧
    Terminal16State (modelQ 13++[4,10]) 2 ∧ Terminal16State modelB 4 ∧
    PhaseSixteenEighteenTrace modelQ modelB ∧
    PhaseNineteenHeadTrace modelQ (modelQ 18) ∧
    paddedScan (modelQ 14) 0 0 (7+exitCarry (modelQ 14).reverse 0) 8=
      (11::modelB)++[16] := by
  exact ⟨⟨row107_local_cuts.1,row107_local_cuts.2.1⟩,
    row107_local_source_terminal,row107_local_target_terminal,
    row107_local_phase16_eighteen_trace,row107_local_phase19_twenty_three_trace,
    row107_local_phase14_complete.2.2.2.1⟩

#print axioms row107_local_cuts
#print axioms row107_local_source_terminal
#print axioms row107_local_target_terminal
#print axioms row107_local_residual_terminal
#print axioms row107_local_phase12_complete
#print axioms row107_local_phase14_complete
#print axioms row107_local_residual_complete
#print axioms row107_local_phase16_eighteen_trace
#print axioms row107_local_phase19_twenty_three_trace
#print axioms row107_local_joint_compatibility
end PhaseFourteenTwentyTwoB581Row107LocalModel
end UniformCapLeftTailDynamics
