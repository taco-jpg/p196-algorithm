import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeThreeSameJ
open PhaseFortyThreeSevenEightElevenZeroLower
open PhaseFortyThreeSevenEightElevenOneTenSeventeen
namespace PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhase44CutDiagnostic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- These same-word phase43/44/46/48 cuts are compatible with target11.
They do not provide the earlier phase42 equation, a full MiddleActual
trace, an original196 entry, or a returning-orbit witness. -/
theorem partial_phase44_phase46_phase48_target_eleven_witness :
    aligned [14,13,3,0,2,4] 0 0=[9,7,7,0,4,8] ∧
    aligned [3,0,2,4] 1 0=[7,0,4,8] ∧
    exitCarry [3,0,2,4] 1=0 ∧ exitCarry [3,0,2,4].reverse 0=0 ∧
    sevenFollowingResidual [9,7,7,0,4,8] 1=[5,17,14,7,4,12]++[16] ∧
    tenSeventeenPhase44Tail [7,0,4,8]=[14,7,4,12]++[16] ∧
    aligned [14,7,4,12] 1 1=[9,15,9,5] ∧
    phase52FifteenResidual [9,15,9,5]=[6,6,5,15,10] ∧
    aligned [6,6,5,15,10] 0 1=[12,12,11,11,2] ∧
    eightElevenPhase48Tail 17 [12,12,11,11,2]=[11,6,5,4,4]++[4] ∧
    exitCarry [14,7,4,12] 1=1 ∧
    exitCarry [14,7,4,12].reverse 1=1 ∧
    exitCarry [6,6,5,15,10] 0=1 ∧
    exitCarry [6,6,5,15,10].reverse 1=0 ∧
    exitCarry [6,5,4,4] 1=0 := by
  decide

end PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhase44CutDiagnostic
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhase44CutDiagnostic.partial_phase44_phase46_phase48_target_eleven_witness
