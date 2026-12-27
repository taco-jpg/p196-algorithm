import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFortyThreeThreeSameJ PhaseFortyThreeSevenEightElevenZeroLower
namespace PhaseFortyThreeSevenEightElevenOneMiddleSeventeenCutDiagnostic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- These partial local maps alone do not exclude target11.
This is not a MiddleActual trace or an orbit/return witness. -/
theorem partial_phase46_phase48_target_eleven_witness :
    aligned [9,12,16] 1 1=[0,6,14] ∧
    phase52FifteenResidual [0,6,14]=[6,6,11,10] ∧
    aligned [6,6,11,10] 0 1=[12,13,3,2] ∧
    eightElevenPhase48Tail 17 [12,13,3,2]=[11,7,7,5]++[4] ∧
    exitCarry [9,12,16] 1=1 ∧
    exitCarry [9,12,16].reverse 1=1 ∧
    exitCarry [6,6,11,10] 0=1 ∧
    exitCarry [6,6,11,10].reverse 1=0 ∧
    exitCarry [11,7,7,5] 1=0 := by
  decide

end PhaseFortyThreeSevenEightElevenOneMiddleSeventeenCutDiagnostic
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenCutDiagnostic.partial_phase46_phase48_target_eleven_witness
