import P196.UniformCapLeftTailDynamics.RootEightFullPaddedPrefixMembership
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! Two exact three-cell predecessor certificates.
The inverse uses the existing empty seed and source ports1/1 at base2.
The literal result retains its duplicate rows.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseSixteenTwentyFourHighSevenLateClassification
open TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenSixFourteenZeroFiveCertificate

theorem phase13_six_fourteen_zero_preimages :
    inv [6,14,0] [] 1 1 2=[[11,14,4],[11,14,4]] := by
  decide +kernel

theorem phase13_six_fourteen_five_preimages :
    inv [6,14,5] [] 1 1 2=[[11,14,7],[11,14,7]] := by
  decide +kernel

theorem eleven_fourteen_four_strong_rejected :
    terminal16StrongPrefixPossible [11,14,4] 6=false := by
  decide +kernel

theorem eleven_fourteen_seven_strong_rejected :
    terminal16StrongPrefixPossible [11,14,7] 6=false := by
  decide +kernel

theorem phase13_zero_five_memberships_false
    (D cs : List Nat)
    (hCases : cs=[6,14,0] ∨ cs=[6,14,5])
    (hMem : D∈inv cs [] 1 1 2)
    (hKeep : terminal16StrongPrefixPossible D 6=true) : False := by
  rcases hCases with hZero | hFive
  · have hD : D=[11,14,4] := by
      simpa only [hZero,phase13_six_fourteen_zero_preimages,
        List.mem_cons,List.not_mem_nil,or_false,or_self] using hMem
    subst D
    have hBad : (false : Bool)=true :=
      eleven_fourteen_four_strong_rejected.symm.trans hKeep
    cases hBad
  · have hD : D=[11,14,7] := by
      simpa only [hFive,phase13_six_fourteen_five_preimages,
        List.mem_cons,List.not_mem_nil,or_false,or_self] using hMem
    subst D
    have hBad : (false : Bool)=true :=
      eleven_fourteen_seven_strong_rejected.symm.trans hKeep
    cases hBad

#print axioms phase13_six_fourteen_zero_preimages
#print axioms phase13_six_fourteen_five_preimages
#print axioms eleven_fourteen_four_strong_rejected
#print axioms eleven_fourteen_seven_strong_rejected
#print axioms phase13_zero_five_memberships_false
end PhaseElevenThirteenSixFourteenZeroFiveCertificate
end UniformCapLeftTailDynamics
