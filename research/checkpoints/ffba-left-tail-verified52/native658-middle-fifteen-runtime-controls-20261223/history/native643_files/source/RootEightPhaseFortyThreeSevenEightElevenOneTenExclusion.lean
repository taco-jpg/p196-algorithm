import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenTenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion

/-! Conditional exclusion of the whole phase49 fourth10 arm.
Both actual phase45 alternatives10 and17 are handled on the same Q.
Source-only pending native verification of this module and its new parents. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneTenPreimages
open PhaseFortyThreeSevenEightElevenOneTenTen
open PhaseFortyThreeSevenEightElevenOneTenTenExclusion
open PhaseFortyThreeSevenEightElevenOneTenSeventeen
open PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion

namespace PhaseFortyThreeSevenEightElevenOneTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ten_phase46_actual_predecessor_impossible
    (Q : Nat → List Nat) (hPre : ElevenOneTenPhase46JoinedTrace Q)
    (hEarlier : SevenSevenEarlierTrace Q) : False := by
  have hEight : SevenEightOpeningFacts Q := hPre.2.1.1.2.2.1
  have hRows : TenPhase46ActualRows Q := hPre.2.2.1
  rcases hRows with h10 | h17
  · exact ten_ten_phase44_boundary_impossible Q hEarlier hEight
      (eleven_one_ten_phase45_ten_boundary Q hPre h10.1).2
  · exact ten_seventeen_joined_impossible Q
      (eleven_one_ten_seventeen_sources Q hPre hEarlier h17.1)

theorem returning_phase43_seven_eight_eleven_one_ne_ten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h8 : (Q 49).tail.headD 0=8)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hc1 : exitCarry (Q 49).tail.tail.tail.reverse 0=1) :
    (Q 49).tail.tail.tail.headD 0≠10 := by
  intro ht10
  have hPre := (returning_phase43_seven_eight_eleven_one_ten_preimages
    Q h hsix hp hk7 h8).2 h11 hc1 ht10
  have hEarlier := (returning_phase43_seven_seven_earlier Q h hsix hp hk7).2
  exact ten_phase46_actual_predecessor_impossible Q hPre hEarlier

theorem returning_phase12_two_second9_seven_eight_eleven_one_ne_ten
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h8 : (Q 49).tail.headD 0=8)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hc1 : exitCarry (Q 49).tail.tail.tail.reverse 0=1) :
    (Q 49).tail.tail.tail.headD 0≠10 := by
  intro ht10
  have hPre := (returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages
    Q h P hrow12 h9 hk7 h8).2 h11 hc1 ht10
  have hEarlier := (returning_phase12_two_second9_seven_seven_earlier
    Q h P hrow12 h9 hk7).2
  exact ten_phase46_actual_predecessor_impossible Q hPre hEarlier

end PhaseFortyThreeSevenEightElevenOneTenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenExclusion.ten_phase46_actual_predecessor_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenExclusion.returning_phase43_seven_eight_eleven_one_ne_ten
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenExclusion.returning_phase12_two_second9_seven_eight_eleven_one_ne_ten
