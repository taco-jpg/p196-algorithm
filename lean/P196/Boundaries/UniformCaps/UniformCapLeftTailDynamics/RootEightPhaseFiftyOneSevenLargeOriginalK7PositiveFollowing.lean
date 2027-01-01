import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion

/-! The original K7 positive-following arm is incompatible with the SAME
complete phase51 tail 7,v when v>=7. Returning is taken from the retained
phase51 record. The original phase37/39/43 guards and the actual Q47.drop3
reverse inlet1/outlet1 are explicit; none is inferred from a relaxed
ThreeSixtySourceTrace. No independent phase47 arrival is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyThreeSeventeenPhase49Twelve
open PhaseFortyEightTwelvePositiveFollowingEight
open PhaseFiftySevenLargeOriginalK7Exclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyOneSevenLargeOriginalK7PositiveFollowing

/-- All three original guards, the selected original following port, and
the complete phase51 record concern the same Q. The phase47 prefix is a
conclusion of the accepted opening producer plus its positive-port cut. -/
theorem phase51_seven_large_original_k7_positive_following_impossible
    (Q : Nat → List Nat) (C X Y : List Nat) (v : Nat)
    (hv : 7≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=7::v::Y)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) : False := by
  have hEightRecord := phase51_prefix_forces_phase49_eight Q C X h51
  obtain ⟨S,h49⟩ :=
    phase49_twelve_from_complete_prefix Q C X hEightRecord
  have hEight : (Q 49).tail.headD 0=8 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun W : List Nat => W.tail.headD 0) h49
  have hTwelve : (Q 49).tail.tail.headD 0=12 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun W : List Nat => W.tail.tail.headD 0) h49
  have hOpening :=
    returning_phase49_twelve_positive_following_phase47_eight
      Q h51.returning hsix hp hk7 hEight hTwelve hFollowing
  exact phase51_seven_large_second_original_history_impossible
    Q C X Y ((Q 47).drop 3) v hv h51 hX hOpening.2.2

#print axioms phase51_seven_large_original_k7_positive_following_impossible
end PhaseFiftyOneSevenLargeOriginalK7PositiveFollowing
end UniformCapLeftTailDynamics
