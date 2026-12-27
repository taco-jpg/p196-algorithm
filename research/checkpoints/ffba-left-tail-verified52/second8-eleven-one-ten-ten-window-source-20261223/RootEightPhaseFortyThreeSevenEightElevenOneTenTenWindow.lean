import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenTenLeading

/-! Same-word leading restrictions for the actual t10/fourth10 boundary.
Complete source draft; no native acceptance or whole-branch exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages


open PhaseFortyThreeSevenEightElevenOneTenPreimages
open PhaseFortyThreeSevenEightElevenOneTenTen
open PhaseFortyThreeSevenEightElevenOneTenTenLeading

namespace PhaseFortyThreeSevenEightElevenOneTenTenWindow

/-! Local feasibility only. No ReturningLeftCap, First228 or entry from196. -/
def windowWitnessQ : Nat → List Nat
  | 45 => [8,9,5,10,14,7,4,12]
  | 46 => [18,11,1,9,15,9,5,14]
  | 47 => [16,11,3,11,5,5,15,10]
  | 48 => [14,3,8,2,11,11,11,2]
  | 49 => [7,8,11,10,4,4,4,4]
  | 50 => [15,17,3,1,9,8,8,8]
  | 51 => [7,14,11,4,10,17,16,16]
  | 52 => [15,9,3,10,1,16,14,14]
  | 53 => [9,5,13,4,2,8,12,10]
  | _ => []

def WindowTerminalDomains (Q : Nat → List Nat) : Prop :=
  (Q 45).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 45 ∧
  (Q 46).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 46 ∧
  (Q 47).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 47 ∧
  (Q 48).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 48 ∧
  (Q 49).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 49 ∧
  (Q 50).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 50 ∧
  (Q 51).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 51 ∧
  (Q 52).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 52 ∧
  (Q 53).getLastD 0 ∈ UniformCapLeftTailDomains.admissibleLast 0 53

def LocalWindow (Q : Nat → List Nat) : Prop :=
  TenTenBoundaryTrace Q ∧ TenTenActualTerminals Q ∧
    TenTenLeadingFacts Q ∧ ElevenOneTenTrace Q ∧ WindowTerminalDomains Q

theorem witness_boundary_sources :
    TenTenBoundarySources [9,15,9,5] [11,5,5,15,10]
      [2,11,11,11,2] [4,4,4,4] := by
  refine ⟨by decide, by decide, by decide,
    [15,9,5], [5,5,15,10], [11,11,11,2], ?_⟩
  simp only [bounded] <;> decide

theorem witness_boundary : TenTenBoundaryTrace windowWitnessQ := by
  refine ⟨[7,4,12], [15,9,5], [5,5,15,10], [11,11,11,2], [4,4,4,4],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, witness_boundary_sources⟩
  all_goals (simp only [bounded] <;> decide)

theorem witness_ten_trace : ElevenOneTenTrace windowWitnessQ := by
  refine ⟨0, 1, 4, 1, 10, 4,
    [4,4,4,4], [9,8,8,8], [10,17,16,16], [1,16,14,14], [2,8,12,10], ?_⟩
  simp only [bounded, TenRows] <;> decide

theorem witness_observations :
    TenTenActualTerminals windowWitnessQ ∧
    TenTenLeadingFacts windowWitnessQ ∧ WindowTerminalDomains windowWitnessQ := by
  simp only [WindowTerminalDomains] <;> decide

theorem witness_local_window : LocalWindow windowWitnessQ := by
  exact ⟨witness_boundary, witness_observations.1, witness_observations.2.1,
    witness_ten_trace, witness_observations.2.2⟩

theorem local_window_not_excludable :
    ¬ (∀ Q : Nat → List Nat, LocalWindow Q → False) := by
  intro h
  exact h windowWitnessQ witness_local_window

#print axioms witness_boundary
#print axioms witness_ten_trace
#print axioms witness_observations
#print axioms witness_local_window
#print axioms local_window_not_excludable

end PhaseFortyThreeSevenEightElevenOneTenTenWindow
end UniformCapLeftTailDynamics

