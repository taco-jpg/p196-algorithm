import P196.UniformCapLeftTailDynamics.RootEightB581DNineNineLocalCounterexample
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
/-! An exact extended local D9 witness retains complete phase42/44/46/48 maps,
four original terminal states, and all LeadingTrace equations through phase52.
No original ReturningLeftCap or decimal196 reachability is supplied.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DNineNineLocalCounterexample PhaseFortyThreeSevenEightLeadingSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DNineNineExtendedLocalCounterexample

def exampleQ (n : Nat) : List Nat :=
  match n with
  | 43 => [6,7,9,11,9,9,14,5,14,10,8]
  | 45 => [8,9,5,13,3,0,10,2,2,11,9]
  | 47 => [16,11,8,13,8,1,5,10,8,3,5]
  | 49 => [7,8,12,15,14,10,4,2,8,14,8]
  | 50 => [15,17,5,12,10,1,9,4,17,8,17]
  | 51 => [7,14,13,8,4,2,10,13,12,16,16]
  | 52 => [15,9,7,17,8,5,1,8,6,14,14]
  | 53 => [9,5,17,15,16,13,6,9,14,11,10]
  | _ => []

theorem extended_original_local_conditions :
    OriginalLocalConditions [10,8,15,9,4,6,2] [14,5,14,10,8]
      [3,0,10,2,2,11,9] [13,8,1,5,10,8,3,5] [15,14,10,4,2,8,14,8] := by
  exact
    { predecessor_bounded := by
        change bounded ([10,8,15,9,4,6,2] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      source_tail_bounded := by
        change bounded ([14,5,14,10,8] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
      source_bounded := by
        change bounded ([9,9,14,5,14,10,8] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      image44_bounded := by
        change bounded ([0,0,9,12,9,1,17] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      source45_bounded := by
        change bounded ([3,0,10,2,2,11,9] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      image46_bounded := by
        change bounded ([7,1,0,5,5,3,0] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      source47_bounded := by
        change bounded ([13,8,1,5,10,8,3,5] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      image48_bounded := by
        change bounded ([6,17,2,11,0,17,6,11] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      target49_bounded := by
        change bounded ([15,14,10,4,2,8,14,8] : List Nat)
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      source_tail_reverse := by decide
      source_reverse := by decide
      source45_reverse := by decide
      source47_reverse := by decide
      image48_reverse := by decide
      target49_reverse := by decide
      source45_nonempty := by decide
      source47_nonempty := by decide
      target49_nonempty := by decide
      preceding_map := by decide
      source_state := by
        refine ⟨[1,8,15,9,4,6,2,2,8],0,8,?_,by decide,by decide,by decide⟩
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      source45_state := by
        refine ⟨[0,0,9,12,9,1,8,8,8],0,3,?_,by decide,by decide,by decide⟩
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      source47_state := by
        refine ⟨[7,1,0,5,5,3,0,5,8],0,6,?_,by decide,by decide,by decide⟩
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      target49_state := by
        refine ⟨[6,8,2,2,0,8,6,2,2,8],0,9,?_,by decide,by decide,by decide⟩
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      phase44_map := by decide
      phase46_map := by decide
      phase48_map := by decide }

theorem extended_leading_trace :
    SevenEightLeadingTrace exampleQ := by
  refine ⟨12,5,[15,14,10,4,2,8,14,8],[12,10,1,9,4,17,8,17],[13,8,4,2,10,13,12,16,16],
    [7,17,8,5,1,8,6,14,14],[17,15,16,13,6,9,14,11,10],
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by
      change bounded ([15,14,10,4,2,8,14,8] : List Nat)
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    by
      change bounded ([12,10,1,9,4,17,8,17] : List Nat)
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    by
      change bounded ([13,8,4,2,10,13,12,16,16] : List Nat)
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    by
      change bounded ([7,17,8,5,1,8,6,14,14] : List Nat)
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    by
      change bounded ([17,15,16,13,6,9,14,11,10] : List Nat)
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by
      unfold EightLeadingRows
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩)))))))⟩

theorem local_conditions_and_leading_trace_consistent :
    ∃ (K A P Z H : List Nat) (Q : Nat → List Nat),
      OriginalLocalConditions K A P Z H ∧
      Q 43=[6,7,9,11]++(9::9::A) ∧
      Q 45=[8,9,5,13]++P ∧ Q 47=[16,11,8]++Z ∧
      Q 49=[7,8,12]++H ∧ SevenEightLeadingTrace Q := by
  exact ⟨[10,8,15,9,4,6,2],[14,5,14,10,8],[3,0,10,2,2,11,9],
    [13,8,1,5,10,8,3,5],[15,14,10,4,2,8,14,8],exampleQ,
    extended_original_local_conditions,by decide,by decide,by decide,by decide,
    extended_leading_trace⟩
end B581DNineNineExtendedLocalCounterexample
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DNineNineExtendedLocalCounterexample.extended_original_local_conditions
#print axioms UniformCapLeftTailDynamics.B581DNineNineExtendedLocalCounterexample.extended_leading_trace
#print axioms UniformCapLeftTailDynamics.B581DNineNineExtendedLocalCounterexample.local_conditions_and_leading_trace_consistent
