import P196.UniformCapLeftTailDynamics.RootEightB537OriginalFirstRowFrontier
import P196.UniformCapLeftTailDynamics.RootEightB537RawThreeDirectExclusion

/-! Complete original B537 exclusion by reusing the already selected
raw3 endpoint exclusion with the new original raw26 closure/frontier.
No new Q11/Q7/Q5 prefix, tail-head, or carry assumption is introduced.
This is a conditional original B537 result, not global P196.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open B537OriginalFirstRowFrontier B537RawThreeDirectExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalExclusion

theorem closing_b537_original_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) : False := by
  have hFirst := closing_b537_original_first_row_frontier
    Q h B n R29 hWhole h29 hB9
  exact (closing_q11_raw_three_endpoint_excluded Q B n hWhole).2 hFirst.endpoint

#print axioms closing_b537_original_impossible
end B537OriginalExclusion
end UniformCapLeftTailDynamics
