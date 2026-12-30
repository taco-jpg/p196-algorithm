import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeDirectNine
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightRawThreeSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenEndpointCompatibility

/-! Complete same-parent exclusion of the original raw3 Q11 word.
The stronger nine-cell prefix is impossible from the actual Q7 and Q9
parents. No unavailable20971 source, scalar-head classification, graph
certificate, or phase18 pending run is a dependency of this new closure.
All new proofs remain SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseElevenThirteenEndpointCompatibility
open B537Q9RawThreeDirectNine B537PhaseEightRawThreeSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawThreeDirectExclusion

theorem closing_q11_raw_three_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,4,3,10,17,12,11]) : False := by
  obtain ⟨V,hWord,_,_,_,_,_⟩ :=
    (closing_q11_raw_three_direct_nine Q B n hWhole hPrefix).2.2
  have hQ9Prefix : (Q 9).take 9=[15,13,10,10,10,8,14,6,8] := by
    rw [hWord]
    rfl
  exact closing_q9_raw_three_prefix_impossible Q B n hWhole hQ9Prefix

theorem closing_q11_raw_three_endpoint_excluded
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      PhaseElevenSourceEndpoint Q 10≠([9,11,10,4,3,10,17,12,11,14],0,1) := by
  refine ⟨hWhole,?_⟩
  intro hEndpoint
  have hTake10 : (Q 11).take 10=[9,11,10,4,3,10,17,12,11,14] :=
    congrArg Prod.fst hEndpoint
  have hPrefix : (Q 11).take 9=[9,11,10,4,3,10,17,12,11] := by
    have hTake9 := congrArg (fun xs : List Nat => xs.take 9) hTake10
    simpa [List.take_take] using hTake9
  exact closing_q11_raw_three_prefix_impossible Q B n hWhole hPrefix

#print axioms closing_q11_raw_three_prefix_impossible
#print axioms closing_q11_raw_three_endpoint_excluded
end B537RawThreeDirectExclusion
end UniformCapLeftTailDynamics
