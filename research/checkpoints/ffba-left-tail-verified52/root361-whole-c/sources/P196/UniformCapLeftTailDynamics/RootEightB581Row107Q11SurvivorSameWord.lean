import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorNext
import P196.UniformCapLeftTailDynamics.RootEightB581Row107OriginalQ11Coverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB581Row107SameWordResidual

/-! The two conditional survivor refinements on the SAME whole Q/B/n.
The original query642 endpoint record and full row107 phase14/16/18 data
are returned unchanged. The parameter n is independent of fixed cut10.
Both original opposite-carry alternatives remain in the earlier data.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseElevenThirteenEndpointCompatibility ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open PhaseFifteenB581Row107SameWordResidual
open B581Row107OriginalQ11Coverage B581Row107Q11SurvivorNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11SurvivorSameWord

structure B581Row107Q11SurvivorData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : B581Row107SameWordData Q B
  original_endpoints : OriginalRow107EndpointCoverage Q B
  five_next :
    (Q 11).take 10=q11SurvivorFive →
      ∃ T, (Q 11).drop 10=7::T ∧ Terminal16State (T++[10,13]) 1 ∧
        AlignedPaddedState T (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0
  six_next :
    (Q 11).take 10=q11SurvivorSix →
      (∃ T, (Q 11).drop 10=3::T ∧ Terminal16State (T++[10,13]) 1 ∧
        AlignedPaddedState T (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0) ∨
      (∃ T, (Q 11).drop 10=7::T ∧ Terminal16State (T++[10,13]) 5 ∧
        AlignedPaddedState T (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 1)

theorem closing_b581_row107_survivor_next
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q11SurvivorData Q B := by
  have hEarlier :=
    (closing_b581_row107_same_word_residual Q B n hWhole hB9 hC10).2.2
  have hCoverage :=
    (closing_row107_original_q11_coverage Q B n hWhole hC10).2
  have hData := hCoverage.1
  rcases hData with
    ⟨hOld,hImage,_,_,hSplit,_,hFull,_,_,hTerminal,_,_,_⟩
  have hQ11 : bounded (Q 11) := hOld.1.2.2.1
  let K := (Q 11).drop 10
  let R := (Q 13).drop 10
  have hK : bounded K := by
    intro x hx
    apply hQ11 x
    rw [hSplit]
    exact List.mem_append_right _ hx
  have hQ13Split : Q 13=q13B581Row107++R := by
    dsimp only [R]
    rw [←hC10,List.take_append_drop]
  have hTable : B581Row107Q11Coverage.savedOutputs.all
      (fun row => decide
        ((row.1=q11SurvivorFive ∨ row.1=q11SurvivorSix) → row.2.1=0))=true := by
    decide +kernel
  have hEndpoint := of_decide_eq_true
    ((List.all_eq_true.mp hTable) (PhaseElevenSourceEndpoint Q 10) hCoverage.2)
  have hCut :
      ∀ (P : List Nat) (a l : Nat),
        (P=q11SurvivorFive ∨ P=q11SurvivorSix) →
        (a=1 ∨ a=10) → l≤1 →
        N152CarrySeparation.NeutralRunInverse.aligned P 1 0=survivorImage a →
        exitCarry P 1=l → (Q 11).take 10=P →
        Terminal16State ((P++K)++[10,13]) 6 ∧
          AlignedPaddedState K (R++[4]) l 1 0 3 2 0 := by
    intro P a l hP ha hl hFixed hForward hPrefix
    have hSource : exitCarry K.reverse 1=0 := by
      apply hEndpoint
      simpa only [PhaseElevenSourceEndpoint,hPrefix] using hP
    have hQ11Split : Q 11=P++K := by
      simpa only [hPrefix] using hSplit
    have hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned K l 1) := by
      intro x hx
      apply hImage x
      rw [hQ11Split,aligned_append,hForward]
      exact List.mem_append_right _ hx
    have hMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (P++K) 1 1) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (P++K) 1 1).reverse 0) 2=
        (q13B581Row107++R)++[4] := by
      let f := fun X : List Nat =>
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2
      have hSource : f (P++K)=Q 13++[4] :=
        Eq.mp (congrArg (fun X : List Nat => f X=Q 13++[4]) hQ11Split) hFull
      exact hSource.trans (congrArg (fun X : List Nat => X++[4]) hQ13Split)
    have hState : Terminal16State ((P++K)++[10,13]) 6 := by
      simpa only [hPrefix,List.append_assoc] using hTerminal
    exact ⟨hState,survivor_complete_cut P K R a l ha hl hFixed hForward
      hK hH hSource hMap⟩
  have hTarget : R++[4]=9::(R.tail++[4]) := by
    have hNine : R=9::R.tail := hEarlier.source_nine
    simpa only [List.cons_append] using
      congrArg (fun X : List Nat => X++[4]) hNine
  have hNonempty : R.tail++[4]≠[] := by
    intro hNil
    have hLength := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hFive :
      (Q 11).take 10=q11SurvivorFive →
        ∃ T, K=7::T ∧ Terminal16State (T++[10,13]) 1 ∧
          AlignedPaddedState T (R.tail++[4]) 0 1 0 6 2 0 := by
    intro hPrefix
    obtain ⟨hState,hMap⟩ := hCut q11SurvivorFive 1 1 (Or.inl rfl)
      (Or.inl rfl) (by decide) (by rfl) (by rfl) hPrefix
    have hTailState := (survivor_terminal_cuts K).1 hState
    rw [hTarget] at hMap
    exact survivor_five_next K (R.tail++[4]) hNonempty hTailState hMap
  have hSix :
      (Q 11).take 10=q11SurvivorSix →
        (∃ T, K=3::T ∧ Terminal16State (T++[10,13]) 1 ∧
          AlignedPaddedState T (R.tail++[4]) 0 1 0 6 2 0) ∨
        (∃ T, K=7::T ∧ Terminal16State (T++[10,13]) 5 ∧
          AlignedPaddedState T (R.tail++[4]) 0 1 0 6 2 1) := by
    intro hPrefix
    obtain ⟨hState,hMap⟩ := hCut q11SurvivorSix 10 0 (Or.inr rfl)
      (Or.inr rfl) (by decide) (by rfl) (by rfl) hPrefix
    have hTailState := (survivor_terminal_cuts K).2 hState
    rw [hTarget] at hMap
    exact survivor_six_next K (R.tail++[4]) hNonempty hTailState hMap
  exact ⟨hWhole,
    { earlier := hEarlier
      original_endpoints := hCoverage
      five_next := hFive
      six_next := hSix }⟩

#print axioms closing_b581_row107_survivor_next
end B581Row107Q11SurvivorSameWord
end UniformCapLeftTailDynamics
