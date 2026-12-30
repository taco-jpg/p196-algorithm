import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixExclusionSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroFourFirstCut

/-! Attach the H0/U4 first cut to the original SAME parent.
The five guards and the alternative U9 branch remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581PhaseSixC6TwelveElevenNineCut
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroSixExclusionSameWord
open B581Row107ZeroFourFirstCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroFourSameWord

structure ZeroFourData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroPhaseSixData Q B
  coupled : ∃ S F C D Y V : List Nat,
    Q 7=8::S ∧
    S++[4]=phase8FourThirteenSourcePrefix++(4::10::F) ∧
    (Q 9).drop 10=0::1::C ∧
    (Q 11).drop 10=7::4::D ∧
    Q 5=[7,12,7,5,3,10,9,12,11,17,10,10]++Y ∧
    Q 3=[12,12,10,6,4,10,8,11]++V ∧
    C6TwelveElevenNineData V (11::17::10::10::Y) ((Q 7).drop 11) ∧
    Terminal16State (Y++[10,13]) 9 ∧
    AlignedPaddedState Y (10::F) 1 1 0 2 2 1 ∧
    paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=10::F ∧
    Terminal16State (F++[10]) 8 ∧
    AlignedPaddedState F (C++[16]) 1 0 0 0 8 0 ∧
    paddedScan (aligned F 1 0) 0 0
      (exitCarry (aligned F 1 0).reverse 0) 8=C++[16] ∧
    Terminal16State (C++[16,16]) 0 ∧
    AlignedPaddedState C (D++[10]) 0 1 1 3 4 1 ∧
    paddedScan (aligned C 0 1) 0 1
      (3+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] ∧
    Terminal16State (D++[10,13]) 3 ∧
    AlignedPaddedState (4::D) (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0

theorem closing_b581_row107_zero_four_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ((∃ U : List Nat, (Q 11).drop 10=7::U ∧ U.headD 0=9) ∨ ZeroFourData Q B) := by
  have hJoined := closing_b581_row107_zero_four_nine_cases
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBase := hJoined.2.1
  obtain ⟨S,T,A,U,Y,V,hSeven,hSource,hExtended,hQ9,hQ11,hQ5,hQ3,hC6,
      hYState,hYMap,hYScan,hTState,hTMap,hTScan,hAState,hAMap,hAScan,
      hUState,hUMap,hUHeads,hTHeads⟩ := hBase.coupled
  have hAllowed := hJoined.2.2 U hQ11
  rcases hAllowed with hFour | hNine
  · cases U with
    | nil =>
      change (0 : Nat)=4 at hFour
      omega
    | cons u D =>
      have hUFour : u=4 := by simpa only [List.headD_cons] using hFour
      obtain ⟨F,C,hTTen,hAOne,hFState,hFMap,hFScan,hCState,hCMap,hCScan⟩ :=
        phase8_phase10_zero_four_first_cut T A D
          hTState hTMap hTScan hTHeads hAState
          (by simpa only [hUFour,List.cons_append] using hAMap)
          (by simpa only [hUFour,List.cons_append] using hAScan)
      have hDState : Terminal16State (D++[10,13]) 3 :=
        terminal16_normal_step (D++[10,13]) 1 4
          (by simpa only [hUFour,List.cons_append] using hUState)
          (by decide) (by decide)
      refine ⟨hWhole,hBase,Or.inr { earlier := hBase, coupled := ?_ }⟩
      exact ⟨S,F,C,D,Y,V,hSeven,
        by simpa only [hTTen] using hSource,
        by simpa only [hAOne] using hQ9,
        by simpa only [hUFour] using hQ11,
        hQ5,hQ3,hC6,hYState,
        by simpa only [hTTen] using hYMap,
        by simpa only [hTTen] using hYScan,
        hFState,hFMap,hFScan,hCState,hCMap,hCScan,hDState,
        by simpa only [hUFour] using hUMap⟩
  · exact ⟨hWhole,hBase,Or.inl ⟨U,hQ11,hNine⟩⟩

#print axioms closing_b581_row107_zero_four_cases
end B581Row107ZeroFourSameWord
end UniformCapLeftTailDynamics
