import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581CommonPhaseTwoSourceTwoSameWord

/-! Attach the original phase2 source-two record to the SAME Q3 word
of the H0/U9 composition. The earlier alternatives, literal borders,
forward carry and complete source/image inlets remain retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen
open B581Row107ZeroPhaseSixSameWord B581Row107ZeroNineSameWord
open B581CommonPhaseTwoZeroSameWord B581CommonPhaseTwoSourceTwoSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNinePhaseTwoSameWord

structure ZeroNinePhaseTwoData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineData Q B
  common_zero : B581CommonPhaseTwoZeroResidual Q 6
  common_source_two : B581CommonPhaseTwoSourceTwoResidual Q 6
  coupled : ∃ C Z P : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14]++C ∧
    Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++Z ∧
    ZeroNinePhaseFourCases C Z ∧
    Q 1=13::16::7::0::2::P ∧
    exitCarry P 0=0 ∧ Terminal16State (P++[10]) 2 ∧
    AlignedPaddedState P ((10::8::11::13::14::C)++[16]) 0 0 0 4 8 0 ∧
    paddedScan (aligned P 0 0) 0 0
      (4+exitCarry (aligned P 0 0).reverse 0) 8=
      (10::8::11::13::14::C)++[16]

theorem closing_b581_row107_zero_nine_phase_two_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ((∃ U : List Nat, (Q 11).drop 10=7::U ∧
        (U.headD 0=4 ∨ U.headD 0=6)) ∨ ZeroNinePhaseTwoData Q B) := by
  have hRefined := closing_b581_row107_zero_nine_cases
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  rcases hRefined.2.2 with hSmall | hNine
  · exact ⟨hWhole,hRefined.2.1,Or.inl hSmall⟩
  · have hQ7Eight : (Q 7).take 8=[8,11,10,7,8,8,1,6] := by
      have hh := congrArg (fun W : List Nat => W.take 8) hNine.earlier.q7_prefix
      simpa [List.take_take] using hh
    have hOld := closing_q7_common_phase2_source_two
      Q B n 6 (Or.inr rfl) hWhole hQ7Eight
    obtain ⟨S,F,E,J,Z,C,hSeven,hSource,hQ9,hQ11,hQ5,hQ3,hC6,
        hZState,hZMap,hZScan,hFState,hFMap,hFScan,hEState,hEMap,hEScan,
        hJReverse,hFHeads,hUState,hUMap,hCLiteral,hCMap,hCImage,hCScan,hCases⟩ :=
      hNine.coupled
    obtain ⟨X,H,P,hOldQ5,hResidual,hSix,hOldQ3,hHState,hHMap,hHImage,hHScan,
        hHead,hQ1,hPForward,hPState,hPMap,hPScan⟩ := hOld.2.2
    have hHWord : H=10::8::11::13::14::C := by
      have hh := congrArg (fun W : List Nat => W.drop 5) (hOldQ3.symm.trans hQ3)
      simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
        List.drop_zero] using hh
    have hPMapSame :
        AlignedPaddedState P ((10::8::11::13::14::C)++[16]) 0 0 0 4 8 0 := by
      simpa only [hHWord] using hPMap
    have hPScanSame : paddedScan (aligned P 0 0) 0 0
        (4+exitCarry (aligned P 0 0).reverse 0) 8=
        (10::8::11::13::14::C)++[16] := by
      simpa only [hHWord] using hPScan
    refine ⟨hWhole,hRefined.2.1,Or.inr {
      earlier := hNine
      common_zero := hOld.2.1
      common_source_two := hOld.2.2
      coupled := ?_ }⟩
    exact ⟨C,Z,P,hQ3,hQ5,hCases,hQ1,hPForward,hPState,hPMapSame,hPScanSame⟩

#print axioms closing_b581_row107_zero_nine_phase_two_data
end B581Row107ZeroNinePhaseTwoSameWord
end UniformCapLeftTailDynamics
