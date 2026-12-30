import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineLateTwentySameWord
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyTwoResidualCut

/-! Attach phase22 to the SAME original U9 trace through canonical Q21.drop11.
The original phase20 trace supplies the phase22 image and complete map.
All previous records and all five original guards remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroNineLateTwentySameWord B581U9PhaseTwentyTwoResidualCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineLateTwentyTwoSameWord

structure ZeroNineLateTwentyTwoData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineLateTwentyData Q B
  image22_bounded : bounded (aligned (Q 21) 0 1)
  phase22_map : paddedScan (aligned (Q 21) 0 1) 0 1
    (4+exitCarry (aligned (Q 21) 0 1).reverse 1) 4=10::Q 23
  source_factorization : Q 21=u9PhaseTwentyOnePrefix
    (exitCarry ((Q 19).drop 11).reverse 0)++(Q 21).drop 11
  late : ∃ U, Q 23=u9PhaseTwentyThreePrefix
      (exitCarry ((Q 19).drop 11).reverse 0)
      (exitCarry ((Q 21).drop 11).reverse 1)++U ∧
    (Q 23).drop 10=U ∧ exitCarry ((Q 21).drop 11).reverse 1≤1 ∧
    Terminal16State (U++[13])
      (1+2*exitCarry ((Q 19).drop 11).reverse 0+
        exitCarry ((Q 21).drop 11).reverse 1) ∧
    AlignedPaddedState ((Q 21).drop 11) U 1 1 1
      (1+2*exitCarry ((Q 19).drop 11).reverse 0+
        exitCarry ((Q 21).drop 11).reverse 1) 4
      (exitCarry ((Q 21).drop 11).reverse 1) ∧
    paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
      (1+2*exitCarry ((Q 19).drop 11).reverse 0+
        exitCarry ((Q 21).drop 11).reverse 1+
        exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U

theorem closing_b581_row107_zero_nine_late_twenty_two_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineLateTwentyTwoData Q B := by
  have hOld := closing_b581_row107_zero_nine_late_twenty_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  obtain ⟨R,hAWord,hDrop,hT,hR,hr,hTForward,hRForward,
    hTNe,hRNe,hLength,hRState,hTRMap,hTRExact⟩ := hOld.2.2.late
  rcases hOld.2.2.phase20_sources.trace with
    ⟨h20Image,h20Row,hA,h20Map,h22Row,hAForward,hAReverse,h22Bound,h22Map,hRest⟩
  have hImage : bounded (aligned (Q 21) 0 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) h22Row) h22Bound
  have hMap : paddedScan (aligned (Q 21) 0 1) 0 1
      (4+exitCarry (aligned (Q 21) 0 1).reverse 1) 4=10::Q 23 := by
    simpa only [PhaseTwentyPrefix.phase22Prefix,h22Row,paddedScan] using h22Map
  have hWord : Q 21=u9PhaseTwentyOnePrefix
      (exitCarry ((Q 19).drop 11).reverse 0)++(Q 21).drop 11 := by
    change Q 21=B581U9PhaseTwentyResidualCut.u9PhaseTwentyOnePrefix
      (exitCarry ((Q 19).drop 11).reverse 0)++(Q 21).drop 11
    exact hAWord.trans (congrArg (fun A : List Nat =>
      B581U9PhaseTwentyResidualCut.u9PhaseTwentyOnePrefix
        (exitCarry ((Q 19).drop 11).reverse 0)++A) hDrop.symm)
  have hRCanonical : bounded ((Q 21).drop 11) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hDrop.symm) hR
  have hImageWord : bounded (aligned
      (u9PhaseTwentyOnePrefix (exitCarry ((Q 19).drop 11).reverse 0)++
        (Q 21).drop 11) 0 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 0 1)) hWord) hImage
  have hMapWord : paddedScan (aligned
      (u9PhaseTwentyOnePrefix (exitCarry ((Q 19).drop 11).reverse 0)++
        (Q 21).drop 11) 0 1) 0 1
      (4+exitCarry (aligned
        (u9PhaseTwentyOnePrefix (exitCarry ((Q 19).drop 11).reverse 0)++
          (Q 21).drop 11) 0 1).reverse 1) 4=10::Q 23 :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 0 1) 0 1
      (4+exitCarry (aligned A 0 1).reverse 1) 4=10::Q 23) hWord) hMap
  have hLate := phase22_u9_eleven_cell_complete_cut
    ((Q 21).drop 11) (Q 23) (exitCarry ((Q 19).drop 11).reverse 0)
    hr hRCanonical hImageWord hMapWord
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      image22_bounded := hImage
      phase22_map := hMap
      source_factorization := hWord
      late := hLate }⟩

#print axioms closing_b581_row107_zero_nine_late_twenty_two_data
end B581Row107ZeroNineLateTwentyTwoSameWord
end UniformCapLeftTailDynamics
