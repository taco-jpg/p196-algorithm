import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineLateEighteenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581SameWordPhaseTwentySources
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyResidualCut

/-! Attach the complete shared phase20 residual to the SAME original five guards.
The source tail is the canonical Q19.drop11 from the retained phase18 record.
Every original forward port, border and earlier case remains.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroNineLateEighteenSameWord B581SameWordPhaseTwentySources
open B581U9PhaseTwentyResidualCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineLateTwentySameWord

structure ZeroNineLateTwentyData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineLateEighteenData Q B
  phase20_sources : B581WholePhaseTwentySources Q B
  source_factorization : Q 19=u9PhaseNineteenPrefix++(Q 19).drop 11
  late : ∃ R, Q 21=u9PhaseTwentyOnePrefix
      (exitCarry ((Q 19).drop 11).reverse 0)++R ∧
    (Q 21).drop 11=R ∧ bounded ((Q 19).drop 11) ∧ bounded R ∧
    exitCarry ((Q 19).drop 11).reverse 0≤1 ∧
    exitCarry ((Q 19).drop 11) 1=0 ∧ exitCarry R 1=1 ∧
    (Q 19).drop 11≠[] ∧ R≠[] ∧ R.length=((Q 19).drop 11).length ∧
    Terminal16State (R++[16,16]) (4+exitCarry ((Q 19).drop 11).reverse 0) ∧
    AlignedPaddedState ((Q 19).drop 11) (R++[16]) 1 0 0
      (4+exitCarry ((Q 19).drop 11).reverse 0) 8
      (exitCarry ((Q 19).drop 11).reverse 0) ∧
    paddedScan (aligned ((Q 19).drop 11) 1 0) 1 0
      (3+exitCarry ((Q 19).drop 11).reverse 0+
        exitCarry (aligned ((Q 19).drop 11) 1 0).reverse 0) 8=R++[16]

theorem closing_b581_row107_zero_nine_late_twenty_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineLateTwentyData Q B := by
  have hOld := closing_b581_row107_zero_nine_late_eighteen_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hSources : B581WholePhaseTwentySources Q B :=
    (closing_b581_whole_phase20_sources Q B n hWhole hB9).2
  obtain ⟨P,hDropNine,hDropEleven,hPState,hPMap,hPExact⟩ := hOld.2.2.late
  have hPrefix : (Q 19).take 9=[13,5,13,12,5,0,5,13,11] := by
    simpa only [hOld.2.2.earlier.image_port_zero,Nat.reduceAdd]
      using hOld.2.2.earlier.row107.phase16_18.phase19_prefix
  have hTail : (Q 19).drop 9=12::16::(Q 19).drop 11 :=
    hDropNine.trans
      (congrArg (fun A : List Nat => 12::16::A) hDropEleven.symm)
  have hWord : Q 19=u9PhaseNineteenPrefix++(Q 19).drop 11 := by
    calc
      Q 19=(Q 19).take 9++(Q 19).drop 9 :=
        (List.take_append_drop 9 (Q 19)).symm
      _=[13,5,13,12,5,0,5,13,11]++(12::16::(Q 19).drop 11) := by
        rw [hPrefix,hTail]
      _=u9PhaseNineteenPrefix++(Q 19).drop 11 := by rfl
  have hLate := phase20_u9_eleven_cell_complete_cut
    (Q 19) (Q 21) ((Q 19).drop 11) hWord
    hSources.earlier.row19_bounded hSources.target_bounded
    hSources.image_bounded hSources.source_forward
    hSources.target_forward hSources.phase20_map
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      phase20_sources := hSources
      source_factorization := hWord
      late := hLate }⟩

#print axioms closing_b581_row107_zero_nine_late_twenty_data
end B581Row107ZeroNineLateTwentySameWord
end UniformCapLeftTailDynamics
