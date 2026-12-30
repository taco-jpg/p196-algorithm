import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineLateSixteenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581SameWordPhaseEighteenImageBounds
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseEighteenOppositeDataCut

/-! Extend the SAME original U9 phase12/14/16 data through phase18.
The canonical Q17.drop11 is the source of the complete Q19 residual map.
The image bound comes from the original trace; no new premise is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroNineLateSixteenSameWord B581SameWordPhaseEighteenImageBounds
open B581U9PhaseEighteenOppositeDataCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineLateEighteenSameWord

structure ZeroNineLateEighteenData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroNineLateSixteenData Q B
  image18_bounded : bounded (aligned (Q 17) 1 1)
  source_factorization : (Q 17).drop 9=18::13::(Q 17).drop 11
  source_port_zero : exitCarry ((Q 17).drop 11).reverse 1=0
  late : ∃ P : List Nat,
    (Q 19).drop 9=12::16::P ∧ (Q 19).drop 11=P ∧
    Terminal16State (P++[4,10]) 7 ∧
    AlignedPaddedState ((Q 17).drop 11) (P++[4]) 1 1 0 7 2 0 ∧
    paddedScan (aligned ((Q 17).drop 11) 1 1) 0 0
      (7+exitCarry (aligned ((Q 17).drop 11) 1 1).reverse 0) 2=P++[4]

theorem closing_b581_row107_zero_nine_late_eighteen_data
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ZeroNineLateEighteenData Q B := by
  have hOld := closing_b581_row107_zero_nine_late_sixteen_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hImage : bounded (aligned (Q 17) 1 1) :=
    (closing_b581_whole_phase18_image_bounds Q B n hWhole hB9).2.2
  obtain ⟨J,L,M,N,hQ11,hTWord,hWWord,hBWord,hL,hM,hN,hs,hm,
    hJState,hLState,hJLMap,hJLExact,hLMMap,hLMExact,
    hVWord,hDropEleven,hNState,hMNMap,hMNExact,hNReverse⟩ := hOld.2.2.late
  have hFactor : (Q 17).drop 9=18::13::(Q 17).drop 11 :=
    hVWord.trans
      (congrArg (fun A : List Nat => 18::13::A) hDropEleven.symm)
  have hLate := b581_u9_phase18_opposite_complete_cut
    B (Q 17) (Q 19) ((Q 17).drop 11)
    hOld.2.2.bounds.row17_bounded hImage hOld.2.2.row107.phase16_18
    hOld.2.2.image_port_zero hFactor hNReverse
  exact ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      image18_bounded := hImage
      source_factorization := hFactor
      source_port_zero := hNReverse
      late := hLate }⟩

#print axioms closing_b581_row107_zero_nine_late_eighteen_data
end B581Row107ZeroNineLateEighteenSameWord
end UniformCapLeftTailDynamics
