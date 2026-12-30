import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenCoupled
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SurvivorSameWord

/-! Coupled Q7/Q9/Q11/Q13 residuals for original Q9D and Q11 survivorFive.
All words belong to the SAME whole Q/B/n. Fixed cut10 stays independent of n;
the earlier endpoint and complete phase14/16/18 alternatives remain first.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseNineElevenSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseThirteenCommonSixTerminalCut PhaseSixteenEighteenB581ForwardSources
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Row107PhaseEightFourThirteen B581Row107PhaseEightFourThirteenBoundary
open B581Row107PhaseEightFourThirteenSameWord
open B581Row107Q9FourThirteenCut B581Row107Q9FourThirteenNext
open B581Row107FourThirteenCoupled
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9FourThirteenSameWord

structure B581Row107Q9FourThirteenData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : B581Row107Q11SurvivorData Q B
  q9_prefix : (Q 9).take 10=q9FourThirteenPrefix
  q11_prefix : (Q 11).take 10=q11SurvivorFive
  source_bounded : bounded ((Q 9).drop 10)
  image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 1 1)
  source_reverse : exitCarry ((Q 9).drop 10).reverse 1=0
  source_terminal_marker : Terminal16State (13::((Q 9).drop 10++[16,16])) 3
  phase10_residual :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 1 1)
      0 1 (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 1 1).reverse 1) 4=
      (Q 11).drop 10++[10]
  coupled :
    ∃ S Z U, Q 7=8::S ∧ S++[4]=phase8FourThirteenSourcePrefix++Z ∧
      PhaseEightFourThirteenResidual Z ((Q 9).drop 10) ∧
      (Q 11).drop 10=7::U ∧ Terminal16State (U++[10,13]) 1 ∧
      AlignedPaddedState U (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0 ∧
      FourThirteenCoupledCases Z ((Q 9).drop 10) U

theorem closing_b581_row107_q9_four_thirteen_refinement
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ B581Row107Q9FourThirteenData Q B := by
  have hData := (closing_b581_row107_survivor_next Q B n hWhole hB9 hC10).2
  have hNine : PhaseNineElevenPredecessorPrefix Q B n := hWhole.1.1.1.1.1.1
  rcases hNine with
    ⟨hEarlier,_,hQ9,_,hQ10,_,_,_,hFull,hTerminal,_,_,_,_,_,_,_⟩
  have hQ10Bound : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hQ10] using hEarlier.1.2.1
  let H := (Q 9).drop 10
  let K := (Q 11).drop 10
  have hQ9Split : Q 9=q9FourThirteenPrefix++H := by
    dsimp only [H]
    rw [←hQ9Ten,List.take_append_drop]
  have hQ11Split : Q 11=q11SurvivorFive++K := by
    dsimp only [K]
    rw [←hQ11Ten,List.take_append_drop]
  have hH : bounded H := fun z hz => hQ9 z
    (by rw [hQ9Split]; exact List.mem_append_right _ hz)
  have hForward : exitCarry q9FourThirteenPrefix 1=1 := by rfl
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 1 1) := by
    intro z hz
    apply hQ10Bound z
    rw [hQ9Split,aligned_append,hForward]
    exact List.mem_append_right _ hz
  have hFixedState : Terminal16State ((q9FourThirteenPrefix++H)++[16,16]) 8 :=
    Eq.mp
      (congrArg (fun X : List Nat => Terminal16State (X++[16,16]) 8) hQ9Split)
      hTerminal
  have hFixedMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (q9FourThirteenPrefix++H) 1 1)
      0 1 (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          (q9FourThirteenPrefix++H) 1 1).reverse 1) 4=
      (q11SurvivorFive++K)++[10] := by
    let f := fun X : List Nat =>
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4
    have hSource : f (q9FourThirteenPrefix++H)=Q 11++[10] :=
      Eq.mp (congrArg (fun X : List Nat => f X=Q 11++[10]) hQ9Split) hFull
    exact hSource.trans (congrArg (fun X : List Nat => X++[10]) hQ11Split)
  obtain ⟨hHReverse,hMarker,hResidual10⟩ :=
    q9_four_thirteen_complete_cut H K hH hImage hFixedState hFixedMap
  obtain ⟨S,Z,hSeven,hSource,hResidual8⟩ :=
    (closing_q9_four_thirteen_phase8_cut Q B n hWhole hQ9Ten).2
  obtain ⟨U,hK,hUState,hUMap⟩ := hData.five_next hQ11Ten
  have hAligned : AlignedPaddedState H (7::(U++[10])) 1 1 1 6 4 0 :=
    { source_bounded := hH
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hHReverse
      source_reverse_bit := by decide
      scan := ⟨0,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned H 1 1).reverse 1,
        by decide,by omega,
        by simpa only [K,hK,List.cons_append] using hResidual10⟩ }
  have hCases10 := q9_four_thirteen_phase10_next H U hMarker hAligned
  have hCoupled := phase8_phase10_four_thirteen_coupled Z H U hResidual8 hCases10
  exact ⟨hWhole,{
    earlier := hData
    q9_prefix := hQ9Ten
    q11_prefix := hQ11Ten
    source_bounded := hH
    image_bounded := hImage
    source_reverse := hHReverse
    source_terminal_marker := hMarker
    phase10_residual := hResidual10
    coupled := ⟨S,Z,U,hSeven,hSource,hResidual8,hK,hUState,hUMap,hCoupled⟩ }⟩

end B581Row107Q9FourThirteenSameWord
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107Q9FourThirteenSameWord.closing_b581_row107_q9_four_thirteen_refinement
