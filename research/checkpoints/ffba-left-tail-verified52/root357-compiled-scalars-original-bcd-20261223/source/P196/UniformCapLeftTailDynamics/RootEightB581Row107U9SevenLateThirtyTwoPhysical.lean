import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateThirtyPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtyTwoCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseThirtyRemainderCarry

/-! Original D7 phase32 attachment with the SAME phase30 remainder.
The full accepted terminal interfaces and earlier q/s/v record remain.
Both the source/image carries and the q/sigma relation are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581U9SevenPhaseThirtyCut B581Row107U9SevenLateThirtyPhysical
open B581U9SevenPhaseThirtyTwoCut B581U9PhaseThirtyRemainderCarry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenLateThirtyTwoPhysical

structure U9SevenLateThirtyTwoOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateThirtyOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q
  image32_bounded : bounded (aligned (Q 31) 0 0)
  phase32_map : paddedScan (aligned (Q 31) 0 0) 1 0
    (3+exitCarry (aligned (Q 31) 0 0).reverse 0) 8=Q 33++[16]
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let q := exitCarry ((Q 21).drop 11).reverse 1
      let s := exitCarry ((Q 27).drop 9).reverse 1
      let W := (Q 31).drop 6
      let sigma := exitCarry W.reverse 0
      let u := exitCarry (aligned W 0 0).reverse 0
      ∃ V,
        Q 31=u9SevenPhaseThirtyOneSixPrefix++W ∧
        Q 33=u9SevenPhaseThirtyThreePrefix sigma++V ∧
        (Q 33).drop 6=V ∧ (Q 33).take 6=u9SevenPhaseThirtyThreePrefix sigma ∧
        bounded W ∧ bounded (aligned W 0 0) ∧ bounded V ∧
        V.length=W.length ∧ V≠[] ∧ W≠[] ∧ sigma≤1 ∧ u≤1 ∧
        Terminal16State (W++[10]) 3 ∧
        Terminal16State (V++[16,16]) (3+sigma) ∧
        AlignedPaddedState W (V++[16]) 0 0 0 (3+sigma) 8 sigma ∧
        paddedScan (aligned W 0 0) 1 0 (2+sigma+u) 8=V++[16] ∧
        sigma+(8+s+exitCarry ((Q 29).drop 9).reverse 1)/10=1 ∧
        ((q=0 ∧ sigma+s=1) ∨ (q=1 ∧ sigma=1))

theorem closing_b581_row107_u9_seven_late_thirty_two_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateThirtyTwoOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_thirty_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTrace := hOld.2.2.physical_trace
  have hTraceCopy := hTrace
  rcases hTraceCopy with
    ⟨h31,h31Forward,h31Reverse,h32Row,h32,h32Map,h33,hLater⟩
  have hImage : bounded (aligned (Q 31) 0 0) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) h32Row) h32
  have hMap : paddedScan (aligned (Q 31) 0 0) 1 0
      (3+exitCarry (aligned (Q 31) 0 0).reverse 0) 8=Q 33++[16] := by
    simpa only [PhaseThirtyTwoPrefix.phase32Prefix,h32Row,paddedScan]
      using h32Map
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hTrace
      image32_bounded := hImage
      phase32_map := hMap
      late := ?_ }⟩
  intro X hThree
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let s := exitCarry ((Q 27).drop 9).reverse 1
  let R := (Q 29).drop 7
  let W := (Q 31).drop 6
  let sigma := exitCarry W.reverse 0
  let u := exitCarry (aligned W 0 0).reverse 0
  obtain ⟨S,hQ29,hRWord,hR,hRReverse,hRImage,hQ31,hDrop31,hTake31,
      hS,hLength30,hSState,hRSFrame,hRSExact,hHead31,hTail31,hHead33⟩ :=
    hOld.2.2.late X hThree
  have hSCanonical : S=W := hDrop31.symm
  have hWord31 : Q 31=u9SevenPhaseThirtyOneSixPrefix++W :=
    hQ31.trans (congrArg (fun A : List Nat =>
      u9SevenPhaseThirtyOneSixPrefix++A) hSCanonical)
  have hW : bounded W :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hSCanonical) hS
  have hWState : Terminal16State (W++[10]) 3 :=
    Eq.mp (congrArg (fun A : List Nat => Terminal16State (A++[10]) 3)
      hSCanonical) hSState
  have hRExact : paddedScan (aligned R 0 1) 1 0
      (2+exitCarry (aligned R 0 1).reverse 0) 2=W :=
    hRSExact.trans hSCanonical
  obtain ⟨T,hBridge28,hWord27,hWord29,hDrop29,hTake29,hW27,hImage28,hT,
      hLength28,hs,hTState,hWTFrame,hWTExact⟩ :=
    hOld.2.2.earlier.earlier.earlier.late X hThree
  have hCorrelation := hOld.2.2.earlier.carry_relation X hThree
  have hComplement := phase30_remainder_carry_complement
    R ((Q 29).drop 9) W s hs hRWord hR hW hRImage hRExact
  have hBitCorrelation := phase30_phase28_carry_correlation
    R ((Q 29).drop 9) W q s hs hRWord hR hW hRImage hRExact hCorrelation
  have hImageWord : bounded (aligned (u9SevenPhaseThirtyOneSixPrefix++W) 0 0) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 0 0)) hWord31) hImage
  have hMapWord : paddedScan (aligned (u9SevenPhaseThirtyOneSixPrefix++W) 0 0)
      1 0 (3+exitCarry (aligned (u9SevenPhaseThirtyOneSixPrefix++W) 0 0).reverse 0)
      8=Q 33++[16] :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 0 0) 1 0
      (3+exitCarry (aligned A 0 0).reverse 0) 8=Q 33++[16]) hWord31) hMap
  obtain ⟨V,hQ33,hDrop33,hTake33,hV,hLength32,hVne,hWne,hSigma,hU,
      hVState,hFrame32,hExact32⟩ :=
    phase32_u9_seven_six_cell_complete_cut W (Q 33) hW h33 hImageWord hMapWord
  exact ⟨V,hWord31,hQ33,hDrop33,hTake33,hW,hFrame32.image_bounded,hV,
    hLength32,hVne,hWne,hSigma,hU,hWState,hVState,hFrame32,hExact32,
    hComplement,hBitCorrelation⟩

#print axioms closing_b581_row107_u9_seven_late_thirty_two_physical
end B581Row107U9SevenLateThirtyTwoPhysical
end UniformCapLeftTailDynamics
