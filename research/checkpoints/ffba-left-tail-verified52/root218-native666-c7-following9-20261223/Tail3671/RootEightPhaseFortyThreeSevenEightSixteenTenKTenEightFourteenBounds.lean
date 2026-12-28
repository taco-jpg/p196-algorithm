import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenKTenEightFourteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenFourteenEightFollowing

/-! Same-Q phase33 residual bounds for the guarded K10/output8/source14 arm.
Both complete physical parent outputs and all original guards are retained.
The suffix is identified by its full actual Q33 word; no new word is selected.
SOURCE_ONLY: complete author/API, independent peer and native checks pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenSevenNoEight PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion
open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion
open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseFortyThreeSevenEightSixteenElevenThirteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightForced
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixCommonSources
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseEighteenPrefix PhaseThirtyTwoPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen
open PhaseThirtyThirtyEightFifteenEightExclusion PhaseTwentyEightPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeSources
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeResidual
open PhaseThirtyThirtyEightFifteenThreeExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000



open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
open PhaseFortyThreeSevenEightSixteenLateFifteenExclusion

open PhaseFortyThreeSevenEightSixteenLateTenSources
open PhaseFortyThreeSevenEightSixteenLateTenThirteenExclusion
open PhaseFortyThreeSevenEightSixteenLateTenFourteenExclusion

open PhaseFortyThreeSevenEightSixteenTenHighSources

open PhaseFortyThreeSevenEightSixteenTenOnly
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

open PhaseFortyThreeSevenEightSixteenTenLateSources


open PhaseFortyThreeSevenEightSixteenTenTwelveExclusion
open PhaseThirtySixThirtyEightTenThirteenSources

open PhaseFortyThreeSevenEightSixteenTenKTenEarlierSources
open PhaseThirtyFourThirtySixFourCellSources PhaseThirtyFourThirtySixThreeSevenSources
open PhaseThirtyFiveOnePullback
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion

open PhaseFortyThreeSevenEightSixteenTenKTenPhaseThirtyFourSources
open PhaseThirtyTwoThirtyFourSmallOpeningActual
open PhaseThirtyThreeTwelveCoupledTrace


open PhaseFortyThreeSevenEightSixteenTenKTenSmallPreimageSources
open PhaseThirtyFourThirtyEightElevenEightObstruction


open PhaseFortyThreeSevenEightSixteenTenKTenEightPreimages
open PhaseThirtyTwoThirtyEightNineEightObstruction

open PhaseFortyThreeSevenEightSixteenTenKTenEightSixteenSources
open PhaseThirtyFourThirtyEightSixteenEightSources
open PhaseThirtyFourSixteenSevenAlignedSources
open PhaseThirtyThreeTwelvePreimage


open PhaseFortyThreeSevenEightSixteenTenKTenEightFollowingSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightSixteenTenKTenEightLateSources
open PhaseThirtySixThirtyEightSixteenSevenFollowingSources
open PhaseThirtyTwoThirtyFourSixteenSevenNineSources

open PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenSources
open PhaseThirtyTwoSeventeenFourteenEightFollowing

namespace PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenBounds

abbrev TenKTenEightFourteenBoundsActual (Q : Nat → List Nat) : Prop :=
  TenKTenEightFourteenActual Q ∧
    ∀ E : List Nat, Q 33=12::9::10::18::17::14::8::E →
      bounded E ∧ E≠[] ∧ exitCarry E 0=1 ∧ exitCarry E.reverse 1=1 ∧
      9≤E.headD 0 ∧ E.headD 0≤12 ∧
      (E.headD 0=12 → exitCarry E.tail.reverse 1=0)

abbrev SixteenTenKTenEightFourteenBoundsTrace (Q : Nat → List Nat) : Prop :=
  SixteenTenKTenEightFourteenTrace Q ∧
    ((Q 43).tail.tail.tail.tail.headD 0=10 →
      (Q 39).tail.tail.tail.tail.headD 0=8 →
      TenKTenEightFourteenBoundsActual Q)

theorem kten_eight_fourteen_bounds_actual
    (Q : Nat → List Nat) (hActual : TenKTenEightFourteenActual Q) :
    TenKTenEightFourteenBoundsActual Q := by
  have hWhole := hActual
  obtain ⟨hPrior,hKTen,u0,i0,L0,B,D,U,W,E,P,V1,F,T,K,R,h33new,h34new,h35new,h36new,h37new,h38new,h39new,h40new,h41new,h42new,h43new,hL0,hB,hD,hU,hW,hE,hP,hV1,hF,hT,hK,hR,hL0ne,hBne,hDne,hEne,hV1ne,hRne,hui,hBf,hBr,hDf,hDr,hUr,hEf,hEr,hV1r,hTr,hRf,hUword,hWword,hPword,hFword1,hKword,hSmallNew,h32new,h34cut,h36cut,h38cut,h40cut,h42cut⟩ := hActual
  have hBounds := phase32_ten_eighteen_seventeen_fourteen_eight_actual_bounds
    L0 E u0 i0 hL0 hE hui hEr h32new
  refine ⟨hWhole,?_⟩
  intro E0 hE0word
  have hSame : E0=E := by
    simpa only [List.tail_cons] using
      congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail)
        (hE0word.symm.trans h33new)
  subst E0
  exact ⟨hE,hBounds.2.1,hEf,hEr,hBounds.2.2.1,
    hBounds.2.2.2.1,hBounds.2.2.2.2⟩

theorem returning_sixteen_ten_kten_eight_fourteen_bounds_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hKeep : SixteenTenKTenEightFourteenTrace Q) :
    SixteenTenKTenEightFourteenBoundsTrace Q := by
  refine ⟨hKeep,?_⟩
  intro h10 h8
  exact kten_eight_fourteen_bounds_actual Q (hKeep.2 h10 h8)

theorem returning_phase43_seven_eight_sixteen_ten_kten_eight_fourteen_bounds_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (    (
    (
    (
   (
   (
    (
    (
    (
    (
    (
    (    (   (
(
(
((((
(
((((  (((((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0≠11)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenOnlyTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenRefinedTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEarlierTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenPhase34Trace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenSmallPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightFollowingTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenTenKTenEightFourteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenTenKTenEightFourteenBoundsTrace Q) := by
  have hKeep := PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenSources.returning_phase43_seven_eight_sixteen_ten_kten_eight_fourteen_sources Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact returning_sixteen_ten_kten_eight_fourteen_bounds_sources Q h
    (hKeep.2 h11 hone h16)

theorem returning_phase12_two_second9_seven_eight_sixteen_ten_kten_eight_fourteen_bounds_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (    (
    (
    (
   (
   (
    (
    (
    (
    (
    (
    (    (   (
(
(
((((
(
((((  (((((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0≠11)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenOnlyTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenRefinedTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEarlierTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenPhase34Trace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenSmallPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightFollowingTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenTenKTenEightFourteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenTenKTenEightFourteenBoundsTrace Q) := by
  have hKeep := PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenSources.returning_phase12_two_second9_seven_eight_sixteen_ten_kten_eight_fourteen_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact returning_sixteen_ten_kten_eight_fourteen_bounds_sources Q h
    (hKeep.2 h11 hone h16)

#print axioms kten_eight_fourteen_bounds_actual
#print axioms returning_sixteen_ten_kten_eight_fourteen_bounds_sources
#print axioms returning_phase43_seven_eight_sixteen_ten_kten_eight_fourteen_bounds_sources
#print axioms returning_phase12_two_second9_seven_eight_sixteen_ten_kten_eight_fourteen_bounds_sources

end PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenBounds
end UniformCapLeftTailDynamics
