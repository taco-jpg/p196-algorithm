import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSeventeenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion

/-! The actual t16/o13/earlier-third11 row selects fourth13 and the same
phase42/44 five-prefix trace. Only existing generic producers are consumed;
no middle/t15 premise or new scalar classification is used. Complete parents,
terminal cuts and actual suffix identities remain. Source-only/native pending. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion

open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion


open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion

namespace PhaseFortyThreeSevenEightSixteenElevenThirteenSources

abbrev SixteenElevenThirteenFacts (Q : Nat → List Nat) : Prop :=
  ∃ U : List Nat,
    Q 39=11::6::11::13::U ∧ U=(Q 39).tail.tail.tail.tail ∧
    bounded U ∧ exitCarry U.reverse 1=1 ∧
    (Q 40).tail.tail.tail.headD 0=8 ∧
    exitCarry (Q 40).tail.tail.tail.reverse 1=0

/-- The generic actual phase39 prefix exclusion selects the first a9a row. -/
theorem sixteen_eleven_thirteen_select
    (Q : Nat → List Nat) (hFollowing : SixteenElevenFollowingTrace Q)
    (hEarly : PhaseThirtyOneThirtyEightTrace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q) :
    SixteenElevenFollowingTrace Q ∧
      (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
      SixteenElevenThirteenFacts Q := by
  refine ⟨hFollowing,⟨hEarly,h37⟩,?_⟩
  obtain ⟨hNew,h40,h42,hEarlier,h44,P,D,R,N,L,M,B,
    hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hPactual,hDactual,hRactual,
    hNactual,hLactual,hMactual,hBactual,hSources⟩ := hFollowing
  obtain ⟨hP,hD,hR,hN,hL,hPr,hRr,hDword,h40map,hNword,h42map,hMword,hMshape,
    p,d,U,F,X,Y,K,hPshape,hDshape,hRshape,hNshape,hLshape,
    hU,hF,hX,hY,hK,hFword,hYword,hBword,hXr,hKr,hRows,hInner40,hInner42⟩ :=
    hSources
  rcases hRows with h13 | h18
  · have hQ39selected : Q 39=11::6::11::13::U := by
      simpa only [hPshape,h13.1] using hQ39
    refine ⟨U,hQ39selected,?_,hU,h13.2.1,?_,?_⟩
    · simp only [hQ39selected,List.tail_cons]
    · simpa only [hQ40,hDshape,List.tail_cons,List.headD_cons] using h13.2.2.1
    · simpa only [hDactual] using h13.2.2.2
  · have hQ39bad : Q 39=11::6::11::18::U := by
      simpa only [hPshape,h18.1] using hQ39
    exact False.elim (actual_phase39_eighteen_prefix_impossible Q hEarly h37 U hQ39bad)

/-- The generic five-prefix producer consumes the same actual terminal4/16 cuts.
Its source-forward premise comes from the retained earlier parent, not t15. -/
theorem sixteen_eleven_five_sources
    (Q : Nat → List Nat) (hOnly : SixteenThirteenOnlyTrace Q)
    (hFollowing : SixteenElevenFollowingTrace Q) :
    SixteenThirteenOnlyTrace Q ∧ SixteenElevenFollowingTrace Q ∧
      MiddleThirteenElevenFiveTrace Q := by
  have hEarlier : SevenSevenEarlierTrace Q := hOnly.1.2.1
  have hPhase44 : SixteenPhase44Trace Q := hOnly.1.2.2
  have h13 : (Q 45).tail.tail.tail.headD 0=13 := hOnly.2.2.2.1
  have hVactualr : exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1=0 :=
    hOnly.2.2.2.2.2.1
  refine ⟨hOnly,hFollowing,?_⟩
  obtain ⟨hNew,h40,h42,hEarlier',h44,P,D,R,N,L,M,B,
    hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hPactual,hDactual,hRactual,
    hNactual,hLactual,hMactual,hBactual,hSources⟩ := hFollowing
  obtain ⟨hP,hD,hR,hN,hL,hPr,hRr,hDword,h40map,hNword,h42map,hMword,hMshape,
    p,d,U,F,X,Y,K,hPshape,hDshape,hRshape,hNshape,hLshape,
    hU,hF,hX,hY,hK,hFword,hYword,hBword,hXr,hKr,hRows,hInner40,hInner42⟩ :=
    hSources
  obtain ⟨LE,ME,WE,NE,ZE,YE,HE,hQ43E,hQ44E,hQ45E,hQ46E,hQ47E,hQ48E,hQ49E,
    hLE,hME,hWE,hNE,hZE,hYE,hHE,hLEne,hMEne,hWEne,hNEne,hZlen,hYlen,hHlen,
    hLEf,hLEr,hWEf,hWEr,hZEf,hZEr,hHEf,hHEr,hMEword,hNEword,hYEword,hRestEarly⟩ :=
    hEarlier
  have hLsame : LE=L :=
    (List.cons.inj (List.cons.inj (hQ43E.symm.trans hQ43)).2).2
  have hKf : exitCarry K 1=0 := by
    have hLf : exitCarry L 0=0 := by simpa only [hLsame] using hLEf
    simpa only [hLshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hLf
  obtain ⟨M44,B44,V,hQ44new,hQ45new,hM44,hB44,hM44shape,hFull44,hCut44⟩ :=
    hPhase44.2 h13
  have hBsame : B=B44 :=
    hBactual.trans (by simp only [hQ44new,hM44shape,List.tail_cons])
  have hB : bounded B := by simpa only [hBsame] using hB44
  have hWshape : WE=5::13::5::V :=
    (List.cons.inj (List.cons.inj (hQ45E.symm.trans hQ45new)).2).2
  have hV : bounded V := by
    intro x hx
    exact hWE x (by
      rw [hWshape]
      exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem 13
        (List.mem_cons_of_mem 5 hx)))
  have hVf : exitCarry V 0=1 := by
    simpa only [hWshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWEf
  have hVr : exitCarry V.reverse 1=0 := by
    simpa only [hQ45new,List.tail_cons] using hVactualr
  have hVne : V≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,exitCarry] using hVf
    exact (by decide : (0:Nat)≠1) hh
  have h44five : thirteenPhase44Tail B=(5::V)++[16] := by
    simpa only [hBsame] using hCut44
  obtain ⟨R43,E44,hKfive,hBeleven,hR43,hE44,hR43ne,hE44word,
    hR43f,hR43r,h42five,h44eleven,h44tail⟩ :=
    phase42_phase44_five_following_sources Y K B V
      hK hB hVne hKr hKf hBword hInner42 h44five
  refine ⟨R43,E44,V,Y,?_,?_,?_,hQ45new,hR43,hE44,hV,hY,hR43ne,hVne,
    hE44word,hR43f,hR43r,hVf,hVr,h42five,h44eleven,h44tail⟩
  · simpa only [hNshape] using hQ42
  · simpa only [hLshape,hKfive] using hQ43
  · simpa only [hMshape,hBeleven] using hQ44

abbrev SixteenElevenThirteenTrace (Q : Nat → List Nat) : Prop :=
  SixteenThirteenOnlyTrace Q ∧ SixteenElevenFollowingTrace Q ∧
    MiddleThirteenElevenFiveTrace Q ∧ PhaseThirtyOneThirtyEightTrace Q ∧
    PhaseThirtySevenFortyTerminalTrace Q ∧ SixteenElevenThirteenFacts Q

theorem sixteen_eleven_thirteen_sources
    (Q : Nat → List Nat) (hOnly : SixteenThirteenOnlyTrace Q)
    (hEarly : PhaseThirtyOneThirtyEightTrace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (h11 : (Q 39).tail.tail.headD 0=11) :
    SixteenElevenThirteenTrace Q := by
  have hFollowing : SixteenElevenFollowingTrace Q :=
    sixteen_thirteen_eleven_following Q hOnly.2.2.1 hOnly.2.1.2.1
      hOnly.2.1.2.2.2.2 hOnly.1.2.1 hOnly.1.2.2 hOnly.2.2.2.1 h11
  have hFive : MiddleThirteenElevenFiveTrace Q :=
    (sixteen_eleven_five_sources Q hOnly hFollowing).2.2
  have hSelected : SixteenElevenThirteenFacts Q :=
    (sixteen_eleven_thirteen_select Q hFollowing hEarly h37).2.2
  exact ⟨hOnly,hFollowing,hFive,hEarly,h37,hSelected⟩

theorem returning_phase43_seven_eight_sixteen_eleven_thirteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_seventeen_excluded Q h hsix hp hk7 h8
  have hTerminal := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  have hOnly : SixteenThirteenOnlyTrace Q := hKeep.1.2 h11 hone h16
  exact sixteen_eleven_thirteen_sources Q hOnly hTerminal.1 hTerminal.2 h39

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_thirteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_seventeen_excluded Q h P hrow12 h9 hk7 h8
  have hTerminal := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  have hOnly : SixteenThirteenOnlyTrace Q := hKeep.1.2 h11 hone h16
  exact sixteen_eleven_thirteen_sources Q hOnly hTerminal.1 hTerminal.2 h39

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenThirteenSources.sixteen_eleven_thirteen_select
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenThirteenSources.sixteen_eleven_five_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenThirteenSources.sixteen_eleven_thirteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenThirteenSources.returning_phase43_seven_eight_sixteen_eleven_thirteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenThirteenSources.returning_phase12_two_second9_seven_eight_sixteen_eleven_thirteen_sources

end PhaseFortyThreeSevenEightSixteenElevenThirteenSources
end UniformCapLeftTailDynamics
