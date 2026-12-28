import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateFifteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources

/-! The remaining late fifth10 source split on the same physical words.
The complete earlier trace and both old physical outputs are retained.
The two rows select actual Q39 sixth13 or sixth14; neither row is excluded.
All full phase40/42/44 terminal maps and actual reflected ports remain. -/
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

namespace PhaseFortyThreeSevenEightSixteenLateTenSources

def LateTenSourceRows (a r g q w : Nat) : Prop :=
  (a=13 ∧ r=1 ∧ g=8 ∧ w=10) ∨
  (a=14 ∧ r=0 ∧ g=9 ∧ w=11+q)

def SixteenLateTenActual (Q : Nat → List Nat) : Prop :=
  ∃ (a g w : Nat) (B H C Z R E V : List Nat),
    Q 39=11::6::11::13::10::a::B ∧
    Q 40=2::14::3::8::2::g::H ∧
    Q 41=10::7::8::11::10::w::C ∧
    Q 42=1::15::17::3::2::Z ∧ Q 43=6::7::14::11::5::R ∧
    Q 44=12::15::9::3::11::E ∧ Q 45=8::9::5::13::5::V ∧
    bounded B ∧ bounded H ∧ bounded C ∧ bounded Z ∧
    bounded R ∧ bounded E ∧ bounded V ∧
    B≠[] ∧ C≠[] ∧ R≠[] ∧ V≠[] ∧
    exitCarry C.reverse 1=0 ∧
    exitCarry (a::B).reverse 1=1 ∧ exitCarry (w::C).reverse 1=1 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
    Z=N152CarrySeparation.NeutralRunInverse.aligned (w::C) 1 1 ∧
    elevenFollowingPhase40 8 (2::g::H)=(10::w::C)++[10] ∧
    elevenFollowingPhase40 2 (g::H)=(w::C)++[10] ∧
    elevenFollowingPhase40 g H=C++[10] ∧
    elevenFollowingPhase42 (2::Z)=(5::R)++[4] ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned R 0 0 ∧
    thirteenElevenPhase44Tail E=V++[16] ∧
    exitCarry R 0=0 ∧ exitCarry R.reverse 0=0 ∧
    exitCarry V 0=1 ∧ exitCarry V.reverse 1=0 ∧
    exitCarry H.reverse 1≤1 ∧
    ThirteenTenSourceRows a (exitCarry B.reverse 1) g
      (exitCarry H.reverse 1) w (exitCarry C.reverse 1) ∧
    LateTenSourceRows a (exitCarry B.reverse 1) g (exitCarry H.reverse 1) w ∧
    LateEarlierHeadRows w (Z.headD 0) (R.headD 0)
      (exitCarry R.tail.reverse 0) (E.headD 0) (V.headD 0)

abbrev SixteenElevenLateTenSourceTrace (Q : Nat → List Nat) : Prop :=
  SixteenElevenLateFifthTenTrace Q ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    SixteenLateTenActual Q

theorem returning_sixteen_late_ten_actual_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hTrace : SixteenElevenLateEarlierTrace Q)
    (h10 : (Q 39).tail.tail.tail.tail.headD 0=10) :
    SixteenElevenLateTenSourceTrace Q := by
  have hKeep := hTrace
  have hEarlier := returning_phase37_forty_terminal_trace Q h
  have h37Keep := hEarlier.2
  have hBase : SixteenElevenTenFifteenTrace Q := hTrace.1.1
  obtain ⟨u,f,A,G,W,Z,R,h39,h40,h41,h42,h43,hAid,hGid,hWid,hZid,hRid,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hWr,hUf,h40cut,h42cut⟩ := hBase.2
  have hu10 : u=10 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h10
  have hAf : exitCarry A.reverse 1=1 ∧ f=2 := by
    rcases hUf with h10row | h15row
    · exact ⟨h10row.2.1,h10row.2.2⟩
    · have hbad : (15:Nat)=10 := h15row.1.symm.trans hu10
      exact False.elim ((by decide : (15:Nat)≠10) hbad)
  have h40selected : elevenFollowingPhase40 8 (2::G)=(10::W)++[10] := by
    simpa only [hAf.2] using h40cut
  have hAne := thirteen_ten_source_ne_nil A G W hGword h40selected
  obtain ⟨T37,S38,L39,h37,hT37,hT37ne,hT37f,hT37r,hS38word,hS38,
    h38,hL39word,hL39,hQ39,hL39f,hL39r,hQ40,hQ40bound,h37f1,h37f0,
    hTerminalPair,hTerminalState,h37last,h37dropLast⟩ := h37Keep
  have h38whole : phase8Prefix S38 8=11::6::11::13::10::A := by
    have hw : phase8Prefix S38 8=Q 39 := hL39word.symm.trans hQ39.symm
    simpa only [h39,hu10] using hw
  obtain ⟨D38,i,p,hD38,hi,hA38,hPad,hAhead⟩ :=
    phase38_thirteen_ten_complete_remainder S38 A hS38 hAne h38whole
  obtain ⟨a,B,g,H,w,C,hAword,hGshape,hWword,hB,hH,hC,hBne,hCne,
    hHword,hSourceRows,hquot,h40middle,h40tail⟩ :=
    thirteen_ten_same_word_sources A G W hA hG hW hAf.1 hWr
      hGword hAhead h40selected
  obtain ⟨f',G',W',Z',R',E,V,h40',h41',h42',h43',h44,h45,
    hG',hW',hZ',hR',hE,hV,hRne',hVne,hWr',hR0,hRr,hV0,hVr,
    hf',hFacts,hW12⟩ := hTrace.2
  have hWsame : W'=W := by
    have ht := congrArg (fun X : List Nat => X.tail.tail.tail.tail.tail)
      (h41'.symm.trans h41)
    simpa only [List.tail_cons] using ht
  have hWprimeword : W'=w::C := hWsame.trans hWword
  obtain ⟨hLate40,hLateZ,hLate42,hLateE,hLate44,hGne',hWne',hZne',
    hWtail0,hEarlierRows,hWset,hZset,hRset,hW12f⟩ := hFacts
  have hCzero : exitCarry C.reverse 1=0 := by
    simpa only [hWprimeword,List.tail_cons] using hWtail0
  have hRows : LateTenSourceRows a (exitCarry B.reverse 1)
      g (exitCarry H.reverse 1) w := by
    rcases hSourceRows with h0 | h1 | h2
    · have hbad : (0:Nat)=1 := hCzero.symm.trans h0.2.2.2.2
      exact False.elim ((by decide : (0:Nat)≠1) hbad)
    · exact Or.inl h1
    · exact Or.inr h2
  have hq : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have h39new : Q 39=11::6::11::13::10::a::B := by
    simpa only [hu10,hAword] using h39
  have h40new : Q 40=2::14::3::8::2::g::H := by
    simpa only [hAf.2,hGshape] using h40
  have h41new : Q 41=10::7::8::11::10::w::C := by
    simpa only [hWword] using h41
  have hArnew : exitCarry (a::B).reverse 1=1 := by
    simpa only [hAword] using hAf.1
  have hWrnew : exitCarry (w::C).reverse 1=1 := by
    simpa only [hWword] using hWr
  have hZnew : Z'=N152CarrySeparation.NeutralRunInverse.aligned (w::C) 1 1 := by
    simpa only [hWprimeword] using hLateZ
  have h40full : elevenFollowingPhase40 8 (2::g::H)=(10::w::C)++[10] := by
    simpa only [hGshape,hWword] using h40selected
  have hLateRows : LateEarlierHeadRows w (Z'.headD 0) (R'.headD 0)
      (exitCarry R'.tail.reverse 0) (E.headD 0) (V.headD 0) := by
    simpa only [hWprimeword,List.headD_cons] using hEarlierRows
  exact ⟨⟨hKeep,h10⟩,hEarlier,a,g,w,B,H,C,Z',R',E,V,
    h39new,h40new,h41new,h42',h43',h44,h45,
    hB,hH,hC,hZ',hR',hE,hV,hBne,hCne,hRne',hVne,
    hCzero,hArnew,hWrnew,hHword,hZnew,h40full,h40middle,h40tail,
    hLate42,hLateE,hLate44,hR0,hRr,hV0,hVr,hq,hSourceRows,hRows,hLateRows⟩

theorem returning_sixteen_late_ten_source_split
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hTrace : SixteenElevenLateEarlierTrace Q) :
    SixteenElevenLateTenSourceTrace Q := by
  have hTen := returning_sixteen_late_fifth_ten_sources Q h hTrace
  exact returning_sixteen_late_ten_actual_sources Q h hTen.1 hTen.2

theorem returning_phase43_seven_eight_sixteen_eleven_late_ten_source_split
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (   (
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q) := by
  have hKeep := returning_phase43_seven_eight_sixteen_eleven_late_fifth_ten_sources Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  have hTen := hKeep.2 h11 hone h16 h39
  exact returning_sixteen_late_ten_actual_sources Q h hTen.1 hTen.2

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_late_ten_source_split
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (   (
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_eleven_late_fifth_ten_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  have hTen := hKeep.2 h11 hone h16 h39
  exact returning_sixteen_late_ten_actual_sources Q h hTen.1 hTen.2

#print axioms returning_sixteen_late_ten_actual_sources
#print axioms returning_sixteen_late_ten_source_split
#print axioms returning_phase43_seven_eight_sixteen_eleven_late_ten_source_split
#print axioms returning_phase12_two_second9_seven_eight_sixteen_eleven_late_ten_source_split
end PhaseFortyThreeSevenEightSixteenLateTenSources
end UniformCapLeftTailDynamics
