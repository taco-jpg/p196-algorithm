import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightFifteenEightPrefixes
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages

/-! The actual late fifteen/eight predecessors force phase35's sixth cell16.
Every prefix is attached to the same Q through the complete phase38/36/34
terminal equations. Both inherited physical producer outputs are retained.
Source review and native verification remain pending. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen

private theorem phase40_next_source_length
    (B W : List Nat)
    (hrow : EarlierNextRows (B.headD 0) (exitCarry B.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned B 0 1).headD 0))
    (h40 : elevenFollowingPhase40 8
      (11::18::N152CarrySeparation.NeutralRunInverse.aligned B 0 1)=(10::W)++[10]) :
    2≤B.length := by
  cases B with
  | nil =>
    simp only [EarlierNextRows,List.headD_nil] at hrow
    omega
  | cons b C =>
    cases C with
    | nil =>
      have hb : b=9 ∨ b=14 := by
        rcases hrow with h9|h10|h14
        · exact Or.inl h9.1
        · have hbad : (1:Nat)=0 := h10.2.1
          omega
        · exact Or.inr h14.1
      rcases hb with rfl|rfl
      all_goals
        change ([10,11,9,5]:List Nat)=(10::W)++[10] at h40
        have hh := congrArg (fun X : List Nat => X.reverse.headD 0) h40
        have hbad : (5:Nat)=10 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.singleton_append,List.headD_cons] using hh
        omega
    | cons c C =>
      simp only [List.length_cons]
      omega

abbrev SixteenFifteenEightEarlierSixteenTrace (Q : Nat → List Nat) : Prop :=
  (SixteenElevenLateEarlierTrace Q ∧ SixteenFifteenEightActualHeads Q ∧
    SixteenFifteenEightSecondFacts Q ∧ SixteenFifteenEightEarlierNextFacts Q) ∧
  (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
  ∃ B D : List Nat,
    ThirteenFifteenActualEarlierTrace Q (8::B) ∧
    Q 39=11::6::11::13::15::8::B ∧ 2≤B.length ∧
    Q 37=8::6::6::8::12::14::D ∧
    (((Head12CompleteTrace Q ∧ Phase37CommonOpeningTrace Q (14::D)) ∧
      Phase37FifthEighteenTrace Q D 14 ∧ Phase35FifthEighteenWord Q) ∧
      FifthEighteenPreimageTrace Q D 14) ∧
    (Q 35).tail.tail.tail.tail.tail.headD 0=16

/-- Preserve the full late trace and the complete actual earlier producers. -/
theorem returning_sixteen_late_fifteen_eight_earlier_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenFifteenEightEarlierSixteenTrace Q := by
  have hStrong := sixteen_late_fifteen_eight_earlier_next Q hTrace h15 h8
  have hHeads : SixteenFifteenEightActualHeads Q := hStrong.2.1
  have hBase : SixteenElevenTenFifteenTrace Q := hTrace.1.1
  obtain ⟨u,f,A,G,W,Z,R,h39,h40,h41,h42,h43,hAid,hGid,hWid,hZid,hRid,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hWr,hUf,h40cut,h42cut⟩ := hBase.2
  have hu15 : u=15 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h15
  have hf11 : f=11 := by
    rcases hUf with h10|h15row
    · have hu10 : u=10 := h10.1
      omega
    · exact h15row.2.2
  have hA8 : A.headD 0=8 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h8
  have hAne : A≠[] := by
    intro hnil
    simp [hnil] at hA8
  obtain ⟨a,B,hAshape0⟩ := List.exists_cons_of_ne_nil hAne
  have ha8 : a=8 := by
    simpa only [hAshape0,List.headD_cons] using hA8
  have hAshape : A=8::B := by
    simpa only [ha8] using hAshape0
  have hBr : exitCarry B.reverse 1=1 := by
    simpa only [h39,hAshape,List.tail_cons] using hHeads.1
  have hGshape : G=18::N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
    simpa only [hAshape,aligned_cons,hBr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hGword
  have hrow : EarlierNextRows (B.headD 0) (exitCarry B.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned B 0 1).headD 0) := by
    simpa only [SixteenFifteenEightEarlierNextFacts,h39,h40,hAshape,hGshape,hf11,
      List.tail_cons,List.headD_cons] using hStrong.2.2.2
  have h40actual : elevenFollowingPhase40 8
      (11::18::N152CarrySeparation.NeutralRunInverse.aligned B 0 1)=(10::W)++[10] := by
    simpa only [hf11,hGshape] using h40cut
  have hBlen := phase40_next_source_length B W hrow h40actual
  have hQ39word : Q 39=11::6::11::13::15::8::B := by
    simpa only [hu15,hAshape] using h39
  have hEarlier := returning_phase39_thirteen_fifteen_earlier_sources
    Q h (8::B) hQ39word
  have hEarlyKeep := hEarlier.1
  have hActualKeep := hEarlier.2
  have hActual := hEarlier.2
  obtain ⟨C,D,h37prefix,h38prefix,hC,hD,hCne,hCr,hDr,hCword,hScan⟩ := hActual
  have hFifth := returning_phase37_selected_fifth_eighteen_preimages
    Q h D 14 (Or.inr (Or.inl rfl)) h37prefix
  have hFifthKeep := hFifth
  have hFifthRaw := hFifth.2
  obtain ⟨B33,M34,E35,h33prefix,h34prefix,h35prefix,h36prefix,
    hB33,hM34,hE35,hE35ne,hB33f,hB33r,hM34word,hM34r,hE35f,hE35r,
    h34partial,h36partial⟩ := hFifthRaw
  have hEarlyRaw := hEarlyKeep.1
  obtain ⟨h31,h31f,h31r,h32word,h32,h32cut,h33,h34word,h33f,h33r,
    h34,h34cut,h35,h36word,h35f,h35r,h36,h36cut,h37,h38edge,
    h37r,h37ne,h37head,h37tailr⟩ := hEarlyRaw
  have h37Raw := hEarlyKeep.2
  obtain ⟨T,R38,L39,h37word,hT,hTne,hTf,hTr,hR38word,hR38,hQ38,
    hL39word,hL39,hQ39,hL39f,hL39r,hQ40,hQ40bound,h37f1,h37f0,
    hTerminalPair,hTerminalState,h37last,h37dropLast⟩ := h37Raw
  have h38whole : phase8Prefix R38 8=Q 39 := hL39word.symm.trans hQ39.symm
  have hTseed : ∃ X, T=[6,6,8,12,14]++X := by
    refine ⟨D,?_⟩
    have hh := congrArg List.tail (h37word.symm.trans h37prefix)
    simpa only [List.tail_cons] using hh
  have hlen39 : 8≤(Q 39).length := by
    rw [hQ39word]
    simp only [List.length_cons]
    omega
  have hTlen : 7≤T.length := by
    have hn := congrArg List.length h38whole
    change (paddedScan R38 1 0 (7+exitCarry R38.reverse 0) 8).length
      =(Q 39).length at hn
    rw [padded_scan_length,hR38word,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hn
    omega
  have hBne : B≠[] := by
    intro hnil
    simp only [hnil,List.length_nil] at hBlen
    omega
  obtain ⟨b,F,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b=9 ∨ b=10 ∨ b=14 := by
    have hh := hrow
    rw [hBshape] at hh
    rcases hh with h9|h10|h14
    · exact Or.inl h9.1
    · exact Or.inr (Or.inl h10.1)
    · exact Or.inr (Or.inr h14.1)
  have h38aligned : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,15,8,b]++F := by
    change phase8Prefix (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 8
      =[11,6,11,13,15,8,b]++F
    simpa only [hR38word,hQ39word,hBshape] using h38whole
  have h36aligned : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1).reverse 0) 2
        =(8::T)++[4] := by
    change phase18Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1)
      =(8::T)++[4]
    simpa only [h36word,h37word] using h36cut
  have h34aligned : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1) 1 1
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1).reverse 1) 4
        =Q 35++[10] := by
    change phase34Prefix (N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1)
      =Q 35++[10]
    simpa only [h34word] using h34cut
  have hSixteen := complete_phase34_thirty_eight_sixth_sixteen
    T (Q 35) (Q 33) F b hT h35 h33
    (by simpa only [hR38word] using hR38)
    (by simpa only [h36word] using h36)
    (by simpa only [h34word] using h34)
    hTlen hTseed ⟨E35,h35prefix⟩ ⟨B33,h33prefix⟩
    hTr h35r h33r hb h38aligned h36aligned h34aligned
  exact ⟨hStrong,hEarlyKeep,B,D,hActualKeep,hQ39word,hBlen,
    h37prefix,hFifthKeep,hSixteen⟩

theorem returning_phase43_seven_eight_sixteen_eleven_late_earlier_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      SixteenFifteenEightEarlierSixteenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_sixteen_eleven_late_earlier_heads Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39 h15 h8actual
  exact returning_sixteen_late_fifteen_eight_earlier_sixteen
    Q h (hKeep.2 h11 hone h16 h39) h15 h8actual

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_late_earlier_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      SixteenFifteenEightEarlierSixteenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_eleven_late_earlier_heads Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39 h15 h8actual
  exact returning_sixteen_late_fifteen_eight_earlier_sixteen
    Q h (hKeep.2 h11 hone h16 h39) h15 h8actual

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen.returning_sixteen_late_fifteen_eight_earlier_sixteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen.returning_phase43_seven_eight_sixteen_eleven_late_earlier_sixteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen.returning_phase12_two_second9_seven_eight_sixteen_eleven_late_earlier_sixteen
end PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen
end UniformCapLeftTailDynamics
