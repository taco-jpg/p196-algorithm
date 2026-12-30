import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningThirteenZeroNine
import P196.UniformCapLeftTailDynamics.RootEightB537ThirteenFollowingPhaseTwo

/-! Attach the terminal4/base7-or8 continuation to the SAME original
P13/zero-Q9-port branch. Both original port correlations remain in
the predecessor record. All fourteen preceding records are returned.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroOriginalTransport B537RawTwentySixThirdCorrelatedPairs
open B537PhaseTwoThreeFourFiveExclusion
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSecondOpeningCoupledSameWord
open B537OriginalRawTwentySixSevenSevenNext B537OriginalSecondOpeningTenHeads
open B537OriginalSecondOpeningTenFourFixedNine B537OriginalSevenSevenFourTail
open B537OriginalSecondOpeningTenFourNoFourteen
open B537OriginalSevenSevenZeroNine B537ThirteenZeroNineHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537OriginalSecondOpeningThirteenZeroNine B537ThirteenFollowingPhaseTwo
namespace B537OriginalSecondOpeningThirteenFollowingPhaseTwo

def SecondOpeningThirteenFollowingPhaseTwoData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W S : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    C=9::10::11::13::S →
    ∃ a R0, a≤1 ∧ V=5::(11+a)::R0 ∧
      bounded S ∧ bounded
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) ∧
      exitCarry S.reverse 0=a ∧ Terminal16State (S++[10]) 4 ∧
      bounded R0 ∧ exitCarry R0.reverse 1=0 ∧ Terminal16State R0 (7+a) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (7+a+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
            R0++[16] ∧
      TerminalFourSevenEightCases S R0 a

theorem closing_b537_original_second_opening_thirteen_following_phase2
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7])
    (hPort : exitCarry ((Q 9).drop 11).reverse 1=0) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ SevenSevenNextWords Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧
      PhaseOneSixteenTenSecondCoupledData Q ∧ SecondOpeningTenHeadsData Q ∧
      SecondOpeningTenFourFixedNineData Q ∧ ThirdTenthPairData Q ∧
      SevenSevenFourTailData Q ∧ SecondOpeningTenFourNoFourteenData Q ∧
      SevenSevenZeroNineData Q ∧ SecondOpeningThirteenZeroNineData Q ∧
      SecondOpeningThirteenFollowingPhaseTwoData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen⟩ :=
    closing_b537_original_second_opening_thirteen_zero_nine
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hNew : SecondOpeningThirteenFollowingPhaseTwoData Q := by
    intro A V C T W S hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨D,J,P,R,K,hCWord,hTWord,hDWord,hVWord,hJWord,
      hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap,
      hP,hPImage,hPr,hPTerminal,hPMap,hR,hRImage,hRr,hRTerminal,hRMap⟩ :=
      hFixed A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord
    obtain ⟨R2,Y,hVWord2,hYPhysical,hCases⟩ :=
      hThirteen A V C T W S hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    have hSameR : R2=R := (List.cons.inj (hVWord2.symm.trans hVWord)).2
    subst R2
    have hCCombined : C=9::10::11::P := by rw [hCWord,hDWord]
    have hPWord : P=13::S :=
      (List.cons.inj (List.cons.inj (List.cons.inj
        (hCCombined.symm.trans hCPrefix)).2).2).2
    obtain ⟨R0,W0,Y0,hHeadCases⟩ := hCases
    have hPortShape : ∃ a : Nat, a≤1 ∧ R=(11+a)::R0 ∧
        exitCarry S.reverse 0=a ∧ exitCarry R0.reverse 1=0 := by
      rcases hHeadCases with
        ⟨hRWord,hWValue,hYValue,hSZero,hR0Zero,hW0One,hY0Zero⟩ |
        ⟨hRWord,hWValue,hYValue,hSOne,hR0Zero,hW0One,hY0One⟩
      · exact ⟨0,by decide,by simpa only [Nat.add_zero] using hRWord,
          hSZero,hR0Zero⟩
      · exact ⟨1,by decide,by simpa only [Nat.reduceAdd] using hRWord,
          hSOne,hR0Zero⟩
    obtain ⟨a,ha,hRWord,hSr,hR0r⟩ := hPortShape
    have hS : bounded S := fun z hz => hP z
      (by rw [hPWord]; exact List.mem_cons_of_mem 13 hz)
    have hR0 : bounded R0 := fun z hz => hR z
      (by rw [hRWord]; exact List.mem_cons_of_mem (11+a) hz)
    have hPLiteral : Terminal16State (13::(S++[10])) 9 := by
      simpa only [hPWord,List.cons_append] using hPTerminal
    have hSTerminal : Terminal16State (S++[10]) 4 :=
      terminal16_normal_step (S++[10]) 9 13 hPLiteral (by decide) (by decide)
    have hRLiteral : Terminal16State ((11+a)::R0) 4 := by
      simpa only [hRWord] using hRTerminal
    have hBalance : (11+a)-4=7+a := by omega
    have hR0Terminal : Terminal16State R0 (7+a) := by
      have hh := terminal16_normal_step R0 4 (11+a) hRLiteral
        (by omega) (by omega)
      simpa only [hBalance] using hh
    let g := (13+1)%10+(13+a)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned S 1 0
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned P 1 0=g::G := by
      simp only [hPWord,aligned_cons,hSr,g,G,Nat.reduceAdd,Nat.reduceDiv]
    have hG : bounded G := fun z hz => hPImage z
      (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hValue : g=7+a := by
      dsimp only [g]
      omega
    have hDiv : g/10=0 := by omega
    have hPad : (g+u)%10=7+a+u := by omega
    have hCut : paddedScan G (g/10) 0 ((g+u)%10) 8=R0++[16] := by
      have hh := congrArg List.tail hPMap
      rw [hAlign,padded_scan_cons] at hh
      simpa only [Nat.add_zero,hRWord,List.cons_append,List.tail_cons,u] using hh
    have hSMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (7+a+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
            R0++[16] := by
      rw [hDiv,hPad] at hCut
      simpa only [G,u] using hCut
    have hFollowing := terminal_four_seven_eight_cases S R0 a ha
      hS hG hSr hSTerminal hR0 hR0r hR0Terminal hSMap
    exact ⟨a,R0,ha,by rw [hVWord,hRWord],
      hS,hG,hSr,hSTerminal,hR0,hR0r,hR0Terminal,hSMap,hFollowing⟩
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hNew⟩

#print axioms closing_b537_original_second_opening_thirteen_following_phase2
end B537OriginalSecondOpeningThirteenFollowingPhaseTwo
end UniformCapLeftTailDynamics
