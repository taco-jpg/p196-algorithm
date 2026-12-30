import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningThirteenClosing
import P196.UniformCapLeftTailDynamics.RootEightB537ThirteenTenReflectedZero
import P196.UniformCapLeftTailDynamics.RootEightB537ThirteenTenFiveEight

/-! The SAME original P13/source10 case forces a zero phase4
reflected image and the correlated phase2 next5/8 alternatives.
All sixteen predecessor records and the new complete phase2/4/6/8
cuts are retained with the actual Q9 source/image ports.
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
open B537OriginalSecondOpeningThirteenFollowingPhaseTwo B537ClosingFixedNineThirteen
open B537OriginalSecondOpeningThirteenClosing
open B537ThirteenTenReflectedZero B537ThirteenTenFiveEight
namespace B537OriginalSecondOpeningThirteenTen

structure ThirteenTenCoupledData (P H W Y U : List Nat) : Prop where
  p_bounded : bounded P
  p_image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 0)
  p_reverse : exitCarry P.reverse 0=0
  p_terminal : Terminal16State (P++[10]) 6
  phase2 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 1 0) 0 0
    (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 0).reverse 0) 8=
      H++[16]
  h_bounded : bounded H
  h_image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 1 1)
  h_reverse : exitCarry H.reverse 1=0
  h_terminal : Terminal16State H 1
  h_image_zero : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned H 1 1).reverse 1=0
  phase4 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1) 0 1
    (4+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1).reverse 1) 4=
        W++[10]
  w_bounded : bounded W
  w_image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 1)
  w_reverse : exitCarry W.reverse 1=1
  w_terminal : Terminal16State (W++[10,13]) 4
  phase6 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 0
    (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 0) 2=Y
  y_bounded : bounded Y
  y_image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0)
  y_reverse : exitCarry Y.reverse 0=1
  y_terminal : Terminal16State (Y++[10]) 6
  phase8 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0) 1 0
    (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0).reverse 0) 8=
      U++[16]
  u_bounded : bounded U
  u_image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1)
  u_reverse : exitCarry U.reverse 1=0
  u_image_one : exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1=1
  following : ThirteenTenFollowingCases P H

def SecondOpeningThirteenTenData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T W P : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    (Q 5).drop 11=4::W →
    C=9::10::11::13::10::P →
    ∃ H W0 Y0 U, V=5::12::9::H ∧ W=7::W0 ∧
      (Q 7).drop 12++[4]=14::Y0 ∧ (Q 9).drop 11=9::U ∧
      ThirteenTenCoupledData P H W0 Y0 U

theorem closing_b537_original_second_opening_thirteen_ten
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
      SecondOpeningThirteenFollowingPhaseTwoData Q ∧
      SecondOpeningThirteenClosingData Q ∧ SecondOpeningThirteenTenData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,hClosing⟩ :=
    closing_b537_original_second_opening_thirteen_closing
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hNew : SecondOpeningThirteenTenData Q := by
    intro A V C T W P hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨a,R0,ha,hVFollow,hS,hSImage,hSr,hSTerminal,
      hR0,hR0r,hR0Terminal,hSMap,hFollowCases⟩ :=
      hFollowing A V C T W (10::P)
        hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
    obtain ⟨P0,H,hP0,hP0Image,hH,hBranches⟩ := hFollowCases
    rcases hBranches with hFirst | hSecond
    · have hDigit : 10=4+5*a := (List.cons.inj hFirst.1).1
      omega
    · obtain ⟨hSWord,hR0Word,hP0r,hP0Terminal,hHTerminal,hHr,hP0Map⟩ := hSecond
      have hDigit : 10=5+5*a := (List.cons.inj hSWord).1
      have haOne : a=1 := by omega
      have hSameP : P0=P := (List.cons.inj hSWord).2.symm
      subst a
      subst P0
      have hVFinal : V=5::12::9::H := by
        simpa only [Nat.reduceAdd,hR0Word] using hVFollow
      have hPTerminal : Terminal16State (P++[10]) 6 := by
        simpa only [Nat.reduceMul,Nat.reduceAdd] using hP0Terminal
      have hHTerminalOne : Terminal16State H 1 := by
        simpa only [Nat.reduceSub] using hHTerminal
      have hPMap : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned P 1 0) 0 0
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned P 1 0).reverse 0) 8=
              H++[16] := by
        simpa only [Nat.reduceSub] using hP0Map
      obtain ⟨D,J,P2,R,K,hCWord,hTWord,hDWord,hVWord,hJWord,
        hK,hKImage,hKr,hKTerminal,hKImageZero,hKMap,
        hP2,hP2Image,hP2r,hP2Terminal,hP2Map,hR,hRImage,hRr,hRTerminal,hRMap⟩ :=
        hFixed A V C T W hQ1 hQ3 hAWord hClosingWord hData hWWord
      have hRShape : R=12::9::H := (List.cons.inj (hVWord.symm.trans hVFinal)).2
      obtain ⟨R2,Y,hV2,hYPhysical,hHeadCases⟩ :=
        hThirteen A V C T W (10::P)
          hQ1 hQ3 hAWord hClosingWord hData hWWord hCPrefix
      have hR2Shape : R2=12::9::H := (List.cons.inj (hV2.symm.trans hVFinal)).2
      obtain ⟨R1,W0,Y0,hCorrelations⟩ := hHeadCases
      rcases hCorrelations with hFirstCorrelation | hSecondCorrelation
      · have hBad : (12:Nat)=11 :=
          (List.cons.inj (hR2Shape.symm.trans hFirstCorrelation.1)).1
        omega
      · obtain ⟨hR2Word,hWShape,hYShape,hSOne,hR1Zero,hW0r,hY0r⟩ :=
          hSecondCorrelation
        obtain ⟨Y2,hYPhysical2,hW,hWImage,hWr,hWTerminal,hWMap,
          hY,hYImage,hYr,hYTerminal,hYMap⟩ := hFourTail W hWWord
        have hSameY : Y2=Y := hYPhysical2.trans hYPhysical.symm
        subst Y2
        obtain ⟨U,Z,E,hQ9Word,hQ11Word,hQ13Word,hU,hUImage,hUr,
          hUTerminal,hUImageOne,hPhase10,hZeroNineRest⟩ := hZeroNine
        have hW0 : bounded W0 := fun z hz => hW z
          (by rw [hWShape]; exact List.mem_cons_of_mem 7 hz)
        have hY0 : bounded Y0 := fun z hz => hY z
          (by rw [hYShape]; exact List.mem_cons_of_mem 14 hz)
        have hW0Terminal : Terminal16State (W0++[10,13]) 4 :=
          terminal16_normal_step (W0++[10,13]) 3 7
            (by simpa only [hWShape,List.cons_append] using hWTerminal)
            (by decide) (by decide)
        have hY0Terminal : Terminal16State (Y0++[10]) 6 :=
          terminal16_normal_step (Y0++[10]) 8 14
            (by simpa only [hYShape,List.cons_append] using hYTerminal)
            (by decide) (by decide)

        let IR := N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1
        let IH := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
        have hRAlign : N152CarrySeparation.NeutralRunInverse.aligned R 0 1=4::IR := by
          simp only [hRShape,aligned_cons,hHr,List.reverse_cons,exit_append,exitCarry,
            IR,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hIR : bounded IR := fun z hz => hRImage z
          (by rw [hRAlign]; exact List.mem_cons_of_mem 4 hz)
        have hIRForm : IR=9::IH := by
          simp only [IR,IH,aligned_cons,hHr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hHImage : bounded IH := fun z hz => hIR z
          (by rw [hIRForm]; exact List.mem_cons_of_mem 9 hz)
        have hIRBit : exitCarry IR.reverse 1≤1 := exit_bound IR.reverse 1 (by decide)
          (fun z hz => hIR z (List.mem_reverse.mp hz))
        have hPad4 : (4+exitCarry IR.reverse 1)%10=4+exitCarry IR.reverse 1 := by omega
        have hPhase4 : paddedScan IR 0 1
            (4+exitCarry IR.reverse 1) 4=W0++[10] := by
          have hh := congrArg List.tail hRMap
          rw [hRAlign,padded_scan_cons] at hh
          simpa only [hWShape,List.cons_append,List.tail_cons,
            Nat.reduceAdd,Nat.reduceDiv,hPad4] using hh
        let IW := N152CarrySeparation.NeutralRunInverse.aligned W0 0 1
        have hWAlign : N152CarrySeparation.NeutralRunInverse.aligned W 0 1=15::IW := by
          simp only [hWShape,aligned_cons,hW0r,IW,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hIW : bounded IW := fun z hz => hWImage z
          (by rw [hWAlign]; exact List.mem_cons_of_mem 15 hz)
        have hIWBit : exitCarry IW.reverse 0≤1 := exit_bound IW.reverse 0 (by decide)
          (fun z hz => hIW z (List.mem_reverse.mp hz))
        have hPad6 : (15+exitCarry IW.reverse 0)%10=5+exitCarry IW.reverse 0 := by omega
        have hPhase6 : paddedScan IW 1 0
            (5+exitCarry IW.reverse 0) 2=Y0 := by
          have hh := congrArg List.tail hWMap
          rw [hWAlign,padded_scan_cons] at hh
          simpa only [hYShape,List.tail_cons,Nat.add_zero,Nat.reduceDiv,hPad6] using hh
        let IY := N152CarrySeparation.NeutralRunInverse.aligned Y0 1 0
        have hYAlign : N152CarrySeparation.NeutralRunInverse.aligned Y 1 0=10::IY := by
          simp only [hYShape,aligned_cons,hY0r,IY,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hIY : bounded IY := fun z hz => hYImage z
          (by rw [hYAlign]; exact List.mem_cons_of_mem 10 hz)
        have hIYBit : exitCarry IY.reverse 0≤1 := exit_bound IY.reverse 0 (by decide)
          (fun z hz => hIY z (List.mem_reverse.mp hz))
        have hPad8 : (10+exitCarry IY.reverse 0)%10=exitCarry IY.reverse 0 := by omega
        have hPhase8 : paddedScan IY 1 0 (exitCarry IY.reverse 0) 8=U++[16] := by
          have hh := congrArg List.tail hYMap
          rw [hYAlign,padded_scan_cons] at hh
          simpa only [hQ9Word,List.cons_append,List.tail_cons,
            Nat.add_zero,Nat.reduceDiv,hPad8] using hh
        have hHImageZero := thirteen_ten_phase4_reflected_zero H W0 Y0 U
          hHr hHImage hPhase4 hW0 hIW hW0Terminal hPhase6
          hY0 hIY hPhase8 hU hUImage hUr hUImageOne
        have hNext := thirteen_ten_five_eight_cases P H
          hP0 hP0Image hP0r hPTerminal hH hHImage hHr hHTerminalOne
          hHImageZero hPMap
        refine ⟨H,W0,Y0,U,hVFinal,hWShape,hYPhysical.symm.trans hYShape,hQ9Word,?_⟩
        exact
          { p_bounded := hP0
            p_image_bounded := hP0Image
            p_reverse := hP0r
            p_terminal := hPTerminal
            phase2 := hPMap
            h_bounded := hH
            h_image_bounded := hHImage
            h_reverse := hHr
            h_terminal := hHTerminalOne
            h_image_zero := hHImageZero
            phase4 := hPhase4
            w_bounded := hW0
            w_image_bounded := hIW
            w_reverse := hW0r
            w_terminal := hW0Terminal
            phase6 := hPhase6
            y_bounded := hY0
            y_image_bounded := hIY
            y_reverse := hY0r
            y_terminal := hY0Terminal
            phase8 := hPhase8
            u_bounded := hU
            u_image_bounded := hUImage
            u_reverse := hUr
            u_image_one := hUImageOne
            following := hNext }
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,hClosing,hNew⟩

#print axioms closing_b537_original_second_opening_thirteen_ten
end B537OriginalSecondOpeningThirteenTen
end UniformCapLeftTailDynamics
