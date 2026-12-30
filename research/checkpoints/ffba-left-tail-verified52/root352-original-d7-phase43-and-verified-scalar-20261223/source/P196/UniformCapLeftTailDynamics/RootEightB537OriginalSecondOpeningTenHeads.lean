import P196.UniformCapLeftTailDynamics.RootEightB537ClosingTwoOneHeads
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixSecondOpeningCoupledSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixSevenSevenNext

/-! Original-scope attachment of the targeted closing/phase2/phase4
head exclusion. The ReturningLeftCap, phase29 and B537 prefix guards
are explicit because the retained phase5 next4/8 result uses them.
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
open B537Q11ZeroOriginalTransport
open B537PhaseTwoThreeFourFiveExclusion
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSecondOpeningCoupledSameWord
open B537OriginalRawTwentySixSevenSevenNext B537ClosingTwoOneHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSecondOpeningTenHeads

def SecondOpeningTenHeadsData (Q : Nat → List Nat) : Prop :=
  ∀ A V C T : List Nat,
    Q 1=12::12::10::15::16::14::10::A →
    Q 3=10::12::8::5::8::6::2::8::10::12::10::V →
    A=3::1::C →
    ClosingTail Q=8::12::7::9::8::3::11::9::10::T →
    SecondOpeningCoupledData T C (V++[16]) 10 →
    ∃ D J e W, C=9::10::D ∧ T=3::11::J ∧ (Q 5).drop 11=e::W ∧
      (e=4 ∨ e=8) ∧ bounded J ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) ∧
      exitCarry J.reverse 1=0 ∧ Terminal16State (J++[10,13]) 7 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 0) 2=D ∧
      ClosingTwoOneHeads D V (W++[10]) e

theorem closing_b537_original_second_opening_ten_heads
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ SevenSevenNextWords Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧
      PhaseOneSixteenTenSecondCoupledData Q ∧ SecondOpeningTenHeadsData Q := by
  have hOriginal := closing_b537_raw_twenty_six_seven_seven_next
    Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  obtain ⟨hWholeKeep,hFour,hTwo,hNine,hMarked,hPairs,hEarlier,hPhase2,
    hFifteen,hOpening,hRefined,hEarlierImp,hSourceData,hClosingThree,
    hClosingTerminal,hCoupled⟩ :=
    closing_q11_raw_twenty_six_second_opening_coupled_same_word
      Q B n hWhole hPrefix hThird hSeven
  have hNext : SevenSevenNextWords Q := hOriginal.2.2.2.2.2.2.2.2.2
  have hLNext : ∃ e W, (e=4 ∨ e=8) ∧ (Q 5).drop 11=e::W := by
    rcases hNext.1 with hFourNext | hEightNext
    · have hWord : Q 5=3::7::13::9::8::10::7::12::9::7::7::4::(Q 5).drop 12 := by
        simpa only [hFourNext,List.cons_append,List.nil_append] using
          (List.take_append_drop 12 (Q 5)).symm
      refine ⟨4,(Q 5).drop 12,Or.inl rfl,?_⟩
      rw [hWord]
      rfl
    · have hWord : Q 5=3::7::13::9::8::10::7::12::9::7::7::8::(Q 5).drop 12 := by
        simpa only [hEightNext,List.cons_append,List.nil_append] using
          (List.take_append_drop 12 (Q 5)).symm
      refine ⟨8,(Q 5).drop 12,Or.inr rfl,?_⟩
      rw [hWord]
      rfl
  have hNew : SecondOpeningTenHeadsData Q := by
    intro A V C T hQ1 hQ3 hAWord hClosingWord hData
    obtain ⟨D,hD,hDImage,hDr,hDCases⟩ := hData
    rcases hDCases with ⟨_,hCWord,hDTerminal,hDMap,hOpeningCases⟩ |
      ⟨hBad,hRest⟩
    · obtain ⟨J,hJ,hJImage,hJr,hJCases⟩ := hOpeningCases
      rcases hJCases with ⟨_,hTWord,hJTerminal,hJMap⟩ | ⟨hBad,hRest⟩
      · obtain ⟨U,hQ3Earlier,hPositive⟩ := hEarlierImp A hQ1
        obtain ⟨V0,hV0,hV0Image,hVCases⟩ := hPositive
        have hUTarget : U=12::10::V := by
          have hh := congrArg (fun W : List Nat => W.drop 9)
            (hQ3Earlier.symm.trans hQ3)
          simpa only [List.drop_succ_cons,List.drop_zero] using hh
        rcases hVCases with hVFirst | hVSecond
        · have hSame := hVFirst.1.symm.trans hUTarget
          have hVEqual : V0=V := (List.cons.inj (List.cons.inj hSame).2).2
          have hV : bounded V := by simpa only [hVEqual] using hV0
          have hVImage : bounded
              (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) := by
            simpa only [hVEqual] using hV0Image
          have hVr : exitCarry V.reverse 1=0 := by
            simpa only [hVEqual] using hVFirst.2.1
          have hVTerminal : Terminal16State V 1 := by
            simpa only [hVEqual] using hVFirst.2.2.1
          have hVMap : paddedScan
              (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
              (1+exitCarry
                (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
                  (Q 5).drop 11++[10] := by
            simpa only [hVEqual] using hVFirst.2.2.2
          obtain ⟨e,W,he,hLWord⟩ := hLNext
          have hVTarget : paddedScan
              (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
              (1+exitCarry
                (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
                  e::(W++[10]) := by
            simpa only [hLWord,List.cons_append] using hVMap
          have hHeads := closing_phase2_phase4_ten_heads J D V (W++[10]) e
            he (by simp) hJ hJImage hJr hJTerminal hJMap
            hD hDImage hDr hDTerminal hDMap
            hV hVImage hVr hVTerminal hVTarget
          exact ⟨D,J,e,W,hCWord,hTWord,hLWord,he,hJ,hJImage,hJr,
            hJTerminal,hJMap,hHeads⟩
        · have hBad := hVSecond.1.symm.trans hUTarget
          have hHead : (14:Nat)=10 := (List.cons.inj (List.cons.inj hBad).2).1
          cases hHead
      · cases hBad
    · cases hBad
  exact ⟨hWholeKeep,hOriginal.2.1,hOriginal.2.2.1,hOriginal.2.2.2.1,
    hNext,hEarlierImp,hCoupled,hNew⟩

#print axioms closing_b537_original_second_opening_ten_heads
end B537OriginalSecondOpeningTenHeads
end UniformCapLeftTailDynamics
