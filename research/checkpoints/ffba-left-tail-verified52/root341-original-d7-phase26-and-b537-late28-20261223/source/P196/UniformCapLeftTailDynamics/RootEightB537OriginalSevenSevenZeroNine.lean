import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTenZeroEightTwelve
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixSixNextTwelve
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixSevenSevenNext

/-! Join the existing original Q11 six-twelve theorem to the SAME
phase10 map when the original Q9 residual reverse port is zero.
All Q9/Q11/Q13 suffixes, literal terminal markers and complete maps
remain explicit. No claim is made about the separate positive port.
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
open B537RawTwentySixThirdCorrelatedPairs B537OriginalRawTwentySixSevenSevenNext
open B537OriginalRawTwentySixSixNextTwelve B537PhaseTenZeroEightTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSevenSevenZeroNine

def SevenSevenZeroNineData (Q : Nat → List Nat) : Prop :=
  ∃ U A D,
    (Q 9).drop 11=9::U ∧ (Q 11).drop 10=6::12::A ∧
      (Q 13).drop 10=4::9::D ∧
    bounded U ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) ∧
    exitCarry U.reverse 1=0 ∧ Terminal16State (U++[16,16]) 1 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1=1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) 0 1 0 4=A++[10] ∧
    bounded A ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=0 ∧ Terminal16State (12::(A++[10,13])) 2 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=
        D++[4] ∧
    bounded D ∧ exitCarry D.reverse 0=1 ∧ Terminal16State (D++[4,10]) 4

theorem closing_b537_original_seven_seven_zero_nine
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
      B537ZeroOriginalResidualData Q B ∧ ThirdTenthPairData Q ∧
      SevenSevenNextWords Q ∧ SevenSevenZeroNineData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,hNext⟩ :=
    closing_b537_raw_twenty_six_seven_seven_next
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hHead : ((Q 11).drop 10).headD 0=6 := by
    simpa only [hPort,Nat.add_zero] using hNext.2.2.2
  have hSixResult := closing_b537_raw_twenty_six_six_next_twelve
    Q h B n R29 hWhole h29 hB9 hPrefix hHead
  obtain ⟨A,D,hRWord,hCWord,hA,hAImage,hAr,hD,hDr,hAMarked,hAMap⟩ :=
    hSixResult.2.2.2.2
  have hNineLiteral : Terminal16State (9::(D++[4,10])) 5 := by
    simpa only [hCWord,List.tail_cons,List.headD_cons,List.cons_append,Nat.reduceAdd]
      using hZero.tail_terminal.1
  have hDTerminal : Terminal16State (D++[4,10]) 4 :=
    terminal16_normal_step (D++[4,10]) 5 9 hNineLiteral (by decide) (by decide)
  have hNew : SevenSevenZeroNineData Q := by
    obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hAll⟩ := hPairs
    obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hAll
    rcases hBranches with
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩
    · let K := (Q 9).drop 11
      have hQ9Exact :
          Q 9=15::13::10::12::17::15::9::13::2::6::11::(Q 9).drop 11 := by
        simpa only [hNext.2.2.1,List.cons_append,List.nil_append] using
          (List.take_append_drop 11 (Q 9)).symm
      have hDropJ : (Q 9).drop 10=J := by rw [hQ9Word,hMWord]; rfl
      have hDropExact : (Q 9).drop 10=11::K := by rw [hQ9Exact]; rfl
      have hJWord : J=11::K := hDropJ.symm.trans hDropExact
      have hKr : exitCarry K.reverse 1=0 := hPort
      have hK : bounded K := fun z hz => hJ z
        (by rw [hJWord]; exact List.mem_cons_of_mem 11 hz)
      have hEleven : Terminal16State (11::(K++[16,16])) 3 := by
        simpa only [hJWord,List.cons_append] using hJTerminal
      have hKTerminal : Terminal16State (K++[16,16]) 8 :=
        terminal16_normal_step (K++[16,16]) 3 11 hEleven (by decide) (by decide)
      let H := N152CarrySeparation.NeutralRunInverse.aligned K 1 1
      have hJAlign : N152CarrySeparation.NeutralRunInverse.aligned J 0 1=2::H := by
        simp only [hJWord,aligned_cons,hKr,H,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hH : bounded H := fun z hz => hJImage z
        (by rw [hJAlign]; exact List.mem_cons_of_mem 2 hz)
      have hBit : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
        (fun z hz => hH z (List.mem_reverse.mp hz))
      have hCases : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
      have hFull :
          6::paddedScan H 0 1 (2+exitCarry H.reverse 1) 4=6::12::(A++[10]) := by
        rcases hCases with hCase | hCase
        all_goals
          simpa only [hJAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hCase,hRWord,List.cons_append,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMapJ
      obtain ⟨U,hKWord,hU,hUImage,hUr,hUTerminal,hUImagePort,hUMap⟩ :=
        phase10_zero_eight_twelve K A hK hH hKr hKTerminal (List.cons.inj hFull).2
      exact ⟨U,A,D,hKWord,hRWord,hCWord,hU,hUImage,hUr,hUTerminal,hUImagePort,hUMap,
        hA,hAImage,hAr,hAMarked,hAMap,hD,hDr,hDTerminal⟩
    · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6] := by
        rw [hQ5Word,hFWord]
        rfl
      have hBad : (7:Nat)=8 := by
        simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
          congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hSeven.symm.trans hOther)
      omega
    · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,9] := by
        rw [hQ5Word,hFWord]
        rfl
      have hBad : (7:Nat)=8 := by
        simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
          congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hSeven.symm.trans hOther)
      omega
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hPairs,hNext,hNew⟩

#print axioms closing_b537_original_seven_seven_zero_nine
end B537OriginalSevenSevenZeroNine
end UniformCapLeftTailDynamics
