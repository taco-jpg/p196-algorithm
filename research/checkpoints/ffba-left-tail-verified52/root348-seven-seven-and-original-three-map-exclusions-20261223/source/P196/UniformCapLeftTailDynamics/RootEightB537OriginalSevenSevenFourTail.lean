import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixSevenSevenNext

/-! Recover the existing first-cut ports on the original Q5 next4
branch and retain both complete phase6/phase8 tail maps. This applies
the established first-cut theorem rather than repeating its scalar proof.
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
open B537RawTwentySixThirdCorrelatedPairs B537ThirdSevenSevenFirstCut
open B537OriginalRawTwentySixSevenSevenNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSevenSevenFourTail

def SevenSevenFourTailData (Q : Nat → List Nat) : Prop :=
  ∀ W : List Nat, (Q 5).drop 11=4::W →
    ∃ D, D=(Q 7).drop 12++[4] ∧ bounded W ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) ∧
      exitCarry W.reverse 1=0 ∧ Terminal16State (W++[10,13]) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 0 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 0) 2=D ∧
      bounded D ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) ∧
      exitCarry D.reverse 0=1 ∧ Terminal16State (D++[10]) 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=
            (Q 9).drop 11++[16]

theorem closing_b537_original_seven_seven_four_tail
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
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ ThirdTenthPairData Q ∧
      SevenSevenNextWords Q ∧ SevenSevenFourTailData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,hNext⟩ :=
    closing_b537_raw_twenty_six_seven_seven_next
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hNew : SevenSevenFourTailData Q := by
    intro W hWWord
    obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hAll⟩ := hPairs
    obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hAll
    rcases hBranches with
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩
    · have hDropL : (Q 5).drop 11=L := by rw [hQ5Word,hFWord]; rfl
      have hLWord : L=4::W := by simpa only [hDropL] using hWWord
      have hBounds : 6≤((Q 11).drop 10).headD 0 ∧
          ((Q 11).drop 10).headD 0≤8 := by
        have hCases := hZero.heads.2.2.2.2
        rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
      have hAppendHead :
          ((Q 11).drop 10++[10]).headD 0=((Q 11).drop 10).headD 0 := by
        cases hDrop : (Q 11).drop 10 with
        | nil => exact False.elim (hZero.heads.1 hDrop)
        | cons x X => rfl
      obtain ⟨A,D,K,hTWord,hJWord,hDr,hHead,hLCases⟩ :=
        third_seven_seven_first_cut L T J ((Q 11).drop 10++[10])
          hL hLImage hLr hLTerminal hMapL hT hTImage hTr hTTerminal hMapT
          hJ hJImage hJr hJTerminal hMapJ
          (by simpa only [hAppendHead] using hBounds.1)
          (by simpa only [hAppendHead] using hBounds.2)
      have hWr : exitCarry W.reverse 1=0 := by
        rcases hLCases with ⟨hFourWord,hAr⟩ | ⟨hEightWord,hAr⟩
        · have hSame : 4::A=4::W := hFourWord.symm.trans hLWord
          simpa only [(List.cons.inj hSame).2] using hAr
        · have hBad : (8:Nat)=4 :=
            (List.cons.inj (hEightWord.symm.trans hLWord)).1
          omega
      have hW : bounded W := fun z hz => hL z
        (by rw [hLWord]; exact List.mem_cons_of_mem 4 hz)
      have hFourLiteral : Terminal16State (4::(W++[10,13])) 1 := by
        simpa only [hLWord,List.cons_append] using hLTerminal
      have hWTerminal : Terminal16State (W++[10,13]) 3 :=
        terminal16_normal_step (W++[10,13]) 1 4 hFourLiteral
          (by decide) (by decide)
      let G := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
      have hLAlign : N152CarrySeparation.NeutralRunInverse.aligned L 0 1=8::G := by
        simp only [hLWord,aligned_cons,hWr,G,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hG : bounded G := fun z hz => hLImage z
        (by rw [hLAlign]; exact List.mem_cons_of_mem 8 hz)
      have hGBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hGPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hWFull : 13::paddedScan G 0 0 (8+exitCarry G.reverse 0) 2=13::D := by
        rcases hGPort with hPort | hPort
        all_goals
          simpa only [hLAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,hTWord,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
              using hMapL
      have hD : bounded D := fun z hz => hT z
        (by rw [hTWord]; exact List.mem_cons_of_mem 13 hz)
      have hThirteen : Terminal16State (13::(D++[10])) 5 := by
        simpa only [hTWord,List.cons_append] using hTTerminal
      have hDTerminal : Terminal16State (D++[10]) 8 :=
        terminal16_normal_step (D++[10]) 5 13 hThirteen (by decide) (by decide)
      let H := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
      have hTAlign : N152CarrySeparation.NeutralRunInverse.aligned T 1 0=8::H := by
        simp only [hTWord,aligned_cons,hDr,H,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hH : bounded H := fun z hz => hTImage z
        (by rw [hTAlign]; exact List.mem_cons_of_mem 8 hz)
      have hHBit : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
        (fun z hz => hH z (List.mem_reverse.mp hz))
      have hHPort : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
      have hDFull :
          11::paddedScan H 0 0 (8+exitCarry H.reverse 0) 8=11::(K++[16]) := by
        rcases hHPort with hPort | hPort
        all_goals
          simpa only [hTAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,hJWord,List.cons_append,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMapT
      have hQ7Word :
          Q 7=8::13::12::16::8::9::7::11::14::5::11::13::(Q 7).drop 12 := by
        simpa only [hNext.2.1,List.cons_append,List.nil_append] using
          (List.take_append_drop 12 (Q 7)).symm
      have hSPhysical : S=5::11::13::((Q 7).drop 12++[4]) := by
        rw [hSWord,hQ7Word]
        rfl
      have hSActual : S=5::11::13::D := by rw [hSShape,hTWord]
      have hDPhysical : D=(Q 7).drop 12++[4] :=
        (List.cons.inj (List.cons.inj (List.cons.inj
          (hSActual.symm.trans hSPhysical)).2).2).2
      have hKPhysical : (Q 9).drop 11=K := by
        rw [hQ9Word,hMWord,hJWord]
        rfl
      have hDMap : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
          (8+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=
              (Q 9).drop 11++[16] := by
        simpa only [hKPhysical] using (List.cons.inj hDFull).2
      exact ⟨D,hDPhysical,hW,hG,hWr,hWTerminal,(List.cons.inj hWFull).2,
        hD,hH,hDr,hDTerminal,hDMap⟩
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

#print axioms closing_b537_original_seven_seven_four_tail
end B537OriginalSevenSevenFourTail
end UniformCapLeftTailDynamics
