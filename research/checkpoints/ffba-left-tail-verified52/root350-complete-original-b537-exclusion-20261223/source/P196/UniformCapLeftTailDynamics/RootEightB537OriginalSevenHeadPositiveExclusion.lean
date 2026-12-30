import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenHeadFollowingZero
import P196.UniformCapLeftTailDynamics.RootEightB537SevenPositiveThirteenCut
import P196.UniformCapLeftTailDynamics.RootEightB537SevenPositiveTwoMapExclusion

/-! Exclude the entire original head7/s1 arm on the SAME Q/B/n parent.
The existing original endpoint row selects its already-retained terminal
state4. The full four-map lift and unchanged equal-head supplier then
contradict the two complete base6 remainder maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse B537Q11ZeroTerminalTails
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open ClosingOpeningSameWordPredecessor
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537LateZeroPrefixAlgebra B537LateZeroCorrelation
open B537OriginalLateZeroCorrelation B537LateZeroPhaseEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537OriginalRawTwentySixSevenSevenNext
open B537OriginalRawTwentySixRemainingCases B537OriginalPhaseEighteenTail
open B537SevenHeadLatePort B537RawTwentySixThirdCorrelatedPairs
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537OriginalSevenHeadLatePort B537OriginalFirstLateClosing
open B537OriginalSixHeadLateClosing
open B537OriginalSevenHeadFirstLate B537SevenHeadPositiveFollowingExclusion
open B537LateFourSixFourTen
open B537OriginalSevenHeadFollowingZero
open B537SevenPositiveThirteenCut B537SevenPositiveTwoMapExclusion
namespace B537OriginalSevenHeadPositiveExclusion

theorem closing_b537_raw_twenty_six_seven_head_positive_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7])
    (hSourceOne : exitCarry ((Q 11).drop 10).tail.reverse 1=1) : False := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
      hPositive,hData⟩ :=
    closing_b537_raw_twenty_six_seven_head_following_zero
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hPorts := hData.earlier.head_ports
  obtain ⟨hFollowingZero,hNineteenHead,hCoupled⟩ := hData.first_following hSourceOne
  have hTerminal : Terminal16State ((Q 11).drop 10++[10,13]) 4 := by
    rcases hZero.original_row_terminal with hFirst|hSecond
    · have hFirstPrefix : (Q 11).take 10=b537Q11ZeroFirstPrefix :=
        congrArg (fun row : EndpointRow => row.1) hFirst.1
      have hBad : b537Q11ZeroFirstPrefix=[9,11,10,8,13,10,3,7,12,9] :=
        hFirstPrefix.symm.trans hPrefix
      exact False.elim ((by decide :
        b537Q11ZeroFirstPrefix≠[9,11,10,8,13,10,3,7,12,9]) hBad)
    · exact hSecond.2
  rcases hPorts.alternatives with hZeroArm|hOneArm
  · have hBad := hZeroArm.1
    omega
  · obtain ⟨hs,hy,hv,hb,hzOne,hm,he,hr,hRLo,hRHi,hPPort,hPPrefix,hXPrefix⟩ :=
      hOneArm
    have hRHead : ((Q 11).drop 10).headD 0=7 := hPositive.2.2
    obtain ⟨A,hRWord⟩ : ∃ A : List Nat, (Q 11).drop 10=7::A := by
      cases hWord : (Q 11).drop 10 with
      | nil =>
          simp only [hWord,List.headD_nil] at hRHead
          omega
      | cons r A =>
          have hSevenHead : r=7 := by
            simpa only [hWord,List.headD_cons] using hRHead
          exact ⟨A,by simpa only [hSevenHead] using hWord⟩
    obtain ⟨D,hCWord⟩ : ∃ D : List Nat, (Q 13).drop 10=6::D := by
      cases hWord : (Q 13).drop 10 with
      | nil =>
          simp only [hWord,List.headD_nil] at hy
          omega
      | cons c D =>
          have hSixHead : c=6 := by
            simpa only [hWord,List.headD_cons] using hy
          exact ⟨D,by simpa only [hSixHead] using hWord⟩
    obtain ⟨F,hTWord⟩ : ∃ F : List Nat, B.drop 9=4::F := by
      cases hWord : B.drop 9 with
      | nil =>
          simp only [hWord,List.headD_nil] at hb
          omega
      | cons b F =>
          have hFourHead : b=4 := by
            simpa only [hWord,List.headD_cons] using hb
          exact ⟨F,by simpa only [hFourHead] using hWord⟩
    obtain ⟨W,hEWord⟩ : ∃ W : List Nat, (Q 17).drop 9=6::W := by
      cases hWord : (Q 17).drop 9 with
      | nil =>
          simp only [hWord,List.headD_nil] at he
          omega
      | cons e W =>
          have hSixHead : e=6 := by
            simpa only [hWord,List.headD_cons] using he
          exact ⟨W,by simpa only [hSixHead] using hWord⟩
    obtain ⟨Y,Y21,Y23,Y25,Y27,h19Word,h21Word,h23Word,h25Word,h27Word,
        hY,hY21,hY23,hY25,hY27,hYImage,hY21Image,hY23Image,hY25Image,
        hYReverse,hYImageReverse,hY21Reverse,hY23Reverse,
        h20,h22,h24,h26,hY21State,hY23State,hY25State,hY27State⟩ := hCoupled
    have hA : bounded A := fun x hx => hZero.source_bounded x
      (by rw [hRWord]; exact List.mem_cons_of_mem 7 hx)
    have hD : bounded D := fun x hx => hZero.q13_bounded x
      (by rw [hCWord]; exact List.mem_cons_of_mem 6 hx)
    have hF : bounded F := fun x hx => hZero.b_bounded x
      (by rw [hTWord]; exact List.mem_cons_of_mem 4 hx)
    have hW : bounded W := fun x hx => hPorts.phase18.source_bounded x
      (by rw [hEWord]; exact List.mem_cons_of_mem 6 hx)
    have hImage12 : bounded (aligned (7::A) 1 1) := by
      simpa only [hRWord] using hZero.phase12_image_bounded
    have hImage14 : bounded (aligned (6::D) 1 0) := by
      simpa only [hCWord] using hZero.phase14_image_bounded
    have hImage16 : bounded (aligned (4::F) 1 1) := by
      simpa only [hTWord] using hZero.phase16_image_bounded
    have hImage18 : bounded (aligned (6::W) 0 1) := by
      simpa only [hEWord] using hPorts.phase18.image_bounded
    have hAReverse : exitCarry A.reverse 1=1 := by
      simpa only [hRWord,List.tail_cons] using hSourceOne
    have hDReverse : exitCarry D.reverse 0=1 := by
      simpa only [hCWord,List.tail_cons] using hv
    have hFReverse : exitCarry F.reverse 1=1 := by
      simpa only [hTWord,List.tail_cons] using hzOne
    have hWReverse : exitCarry W.reverse 1=0 := by
      simpa only [hEWord,List.tail_cons] using hFollowingZero
    have hInitial : Terminal16State (7::(A++[10,13])) 4 := by
      simpa only [hRWord,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10,13]) 3 :=
      terminal16_normal_step (A++[10,13]) 4 7 hInitial (by decide) (by decide)
    have h12 : paddedScan (aligned (7::A) 1 1) 0 0 0 2=(6::D)++[4] := by
      simpa only [hRWord,hCWord] using hZero.phase12_complete
    have h14 : paddedScan (aligned (6::D) 1 0) 0 0 0 8=(4::F)++[16] := by
      simpa only [hCWord,hTWord] using hZero.phase14_complete
    have h16 : paddedScan (aligned (4::F) 1 1) 0 1
        (5+exitCarry (aligned (4::F) 1 1).reverse 1) 4=6::W := by
      simpa only [hTWord,hEWord] using hZero.phase16_complete
    have h18 : paddedScan (aligned (6::W) 0 1) 1 0
        (exitCarry (aligned (6::W) 0 1).reverse 0) 2=(4::Y)++[4] := by
      simpa only [hEWord,h19Word] using hPorts.phase18.scan
    obtain ⟨U,V,L,Z,hADeep,hDDeep,hFDeep,hWDeep,hU,hV,hL,hZ,hUImage,hVImage,
        hUReverse,hVReverse,hLReverse,hZReverse,hNext12,hNext14⟩ :=
      b537_seven_positive_thirteen_complete_cut A D F W Y
        hA hD hF hW hY hImage12 hImage14 hImage16 hImage18 hYImage
        hAReverse hDReverse hFReverse hWReverse hYReverse hYImageReverse
        hAState h12 h14 h16 h18
    exact low_one_six_two_zero_maps_impossible U V L hU hV hL hUImage hVImage
      hUReverse hVReverse hLReverse hNext12 hNext14

structure B537SevenHeadSourceZeroData
    (Q : Nat → List Nat) (B R29 : List Nat) : Prop where
  earlier : B537SevenHeadFirstFollowingData Q B R29
  source_port_zero : exitCarry ((Q 11).drop 10).tail.reverse 1=0

theorem closing_b537_raw_twenty_six_seven_head_source_port_zero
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
      B537ZeroOriginalResidualData Q B ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧ RawTwentySixSevenPositiveData Q ∧
      B537SevenHeadSourceZeroData Q B R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
      hPositive,hData⟩ :=
    closing_b537_raw_twenty_six_seven_head_following_zero
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hTail : bounded ((Q 11).drop 10).tail := fun x hx =>
    hZero.source_bounded x (List.mem_of_mem_tail hx)
  have hBit : exitCarry ((Q 11).drop 10).tail.reverse 1≤1 :=
    exit_bound ((Q 11).drop 10).tail.reverse 1 (by decide)
      (fun x hx => hTail x (List.mem_reverse.mp hx))
  have hPortZero : exitCarry ((Q 11).drop 10).tail.reverse 1=0 := by
    by_cases hZeroPort : exitCarry ((Q 11).drop 10).tail.reverse 1=0
    · exact hZeroPort
    · have hOnePort : exitCarry ((Q 11).drop 10).tail.reverse 1=1 := by omega
      exact False.elim (closing_b537_raw_twenty_six_seven_head_positive_impossible
        Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hOnePort)
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
    hPositive,{ earlier := hData, source_port_zero := hPortZero }⟩

#print axioms closing_b537_raw_twenty_six_seven_head_positive_impossible
#print axioms closing_b537_raw_twenty_six_seven_head_source_port_zero
end B537OriginalSevenHeadPositiveExclusion
end UniformCapLeftTailDynamics
