import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdTenthTwoQ9
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightMarkedFourteenPairs
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixThirdResidualPairs

/-! Correlate phase6/8/10 on the SAME physical residuals of original raw26.
All full maps, separate reverse carries and literal terminal pads remain.
The middle alternative retains deficit6/state7.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdTenthSameWord B537PhaseEightSixSixteenExclusion
open B537PhaseEightMarkedFourteenPairs B537PhaseSixThirdResidualPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixThirdCorrelatedPairs

def CoupledThirdPairs (F S M R : List Nat) : Prop :=
  ∃ L T J,
    bounded L ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
    bounded T ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) ∧
    bounded J ∧ T≠[] ∧
    ((F=7::7::L ∧ S=5::11::T ∧ M=2::6::J ∧
      exitCarry L.reverse 1=0 ∧ Terminal16State (L++[10,13]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T ∧
      exitCarry T.reverse 0=1 ∧ Terminal16State (T++[10]) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
          J++[16] ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) ∧
      exitCarry J.reverse 1=1 ∧ Terminal16State (J++[16,16]) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) 1 1
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 0 1).reverse 1) 4=R) ∨
     (F=8::6::L ∧ S=7::12::T ∧ M=6::12::J ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (6::(L++[10,13])) 7 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T ∧
      exitCarry T.reverse 0=1 ∧ Terminal16State (T++[10]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
        (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
          J++[16] ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) ∧
      exitCarry J.reverse 1=0 ∧ Terminal16State (J++[16,16]) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=R) ∨
     (F=8::9::L ∧ S=7::17::T ∧ M=6::12::J ∧
      exitCarry L.reverse 1=0 ∧ Terminal16State (L++[10,13]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T ∧
      exitCarry T.reverse 0=0 ∧ Terminal16State (T++[10]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 1 0
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
          J++[16] ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) ∧
      exitCarry J.reverse 1=0 ∧ Terminal16State (J++[16,16]) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=R))

def ThirdTenthPairData (Q : Nat → List Nat) : Prop :=
  ∃ F S M,
    Q 5=3::7::13::9::8::10::7::12::9::F ∧
    S=(Q 7).drop 9++[4] ∧
    Q 9=15::13::10::12::17::15::9::13::M ∧
    CoupledThirdPairs F S M ((Q 11).drop 10++[10])

theorem third_nine_marked_coupled_pairs
    (Q : Nat → List Nat) (hJoint : ThirdNineResidual Q)
    (hRaw : MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10])) :
    ThirdTenthPairData Q := by
  obtain ⟨F,S,M,hQ5Word,hQ7Prefix,hSWord,hQ9Word,
    hF,hFImage,hFr,hFImageReverse,hFTerminal,hMapF,
    hS,hSImage,hSr,hSImageReverse,hSMarked,hMapS,
    hM,hMImage,hMr,hMMarked,hMapM⟩ := hJoint
  have hDrop9 : (Q 9).drop 8=M := by rw [hQ9Word]; rfl
  have hRawM : MarkedTwelveNineResidual M ((Q 11).drop 10++[10]) := by
    simpa only [hDrop9] using hRaw
  have hPhysicalRest : ∀ a b T, S=a::b::T → b≠4 → T≠[] := by
    intro a b T hShape hb hn
    have hEnd := congrArg (fun xs : List Nat => xs.reverse.headD 0)
      (hSWord.symm.trans hShape)
    have hb4 : b=4 := by
      simpa only [hn,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
        List.headD_cons] using hEnd.symm
    exact hb hb4
  obtain ⟨J,hJ,hBranches⟩ := hRawM
  refine ⟨F,S,M,hQ5Word,hSWord,hQ9Word,?_⟩
  rcases hBranches with ⟨hMWord,hJImage,hJr,hJTerminal,hMapJ⟩ |
    ⟨hMWord,hJImage,hJr,hJTerminal,hMapJ⟩ |
    ⟨hMWord,hJImage,hJr,hJTerminal,hMapJ⟩
  · have hTarget : M++[16]=2::6::(J++[16]) := by
      simpa only [List.cons_append] using
        congrArg (fun xs : List Nat => xs++[16]) hMWord
    have hRest : J++[16]≠[] := by
      intro he
      have hl := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    obtain ⟨T,hT,hTImage,hSBranches⟩ :=
      phase8_marked_fourteen_two_six S (J++[16]) hRest hS hSImage hSr
        hSImageReverse hSMarked (hMapS.trans hTarget)
    rcases hSBranches with ⟨hSShape,hTr,hTTerminal,hMapT⟩ |
      ⟨hSShape,hTr,hTTerminal,hMapT⟩
    · have hTne := hPhysicalRest 5 11 T hSShape (by decide)
      obtain ⟨_,L,hFShape,hL,hLImage,hLr,hLTerminal,hMapL⟩ :=
        phase6_five_eleven_sixteen F T 11 (Or.inl rfl) hTne hF hFImage hFr
          hFImageReverse hFTerminal (hMapF.trans hSShape)
      exact ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,Or.inl
        ⟨hFShape,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
          hJImage,hJr,hJTerminal,hMapJ⟩⟩
    · have hTne := hPhysicalRest 5 16 T hSShape (by decide)
      have hBad := (phase6_five_eleven_sixteen F T 16 (Or.inr rfl) hTne
        hF hFImage hFr hFImageReverse hFTerminal (hMapF.trans hSShape)).1
      omega
  · have hTarget : M++[16]=6::12::(J++[16]) := by
      simpa only [List.cons_append] using
        congrArg (fun xs : List Nat => xs++[16]) hMWord
    have hRest : J++[16]≠[] := by
      intro he
      have hl := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    obtain ⟨T,hT,hTImage,hSBranches⟩ :=
      phase8_marked_fourteen_six_twelve S (J++[16]) hRest hS hSImage hSr
        hSImageReverse hSMarked (hMapS.trans hTarget)
    rcases hSBranches with ⟨hSShape,hTr,hTTerminal,hMapT⟩ |
      ⟨hSShape,hTr,hTTerminal,hMapT⟩
    · have hTne := hPhysicalRest 7 12 T hSShape (by decide)
      obtain ⟨L,hL,hLImage,hFBranches⟩ :=
        phase6_seven_twelve_seventeen F T 12 (Or.inl rfl) hTne hF hFImage hFr
          hFImageReverse hFTerminal (hMapF.trans hSShape)
      rcases hFBranches with ⟨_,hFShape,hLr,hLTerminal,hMapL⟩ |
        ⟨hBad,hFShape,hLr,hLTerminal,hMapL⟩
      · exact ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,Or.inr (Or.inl
          ⟨hFShape,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
            hJImage,hJr,hJTerminal,hMapJ⟩)⟩
      · omega
    · have hTne := hPhysicalRest 7 17 T hSShape (by decide)
      obtain ⟨L,hL,hLImage,hFBranches⟩ :=
        phase6_seven_twelve_seventeen F T 17 (Or.inr rfl) hTne hF hFImage hFr
          hFImageReverse hFTerminal (hMapF.trans hSShape)
      rcases hFBranches with ⟨hBad,hFShape,hLr,hLTerminal,hMapL⟩ |
        ⟨_,hFShape,hLr,hLTerminal,hMapL⟩
      · omega
      · exact ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,Or.inr (Or.inr
          ⟨hFShape,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
            hJImage,hJr,hJTerminal,hMapJ⟩)⟩
  · have hTarget : M++[16]=6::16::(J++[16]) := by
      simpa only [List.cons_append] using
        congrArg (fun xs : List Nat => xs++[16]) hMWord
    have hRest : J++[16]≠[] := by
      intro he
      have hl := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    exact False.elim (phase8_low_one_positive_image_six_sixteen_impossible
      S (J++[16]) hRest hS hSImage hSr hSImageReverse (hMapS.trans hTarget))

theorem closing_q11_raw_twenty_six_third_correlated_pairs
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q := by
  have hOld := closing_q11_raw_twenty_six_third_tenth_same_word
    Q B n hWhole hPrefix hThird
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2,
    third_nine_marked_coupled_pairs Q hOld.2.2.2.1 hOld.2.2.2.2⟩

#print axioms third_nine_marked_coupled_pairs
#print axioms closing_q11_raw_twenty_six_third_correlated_pairs
end B537RawTwentySixThirdCorrelatedPairs
end UniformCapLeftTailDynamics
