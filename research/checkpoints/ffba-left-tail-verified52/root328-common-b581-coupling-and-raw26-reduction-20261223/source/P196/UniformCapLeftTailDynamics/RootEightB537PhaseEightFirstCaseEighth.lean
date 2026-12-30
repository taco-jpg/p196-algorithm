import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawTwentySixSevenPairs
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixPhaseSevenSameWord

/-! The first physical Q7 case couples the exact phase8 map to
the two retained phase10 source pairs. Its eighth coefficient is8.
V=U++[4] remains distinct from Q7=8::U through the length guard.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseThreeFiveSameWordPredecessor
open B537PhaseEightSeventeenFifteen B537RawTwentySixPhaseSevenSameWord
open B537Q9RawTwentySixSevenPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightFirstCaseEighth

theorem phase8_terminal_eight_nine_fourteen_source_eight
    (X R : List Nat) (d : Nat) (hd : d=9 ∨ d=14) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0) 8=d::R) :
    ∃ L, X=8::L := by
  have hStart : AlignedPaddedState X (d::R) 1 0 0 6 8 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  rcases hd with rfl | rfl
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 1 0 0 6 8 0 3
        hStart hR (by decide) (by decide)
    have hLower : 8≤x+1 := by
      have hBound := (terminal16_head_bounds (X++[10]) 8 hTerminal).1
      simpa only [hShape,List.cons_append,List.headD_cons] using hBound
    omega
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 1 0 0 6 8 0 8
        hStart hR (by decide) (by decide)
    have hLower : 8≤x+1 := by
      have hBound := (terminal16_head_bounds (X++[10]) 8 hTerminal).1
      simpa only [hShape,List.cons_append,List.headD_cons] using hBound
    have hx8 : x=8 := by omega
    exact ⟨A,by simpa only [hx8] using hShape⟩

theorem phase7_seven_nonfour_prefix
    (U V T : List Nat) (a b c d e f g : Nat)
    (hV : V=U++[4])
    (hWord : V=a::b::c::d::e::f::g::T)
    (hg : g≠4) :
    (8::U).take 8=[8,a,b,c,d,e,f,g] := by
  have hTne : T≠[] := by
    intro hz
    have hEnd : V.reverse.headD 0=4 := by
      rw [hV,List.reverse_append]
      rfl
    have hBad : g=4 := by
      simpa only [hWord,hz,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,List.headD_cons] using hEnd
    exact hg hBad
  have hTLength : T.length≠0 := by
    intro hz
    exact hTne (List.length_eq_zero.mp hz)
  have hLength : 7+1≤V.length := by
    rw [hWord]
    simp only [List.length_cons]
    omega
  calc
    (8::U).take 8=8::V.take 7 :=
      phase7_take_from_terminal_four U V 7 hV hLength
    _=[8,a,b,c,d,e,f,g] := by rw [hWord]; rfl

theorem phase7_first_raw_twenty_six_case_eighth
    (U V K R : List Nat)
    (hV : V=U++[4])
    (hVResidual : SeventeenFifteenVResidual V (K++[16]))
    (hPairs : SevenPairCases K R)
    (hFirst : (8::U).take 7=[8,13,12,16,3,9,13]) :
    (8::U).take 8=[8,13,12,16,3,9,13,8] := by
  obtain ⟨T,hT,hVBranches⟩ := hVResidual
  rcases hVBranches with ⟨hWord,hTImage,hTr,hTTerminal,hMap⟩ |
    ⟨hWord,hTImage,hTr,hTTerminal,hMap⟩ |
    ⟨hWord,hTImage,hTr,hTTerminal,hMap⟩
  · obtain ⟨A,hA,hKBranches⟩ := hPairs
    have hTHead : ∃ L, T=8::L := by
      rcases hKBranches with ⟨hK,hAImage,hAr,hMarked,hCut⟩ |
        ⟨hK,hAImage,hAr,hMarked,hCut⟩
      · have hTarget : K++[16]=9::13::(A++[16]) := by
          simpa only [List.cons_append] using
            congrArg (fun xs : List Nat => xs++[16]) hK
        exact phase8_terminal_eight_nine_fourteen_source_eight
          T (13::(A++[16])) 9 (Or.inl rfl) (by intro he; cases he)
          hT hTImage hTr hTTerminal (hMap.trans hTarget)
      · have hTarget : K++[16]=14::7::(A++[16]) := by
          simpa only [List.cons_append] using
            congrArg (fun xs : List Nat => xs++[16]) hK
        exact phase8_terminal_eight_nine_fourteen_source_eight
          T (7::(A++[16])) 14 (Or.inr rfl) (by intro he; cases he)
          hT hTImage hTr hTTerminal (hMap.trans hTarget)
    obtain ⟨L,hTWord⟩ := hTHead
    have hVWord : V=13::12::16::3::9::13::8::L := by
      rw [hWord,hTWord]
    exact phase7_seven_nonfour_prefix U V L 13 12 16 3 9 13 8
      hV hVWord (by decide)
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 8 9 3
      hV hWord (by decide)
    have hBad := hFirst.symm.trans hOther
    have hDigit : (3 : Nat)=8 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 4).headD 0) hBad
    omega
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 8 9 7
      hV hWord (by decide)
    have hBad := hFirst.symm.trans hOther
    have hDigit : (3 : Nat)=8 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 4).headD 0) hBad
    omega

#print axioms phase8_terminal_eight_nine_fourteen_source_eight
#print axioms phase7_seven_nonfour_prefix
#print axioms phase7_first_raw_twenty_six_case_eighth
end B537PhaseEightFirstCaseEighth
end UniformCapLeftTailDynamics
