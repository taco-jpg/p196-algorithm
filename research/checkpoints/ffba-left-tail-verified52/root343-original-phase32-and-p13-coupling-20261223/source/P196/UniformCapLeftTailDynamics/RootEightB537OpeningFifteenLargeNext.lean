import P196.UniformCapLeftTailDynamics.RootEightB537OpeningTwelveTwelveTen
import P196.UniformCapLeftTailDynamics.RootEightB537OpeningFifteenNextObstructions
import P196.UniformCapLeftTailDynamics.RootEightB537OpeningThirteenNineNext
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! Correlate the original opening target12,12,10,15 with its next12/16.
The source prefixes, literal terminal boundaries and complete remaining
maps are carried together. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537OpeningTwelveTwelveTen B537OpeningFifteenNextObstructions
open B537OpeningThirteenNineNext AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningFifteenLargeNext

def OpeningFifteenLargeNextCases (X R : List Nat) (d : Nat) : Prop :=
  ∃ C, bounded C ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) ∧
    ((∃ y, ((d=12 ∧ y=1) ∨ (d=16 ∧ y=3)) ∧
      X=4::6::13::9::y::C ∧ exitCarry C.reverse 1=0 ∧
      Terminal16State (C++[10,13]) (y+1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 0 0
        (2*y+1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=R) ∨
     (X=4::6::13::8::C ∧ exitCarry C.reverse 1=1 ∧
      Terminal16State (C++[10,13]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 1 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=d::R) ∨
     (d=16 ∧ X=8::12::7::9::8::C ∧ exitCarry C.reverse 1=0 ∧
      Terminal16State (C++[10,13]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) 1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0) 2=R))

theorem opening_twelve_twelve_ten_fifteen_large_next
    (X R : List Nat) (d : Nat) (hd : d=12 ∨ d=16) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        12::12::10::15::d::R) : OpeningFifteenLargeNextCases X R d := by
  obtain ⟨A,hA,hCases⟩ := opening_twelve_twelve_ten X (15::d::R)
    (by intro he; cases he) hX hImage hReverse hTerminal hMap
  rcases hCases with hFirst | hSecond | hThird | hFourth
  · obtain ⟨hWord,hAImage,hAr,hMarked,hAMap⟩ := hFirst
    have hStart : AlignedPaddedState A (15::d::R) 1 1 0 6 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨0,6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0,
          by decide,by omega,hAMap⟩ }
    obtain ⟨x,T,s,g,u,i,hShape,hx,hs,hg,hu,hi,hT,hTr,hSource,hCell,
      hTImage,hImagePort,hForms,hCut⟩ :=
      aligned_padded_nine_step A (d::R) 1 1 0 6 2 0 hStart
        (by intro he; cases he)
    rcases hForms with ⟨hgNine,hiZero,huZero⟩ | hgEighteen
    · have hSourceCases : (x=4 ∧ s=0) ∨ (x=9 ∧ s=0) := by omega
      rcases hSourceCases with ⟨hxFour,hsZero⟩ | ⟨hxNine,hsZero⟩
      · have hLow : (x+1)/10=0 := by omega
        have hTrZero : exitCarry T.reverse 1=0 := hTr.trans hsZero
        have hTImageZero : exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=0 := by
          simpa only [hLow,huZero] using hImagePort
        have hLiteral : Terminal16State (13::4::(T++[10,13])) 3 := by
          simpa only [hShape,hxFour,List.cons_append] using hMarked
        have hTTerminal : Terminal16State (T++[10,13]) 5 :=
          terminal16_excess_low_step (T++[10,13]) 3 4 (by decide) (by decide)
            hLiteral
        have hTail : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 0 0 9 2=d::R := by
          simpa only [hLow,hgNine,hiZero,huZero,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
        exact False.elim (opening_terminal_five_zero_image_pad_nine_small_impossible
          T R d (by rcases hd with hd | hd <;> omega) hTrZero hTImageZero
          hTTerminal hTail)
      · have hLow : (x+1)/10=1 := by omega
        have hTImageOne : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
          simpa only [hLow] using hTImage
        have hTrZero : exitCarry T.reverse 1=0 := hTr.trans hsZero
        have hTImageZero : exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0=0 := by
          simpa only [hLow,huZero] using hImagePort
        have hLiteral : Terminal16State (13::9::(T++[10,13])) 3 := by
          simpa only [hShape,hxNine,List.cons_append] using hMarked
        have hTail : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0 9 2=d::R := by
          simpa only [hLow,hgNine,hiZero,huZero,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
        obtain ⟨y,C,hPair,hTWord,hC,hCImage,hCr,hCTerminal,hCMap⟩ :=
          opening_thirteen_nine_fixed_pad_next T R d hd hT hTImageOne
            hTrZero hTImageZero hLiteral hTail
        have hFullWord : X=4::6::13::9::y::C := by
          rw [hWord,hShape,hxNine,hTWord]
        exact ⟨C,hC,hCImage,Or.inl
          ⟨y,hPair,hFullWord,hCr,hCTerminal,hCMap⟩⟩
    · have hxEight : x=8 := by omega
      have hsOne : s=1 := by omega
      have hLow : (x+1)/10=0 := by omega
      have hTImageZero : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) := by
        simpa only [hLow] using hTImage
      have hTrOne : exitCarry T.reverse 1=1 := hTr.trans hsOne
      have hPort : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=u := by
        simpa only [hLow] using hImagePort
      have hLiteral : Terminal16State (13::8::(T++[10,13])) 3 := by
        simpa only [hShape,hxEight,List.cons_append] using hMarked
      have hTTerminal : Terminal16State (T++[10,13]) 9 :=
        terminal16_excess_low_step (T++[10,13]) 3 8 (by decide) (by decide) hLiteral
      have hOut : (g+i)/10=1 := by omega
      have hPad : (g+u)%10=8+u := by omega
      have hTail : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
          (8+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=d::R := by
        rw [hPort]
        simpa only [hLow,hOut,hPad] using hCut
      have hFullWord : X=4::6::13::8::T := by rw [hWord,hShape,hxEight]
      exact ⟨T,hT,hTImageZero,Or.inr (Or.inl
        ⟨hFullWord,hTrOne,hTTerminal,hTail⟩)⟩
  · obtain ⟨hWord,hAImage,hAr,hATerminal,hAMap⟩ := hSecond
    have hStart : AlignedPaddedState A (15::d::R) 0 1 0 6 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨1,5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0,
          by decide,by omega,hAMap⟩ }
    obtain ⟨x,T,s,g,u,i,hShape,hx,hs,hg,hu,hi,hT,hTr,hSource,hCell,
      hTImage,hImagePort,hForms,hCut⟩ :=
      aligned_padded_nine_step A (d::R) 0 1 0 6 2 0 hStart
        (by intro he; cases he)
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned A 0 1=
        g::N152CarrySeparation.NeutralRunInverse.aligned T ((x+0)/10) 1 := by
      rw [hShape,aligned_cons,hTr,←hCell]
    have hHead : (g+1)%10+(5+(g+u)/10)=15 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hAMap
      simpa only [hAlign,padded_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,hImagePort] using he
    have hgEighteen : g=18 := by
      rcases hForms with ⟨hgNine,_,huZero⟩ | hgEighteen
      · omega
      · exact hgEighteen
    have hxNine : x=9 := by omega
    have hsZero : s=0 := by omega
    have hLow : (x+0)/10=0 := by omega
    have hTImageZero : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) := by
      simpa only [hLow] using hTImage
    have hTrZero : exitCarry T.reverse 1=0 := hTr.trans hsZero
    have hPort : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=u := by
      simpa only [hLow] using hImagePort
    have hLiteral : Terminal16State (9::(T++[10,13])) 2 := by
      simpa only [hShape,hxNine,List.cons_append] using hATerminal
    have hTTerminal : Terminal16State (T++[10,13]) 7 :=
      terminal16_normal_step (T++[10,13]) 2 9 hLiteral (by decide) (by decide)
    have hOut : (g+i)/10=1 := by omega
    have hPad : (g+u)%10=8+u := by omega
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=d::R := by
      rw [hPort]
      simpa only [hLow,hOut,hPad] using hCut
    obtain ⟨hdSixteen,C,hTWord,hC,hCImage,hCr,hCTerminal,hCMap⟩ :=
      opening_terminal_seven_base_eight_next T R d hd hR hT hTImageZero
        hTrZero hTTerminal hTail
    have hFullWord : X=8::12::7::9::8::C := by
      rw [hWord,hShape,hxNine,hTWord]
    exact ⟨C,hC,hCImage,Or.inr (Or.inr
      ⟨hdSixteen,hFullWord,hCr,hCTerminal,hCMap⟩)⟩
  · obtain ⟨hWord,hAImage,hAr,hATerminal,hAMap⟩ := hThird
    have hStart : AlignedPaddedState A (15::d::R) 1 1 0 6 2 1 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨0,6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0,
          by decide,by omega,hAMap⟩ }
    obtain ⟨x,T,s,g,u,i,hShape,hx,hs,hg,hu,hi,hT,hTr,hSource,hCell,
      hTImage,hImagePort,hForms,hCut⟩ :=
      aligned_padded_nine_step A (d::R) 1 1 0 6 2 1 hStart
        (by intro he; cases he)
    have hUpper : x≤13 := by
      have hh := (terminal16_head_bounds (A++[10,13]) 3 hATerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    rcases hForms with ⟨hgNine,_,_⟩ | hgEighteen <;> omega
  · obtain ⟨hWord,hAImage,hAr,hATerminal,hAMap⟩ := hFourth
    have hStart : AlignedPaddedState A (15::d::R) 1 1 0 6 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨1,5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0,
          by decide,by omega,hAMap⟩ }
    obtain ⟨x,T,s,g,u,i,hShape,hx,hs,hg,hu,hi,hT,hTr,hSource,hCell,
      hTImage,hImagePort,hForms,hCut⟩ :=
      aligned_padded_nine_step A (d::R) 1 1 0 6 2 0 hStart
        (by intro he; cases he)
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned A 1 1=
        g::N152CarrySeparation.NeutralRunInverse.aligned T ((x+1)/10) 1 := by
      rw [hShape,aligned_cons,hTr,←hCell]
    have hHead : (g+1)%10+(5+(g+u)/10)=15 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hAMap
      simpa only [hAlign,padded_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,hImagePort] using he
    have hgEighteen : g=18 := by
      rcases hForms with ⟨hgNine,_,huZero⟩ | hgEighteen
      · omega
      · exact hgEighteen
    have hxEight : x=8 := by omega
    have hsOne : s=1 := by omega
    have hLow : (x+1)/10=0 := by omega
    have hTImageZero : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) := by
      simpa only [hLow] using hTImage
    have hTrOne : exitCarry T.reverse 1=1 := hTr.trans hsOne
    have hPort : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=u := by
      simpa only [hLow] using hImagePort
    have hLiteral : Terminal16State (8::(T++[10,13])) 8 := by
      simpa only [hShape,hxEight,List.cons_append] using hATerminal
    have hTTerminal : Terminal16State (T++[10,13]) 0 :=
      terminal16_normal_step (T++[10,13]) 8 8 hLiteral (by decide) (by decide)
    have hOut : (g+i)/10=1 := by omega
    have hPad : (g+u)%10=8+u := by omega
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=d::R := by
      rw [hPort]
      simpa only [hLow,hOut,hPad] using hCut
    exact False.elim (opening_terminal_zero_base_eight_large_next_impossible
      T R d hd hR hT hTImageZero hTrOne hTTerminal hTail)

#print axioms opening_twelve_twelve_ten_fifteen_large_next
end B537OpeningFifteenLargeNext
end UniformCapLeftTailDynamics
