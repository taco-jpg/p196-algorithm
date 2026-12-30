import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoThreeFourFiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! At the remaining physical phase2 targets8,10,12,10/14, terminal3
and source reverse0 force the first two source cells3,1 or3,6.
The full residual map and literal[10] boundary remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoThreeEightTen

theorem phase2_seven_zero_low_one_fixed_nine_small_impossible
    (X R : List Nat) (d : Nat) (hd : d≤14) (hR : R≠[])
    (hReverse : exitCarry X.reverse 0=0)
    (hImagePort : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0 9 8=
      d::R) : False := by
  cases X with
  | nil =>
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [List.length_nil,List.length_cons] at hLength
    have hZero : R.length=0 := by omega
    exact hR (List.length_eq_zero.mp hZero)
  | cons x A =>
    let s := exitCarry A.reverse 0
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hLower : 7≤x+1 := by
      have hh := (terminal16_head_bounds ((x::A)++[10]) 7 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 0
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hImageCell : (g+exitCarry G.reverse 0)/10=0 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry] using hImagePort
    have hHead : g%10+9=d := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using he
    dsimp [g] at hImageCell hHead
    omega

def ThreeZeroEightTenCases (X Z : List Nat) : Prop :=
  ∃ C, bounded C ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned C 0 0) ∧
    ((X=3::1::C ∧ exitCarry C.reverse 0=1 ∧
      Terminal16State (C++[10]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 0) 0 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 0).reverse 0) 8=Z) ∨
     (X=3::6::C ∧ exitCarry C.reverse 0=0 ∧
      Terminal16State (C++[10]) 6 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 0) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 0).reverse 0) 8=Z))

theorem phase2_three_zero_eight_ten_twelve
    (X R : List Nat) (d : Nat) (hd : d=10 ∨ d=14) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 3)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0) 8=
        8::10::12::d::R) : ThreeZeroEightTenCases X (12::d::R) := by
  have hStart : AlignedPaddedState X (8::10::12::d::R) 1 0 0 1 8 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::12::d::R) 1 0 0 1 8 0 7 hStart
      (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=3 ∧ s=0) ∨ (x=7 ∧ s=1) := by omega
  rcases hCases with ⟨hxThree,hsZero⟩ | ⟨hxSeven,hsOne⟩
  · have hThree : Terminal16State (3::(T++[10])) 3 := by
      simpa only [hShape,hxThree,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10]) 0 :=
      terminal16_normal_step (T++[10]) 3 3 hThree (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::12::d::R) 0 0 0 7 8 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨t,C,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (12::d::R) 0 0 0 7 8 0 3 hTState
        (by intro he; cases he) (by decide) (by decide)
    have hCases2 : (t=1 ∧ v=1) ∨ (t=6 ∧ v=0) := by omega
    rcases hCases2 with ⟨htOne,hvOne⟩ | ⟨htSix,hvZero⟩
    · have hOne : Terminal16State (1::(C++[10])) 0 := by
        simpa only [hShape2,htOne,List.cons_append] using hTTerminal
      have hCTerminal : Terminal16State (C++[10]) 1 :=
        terminal16_normal_step (C++[10]) 0 1 hOne (by decide) (by decide)
      have hCState : AlignedPaddedState C (12::d::R) 0 0 0 3 8 1 := by
        simpa only [hvOne] using hAfter2
      have hCr : exitCarry C.reverse 0=1 := hCState.source_reverse
      have hWord : X=3::1::C := by rw [hShape,hxThree,hShape2,htOne]
      let G := N152CarrySeparation.NeutralRunInverse.aligned C 0 0
      have hG : bounded G := hCState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 0=7::3::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull : 8::10::paddedScan G 0 0 (3+exitCarry G.reverse 0) 8=
          8::10::12::d::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨C,hCState.source_bounded,hG,Or.inl
        ⟨hWord,hCr,hCTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
    · have hSix : Terminal16State (6::(C++[10])) 0 := by
        simpa only [hShape2,htSix,List.cons_append] using hTTerminal
      have hCTerminal : Terminal16State (C++[10]) 6 :=
        terminal16_normal_step (C++[10]) 0 6 hSix (by decide) (by decide)
      have hCState : AlignedPaddedState C (12::d::R) 0 0 0 3 8 0 := by
        simpa only [hvZero] using hAfter2
      have hCr : exitCarry C.reverse 0=0 := hCState.source_reverse
      have hWord : X=3::6::C := by rw [hShape,hxThree,hShape2,htSix]
      let G := N152CarrySeparation.NeutralRunInverse.aligned C 0 0
      have hG : bounded G := hCState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 0=7::12::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull : 8::10::paddedScan G 1 0 (2+exitCarry G.reverse 0) 8=
          8::10::12::d::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨C,hCState.source_bounded,hG,Or.inr
        ⟨hWord,hCr,hCTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · have hSeven : Terminal16State (7::(T++[10])) 3 := by
      simpa only [hShape,hxSeven,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10]) 4 :=
      terminal16_normal_step (T++[10]) 3 7 hSeven (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::12::d::R) 0 0 0 7 8 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨t,C,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (12::d::R) 0 0 0 7 8 1 3 hTState
        (by intro he; cases he) (by decide) (by decide)
    have hUpper : t≤14 := by
      have hh := (terminal16_head_bounds (T++[10]) 4 hTTerminal).2
      simpa only [hShape2,List.cons_append,List.headD_cons] using hh
    have htEleven : t=11 := by omega
    have hvOne : v=1 := by omega
    have hEleven : Terminal16State (11::(C++[10])) 4 := by
      simpa only [hShape2,htEleven,List.cons_append] using hTTerminal
    have hCTerminal : Terminal16State (C++[10]) 7 :=
      terminal16_normal_step (C++[10]) 4 11 hEleven (by decide) (by decide)
    have hCState : AlignedPaddedState C (12::d::R) 1 0 0 3 8 1 := by
      simpa only [hvOne] using hAfter2
    obtain ⟨c,V,w,g,u,i,hShape3,hc,hw,hg,hu,hi,hV,hVr,hSource,hCell3,
      hVImage,hImagePort,hForms,hCut⟩ :=
      aligned_padded_nine_step C (d::R) 1 0 0 3 8 1 hCState
        (by intro he; cases he)
    have hUpper2 : c≤17 := by
      have hh := (terminal16_head_bounds (C++[10]) 7 hCTerminal).2
      simpa only [hShape3,List.cons_append,List.headD_cons] using hh
    have hNine : g=9 ∧ i=0 ∧ u=0 := by
      rcases hForms with hNine | hgEighteen
      · exact hNine
      · omega
    have hcFourteen : c=14 := by omega
    have hwZero : w=0 := by omega
    have hLow : (c+1)/10=1 := by omega
    have hFourteen : Terminal16State (14::(V++[10])) 7 := by
      simpa only [hShape3,hcFourteen,List.cons_append] using hCTerminal
    have hVTerminal : Terminal16State (V++[10]) 7 :=
      terminal16_normal_step (V++[10]) 7 14 hFourteen (by decide) (by decide)
    have hVReverse : exitCarry V.reverse 0=0 := hVr.trans hwZero
    have hVImagePort : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 0).reverse 0=0 := by
      simpa only [hLow,hNine.2.2] using hImagePort
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 0) 0 0 9 8=d::R := by
      simpa only [hLow,hNine.1,hNine.2.1,hNine.2.2,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
    exact False.elim (phase2_seven_zero_low_one_fixed_nine_small_impossible
      V R d (by rcases hd with hd | hd <;> omega) hR
      hVReverse hVImagePort hVTerminal hTail)

#print axioms phase2_seven_zero_low_one_fixed_nine_small_impossible
#print axioms phase2_three_zero_eight_ten_twelve
end B537PhaseTwoThreeEightTen
end UniformCapLeftTailDynamics
