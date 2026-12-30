import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourcePositiveImageStep
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary

/-! Couple the next phase6 source pairs to the phase8 pairs.
Targets5,11/16 force source7,7 and exclude16. Targets7,12/17
force source8,6 or8,9; the former retains literal deficit6/state7.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open LowOneZeroSourcePositiveImageStep AlignedPaddedTenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseSixThirdResidualPairs

def FiveElevenResidual (X R : List Nat) : Prop :=
  ∃ L, X=7::7::L ∧ bounded L ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
    exitCarry L.reverse 1=0 ∧ Terminal16State (L++[10,13]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R

def SevenTwelveSeventeenResidual (X R : List Nat) (d : Nat) : Prop :=
  ∃ L, bounded L ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
    ((d=12 ∧ X=8::6::L ∧ exitCarry L.reverse 1=1 ∧
      Terminal16State (6::(L++[10,13])) 7 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R) ∨
     (d=17 ∧ X=8::9::L ∧ exitCarry L.reverse 1=0 ∧
      Terminal16State (L++[10,13]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R))

theorem phase6_five_eleven_sixteen
    (X R : List Nat) (d : Nat) (hd : d=11 ∨ d=16) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0=1)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0 0 2=5::d::R) :
    d=11 ∧ FiveElevenResidual X R := by
  obtain ⟨x,A,s,hShape,hx,hs,hA,hAImage,hAr,hCell,hCut⟩ :=
    low_one_zero_source_positive_image_step X (d::R) 1 2 5
      (by decide) (by decide) (by decide) hX hImage hReverse hImageReverse hMap
  have hx7 : x=7 := by omega
  have hsZero : s=0 := by omega
  have hAReverse : exitCarry A.reverse 1=0 := by simpa only [hsZero] using hAr
  have hSeven : Terminal16State (7::(A++[10,13])) 1 := by
    simpa only [hShape,hx7,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10,13]) 6 :=
    terminal16_normal_step (A++[10,13]) 1 7 hSeven (by decide) (by decide)
  have hAState : AlignedPaddedState A (d::R) 0 1 0 6 2 0 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hAReverse
      source_reverse_bit := by decide
      scan := ⟨1,5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0,
        by decide,by omega,hCut⟩ }
  rcases hd with hd11 | hd16
  · have hState11 : AlignedPaddedState A (11::R) 0 1 0 6 2 0 := by
      simpa only [hd11] using hAState
    obtain ⟨a,L,t,k,hShape2,_,ht,hk,hCell2,hAfter⟩ :=
      aligned_padded_normal_step A R 0 1 0 6 2 0 5
        hState11 hR (by decide) (by decide)
    have hLower : 6≤a+1 := by
      have hBound := (terminal16_head_bounds (A++[10,13]) 6 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha7 : a=7 := by omega
    have htZero : t=0 := by omega
    have hLr : exitCarry L.reverse 1=0 := by simpa only [htZero] using hAfter.source_reverse
    have hSeven2 : Terminal16State (7::(L++[10,13])) 6 := by
      simpa only [hShape2,ha7,List.cons_append] using hATerminal
    have hLTerminal : Terminal16State (L++[10,13]) 1 :=
      terminal16_normal_step (L++[10,13]) 6 7 hSeven2 (by decide) (by decide)
    let G := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
    have hG : bounded G := hAfter.image_bounded
    have hWord : X=7::7::L := by rw [hShape,hx7,hShape2,ha7]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=15::14::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hLr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        5::11::paddedScan G 1 0 (4+exitCarry G.reverse 0) 2=5::11::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,hd11,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨hd11,L,hWord,hAfter.source_bounded,hG,hLr,hLTerminal,
      (List.cons.inj (List.cons.inj hFull).2).2⟩
  · have hState16 : AlignedPaddedState A (16::R) 0 1 0 6 2 0 := by
      simpa only [hd16] using hAState
    obtain ⟨a,L,t,hShape2,ha,ht,hL,hLr,hSource2,hCell2,
        hLImage,hImagePort,hMapL⟩ :=
      aligned_padded_ten_step A R 0 1 0 6 2 0 hState16 hR
    have hLower : 6≤a+1 := by
      have hBound := (terminal16_head_bounds (A++[10,13]) 6 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    omega

theorem phase6_seven_twelve_seventeen
    (X R : List Nat) (d : Nat) (hd : d=12 ∨ d=17) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0=1)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0 0 2=7::d::R) :
    SevenTwelveSeventeenResidual X R d := by
  obtain ⟨x,A,s,hShape,hx,hs,hA,hAImage,hAr,hCell,hCut⟩ :=
    low_one_zero_source_positive_image_step X (d::R) 1 2 7
      (by decide) (by decide) (by decide) hX hImage hReverse hImageReverse hMap
  have hx8 : x=8 := by omega
  have hsZero : s=0 := by omega
  have hAReverse : exitCarry A.reverse 1=0 := by simpa only [hsZero] using hAr
  have hEight : Terminal16State (8::(A++[10,13])) 1 := by
    simpa only [hShape,hx8,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10,13]) 7 :=
    terminal16_normal_step (A++[10,13]) 1 8 hEight (by decide) (by decide)
  rcases hd with hd12 | hd17
  · have hAState : AlignedPaddedState A (12::R) 0 1 0 8 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAReverse
        source_reverse_bit := by decide
        scan := ⟨1,7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0,
          by decide,by omega,by simpa only [hd12] using hCut⟩ }
    obtain ⟨a,L,t,k,hShape2,_,ht,hk,hCell2,hAfter⟩ :=
      aligned_padded_normal_step A R 0 1 0 8 2 0 4
        hAState hR (by decide) (by decide)
    have hLower : 7≤a+1 := by
      have hBound := (terminal16_head_bounds (A++[10,13]) 7 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha6 : a=6 := by omega
    have htOne : t=1 := by omega
    have hLr : exitCarry L.reverse 1=1 := by simpa only [htOne] using hAfter.source_reverse
    have hMarked : Terminal16State (6::(L++[10,13])) 7 := by
      simpa only [hShape2,ha6,List.cons_append] using hATerminal
    let G := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
    have hG : bounded G := hAfter.image_bounded
    have hWord : X=8::6::L := by rw [hShape,hx8,hShape2,ha6]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=17::13::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hLr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        7::12::paddedScan G 1 0 (3+exitCarry G.reverse 0) 2=7::12::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,hd12,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨L,hAfter.source_bounded,hG,Or.inl
      ⟨hd12,hWord,hLr,hMarked,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · cases A with
    | nil =>
      simp only [List.reverse_nil,exitCarry] at hAReverse
    | cons a L =>
      have hL : bounded L := fun q hq => hA q (List.mem_cons_of_mem a hq)
      let t := exitCarry L.reverse 1
      have ht : t≤1 := exit_bound L.reverse 1 (by decide)
        (fun q hq => hL q (List.mem_reverse.mp hq))
      have hSource : (a+t)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,t] using hAReverse
      let g := a%10+(a+t)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned L (a/10) 1
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (a::L) 0 1=g::G := by
        simp only [aligned_cons,Nat.add_zero,g,G,t]
      have hg : g≤18 := hAImage g
        (by rw [hAlign]; exact List.mem_cons_self)
      have hG : bounded G := fun q hq => hAImage q
        (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
      let u := exitCarry G.reverse 0
      have hu : u≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hHead : (g+1)%10+(7+(g+u)/10)=17 := by
        have hEq := congrArg (fun xs : List Nat => xs.headD 0) hCut
        simpa only [hd17,hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.headD_cons,u] using hEq
      have hg18 : g=18 := by omega
      have ha9 : a=9 := by dsimp [g] at hg18; omega
      have htZero : t=0 := by dsimp [g] at hg18; omega
      have hLr : exitCarry L.reverse 1=0 := htZero
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned L 0 1 := by
        dsimp [G]
        rw [ha9]
        rfl
      have hLImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) := by
        simpa only [hGWord] using hG
      have hNine : Terminal16State (9::(L++[10,13])) 7 := by
        simpa only [ha9,List.cons_append] using hATerminal
      have hLTerminal : Terminal16State (L++[10,13]) 2 :=
        terminal16_normal_step (L++[10,13]) 7 9 hNine (by decide) (by decide)
      have hPeel :
          ((g+1)%10+(7+exitCarry (g::G).reverse 0))::
            paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=17::R := by
        simpa only [hd17,hAlign,padded_scan_cons,u] using hCut
      have hPad : (18+u)%10=8+u := by omega
      have hMapL : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
          (8+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R := by
        simpa only [hg18,Nat.reduceAdd,Nat.reduceDiv,hPad,u,hGWord]
          using (List.cons.inj hPeel).2
      have hWord : X=8::9::L := by simpa only [hx8,ha9] using hShape
      exact ⟨L,hL,hLImage,Or.inr ⟨hd17,hWord,hLr,hLTerminal,hMapL⟩⟩

#print axioms phase6_five_eleven_sixteen
#print axioms phase6_seven_twelve_seventeen
end B537PhaseSixThirdResidualPairs
end UniformCapLeftTailDynamics
