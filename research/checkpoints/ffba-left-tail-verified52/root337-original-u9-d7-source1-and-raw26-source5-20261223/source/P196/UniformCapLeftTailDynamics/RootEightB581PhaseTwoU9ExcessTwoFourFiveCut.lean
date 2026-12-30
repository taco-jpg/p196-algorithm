import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessNine

/-! The literal excess12 tail of the U9 phase2 branch consumes14,0,9,9.
Its source9 arm uses the exact excess-nine contraction; the remaining
source prefix4,5 retains the full forward exit and original scan.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedTenBoundary
open TerminalSixteenExcessZero TerminalSixteenExcessNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoU9ExcessTwoFourFiveCut

theorem phase2_u9_excess_two_four_five_complete_cut
    (T R : List Nat)
    (hForward : exitCarry T 1=0)
    (hState : Terminal16State (12::(T++[10])) 2)
    (hMap : AlignedPaddedState T (14::0::9::9::(R++[16])) 1 0 0 4 8 0)
    (hExact : paddedScan (aligned T 1 0) 0 0
      (4+exitCarry (aligned T 1 0).reverse 0) 8=14::0::9::9::(R++[16])) :
    ∃ B, T=4::5::B ∧ exitCarry B 0=0 ∧
      Terminal16State (B++[10]) 0 ∧
      AlignedPaddedState B (9::9::(R++[16])) 0 0 0 1 8 0 ∧
      paddedScan (aligned B 0 0) 1 0
        (exitCarry (aligned B 0 0).reverse 0) 8=9::9::(R++[16]) := by
  obtain ⟨x,A,s,hTWord,hx,hs,hA,hAReverse,hSource,hNine,
      hAImage,hAImageOne,hACut⟩ :=
    aligned_padded_ten_step T (0::9::9::(R++[16])) 1 0 0 4 8 0 hMap (by simp)
  have hXCases : (x=4 ∧ s=0) ∨ (x=9 ∧ s=0) := by omega
  have hSZero : s=0 := by omega
  let l := (x+1)/10
  have hLDef : l=(x+1)/10 := rfl
  have hl : l≤1 := by omega
  have hASource : exitCarry A.reverse 0=0 := hAReverse.trans hSZero
  have hAExact : paddedScan (aligned A l 0) 0 0 0 8=0::9::9::(R++[16]) := hACut
  have hANe : A≠[] := by
    intro hNil
    have hh := congrArg List.length hAExact
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [hNil,List.length_nil,List.length_cons,List.length_append] at hh
    omega
  obtain ⟨a,B,hAWord⟩ : ∃ a B, A=a::B := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a B => exact ⟨a,B,rfl⟩
  have ha : a≤18 := hA a (by rw [hAWord]; exact List.mem_cons_self)
  have hB : bounded B := fun z hz => hA z
    (by rw [hAWord]; exact List.mem_cons_of_mem a hz)
  let r := exitCarry B.reverse 0
  have hr : r≤1 := exit_bound B.reverse 0 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  let g := (a+l)%10+(a+r)%10
  have hGDef : g=(a+l)%10+(a+r)%10 := rfl
  have hForm : aligned A l 0=g::aligned B ((a+l)/10) 0 := by
    simp only [hAWord,aligned_cons,g,r]
  have hImage : bounded (aligned A l 0) := hAImage
  have hg : g≤18 := hImage g (by rw [hForm]; exact List.mem_cons_self)
  have hBImage : bounded (aligned B ((a+l)/10) 0) := fun z hz => hImage z
    (by rw [hForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry (aligned B ((a+l)/10) 0).reverse 0
  have hu : u≤1 := exit_bound (aligned B ((a+l)/10) 0).reverse 0 (by decide)
    (fun z hz => hBImage z (List.mem_reverse.mp hz))
  have hSourceCell : (a+r)/10=0 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,r] using hASource
  have hImageOne : exitCarry (aligned A l 0).reverse 0=1 := hAImageOne
  have hImageCell : (g+u)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hImageOne
  have hHead : g%10=0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hAExact
    simpa only [hForm,padded_scan_cons,List.headD_cons,Nat.add_zero] using hh
  have hGTen : g=10 := by omega
  have hCases : (x=4 ∧ l=0 ∧ a=5 ∧ r=0) ∨
      (x=9 ∧ l=1 ∧ a=4 ∧ r=1) := by omega
  have hLow : (a+l)/10=0 := by omega
  have hBImageZero : bounded (aligned B 0 0) := by
    simpa only [hLow] using hBImage
  have hBImageBit : exitCarry (aligned B 0 0).reverse 0≤1 :=
    exit_bound (aligned B 0 0).reverse 0 (by decide)
      (fun z hz => hBImageZero z (List.mem_reverse.mp hz))
  have hFormTen : aligned A l 0=10::aligned B 0 0 := by
    simpa only [hGTen,hLow] using hForm
  have hPad : (10+exitCarry (aligned B 0 0).reverse 0)%10=
      exitCarry (aligned B 0 0).reverse 0 := by omega
  have hBExact : paddedScan (aligned B 0 0) 1 0
      (exitCarry (aligned B 0 0).reverse 0) 8=9::9::(R++[16]) := by
    have hh := congrArg List.tail hAExact
    simpa only [hFormTen,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
  have hBMap : AlignedPaddedState B (9::9::(R++[16])) 0 0 0 1 8 r :=
    { source_bounded := hB
      image_bounded := hBImageZero
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hr
      scan := ⟨1,exitCarry (aligned B 0 0).reverse 0,by decide,by omega,hBExact⟩ }
  rcases hCases with ⟨hX,hL,hAValue,hR⟩ | ⟨hX,hL,hAValue,hR⟩
  · have hAState : Terminal16State (A++[10]) 5 :=
      terminal16_excess_low_including_zero_step (A++[10]) 2 4 (by decide)
        (by simpa only [hTWord,hX,List.cons_append] using hState)
    have hBState : Terminal16State (B++[10]) 0 :=
      terminal16_normal_step (B++[10]) 5 5
        (by simpa only [hAWord,hAValue,List.cons_append] using hAState)
        (by decide) (by decide)
    have hBForward : exitCarry B 0=0 := by
      simpa only [hTWord,hX,hAWord,hAValue,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hForward
    exact ⟨B,by rw [hTWord,hX,hAWord,hAValue],hBForward,hBState,
      by simpa only [hR] using hBMap,hBExact⟩
  · have hBState : Terminal16State (B++[10]) 5 :=
      terminal16_excess_nine_low_step (B++[10]) 2 4 (by decide)
        (by simpa only [hTWord,hX,hAWord,hAValue,List.cons_append] using hState)
    have hBFrame : AlignedPaddedState B (9::9::(R++[16])) 0 0 0 1 8 1 := by
      simpa only [hR] using hBMap
    obtain ⟨b,C,s,k,hBWord,hb,hs,hk,hCell,hCMap⟩ :=
      aligned_padded_normal_step B (9::(R++[16])) 0 0 0 1 8 1 8
        hBFrame (by simp) (by decide) (by decide)
    have hBUpper : b≤15 := by
      have hh := (terminal16_head_bounds (B++[10]) 5 hBState).2
      simpa only [hBWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hValues : b=14 ∧ s=0 := by omega
    obtain ⟨hBValue,hS⟩ := hValues
    have hCState : Terminal16State (C++[10]) 9 :=
      terminal16_normal_step (C++[10]) 5 14
        (by simpa only [hBWord,hBValue,List.cons_append] using hBState)
        (by decide) (by decide)
    have hCFrame : AlignedPaddedState C (9::(R++[16])) 1 0 0 8 8 0 := by
      simpa only [hS] using hCMap
    obtain ⟨c,D,v,j,hCWord,hc,hv,hj,hCCell,hDMap⟩ :=
      aligned_padded_normal_step C (R++[16]) 1 0 0 8 8 0 1
        hCFrame (by simp) (by decide) (by decide)
    have hCLower : 9≤c+1 := by
      have hh := (terminal16_head_bounds (C++[10]) 9 hCState).1
      simpa only [hCWord,List.cons_append,List.headD_cons] using hh
    omega

def PhaseTwoU9DoubleNineCases (B R : List Nat) : Prop :=
  ∃ x y D l s i, B=x::y::D ∧
    ((x=4 ∧ y=5 ∧ l=0 ∧ s=0 ∧ i=1) ∨
     (x=8 ∧ y=10 ∧ l=1 ∧ s=1 ∧ i=0) ∨
     (x=8 ∧ y=15 ∧ l=1 ∧ s=0 ∧ i=1)) ∧
    exitCarry D l=0 ∧ Terminal16State (D++[10]) (y-x) ∧
    AlignedPaddedState D (R++[16]) l 0 0 1 8 s ∧
    paddedScan (aligned D l 0) i 0
      (1-i+exitCarry (aligned D l 0).reverse 0) 8=R++[16]

theorem phase2_u9_zero_terminal_double_nine_complete_cut
    (B R : List Nat)
    (hForward : exitCarry B 0=0)
    (hState : Terminal16State (B++[10]) 0)
    (hMap : AlignedPaddedState B (9::9::(R++[16])) 0 0 0 1 8 0)
    (hExact : paddedScan (aligned B 0 0) 1 0
      (exitCarry (aligned B 0 0).reverse 0) 8=9::9::(R++[16])) :
    PhaseTwoU9DoubleNineCases B R := by
  obtain ⟨x,C,r,k,hBWord,hx,hr,hk,hFirstCell,hCMap⟩ :=
    aligned_padded_normal_step B (9::(R++[16])) 0 0 0 1 8 0 8
      hMap (by simp) (by decide) (by decide)
  have hFirstCases : (x=4 ∧ r=0 ∧ k=0) ∨ (x=8 ∧ r=1 ∧ k=1) := by omega
  have hxDiv : x/10=0 := by omega
  have hCState : Terminal16State (C++[10]) x :=
    terminal16_normal_step (C++[10]) 0 x
      (by simpa only [hBWord,List.cons_append] using hState)
      (by omega) (by omega)
  let g := x%10+(x+r)%10
  have hGDef : g=x%10+(x+r)%10 := rfl
  have hForm : aligned B 0 0=g::aligned C 0 0 := by
    simp only [hBWord,aligned_cons,hCMap.source_reverse,Nat.add_zero,hxDiv,g]
  have hCImageBit : exitCarry (aligned C 0 0).reverse 0≤1 :=
    exit_bound (aligned C 0 0).reverse 0 (by decide)
      (fun z hz => hCMap.image_bounded z (List.mem_reverse.mp hz))
  have hFirstInlet : (g+1)/10=k := by omega
  have hFirstPad : (g+exitCarry (aligned C 0 0).reverse 0)%10=
      8-k+exitCarry (aligned C 0 0).reverse 0 := by omega
  have hCExact : paddedScan (aligned C 0 0) k 0
      (8-k+exitCarry (aligned C 0 0).reverse 0) 8=9::(R++[16]) := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,hFirstInlet,hFirstPad] using hh
  obtain ⟨y,D,s,i,hCWord,hy,hs,hi,hSecondCell,hDMap⟩ :=
    aligned_padded_normal_step C (R++[16]) 0 0 0 8 8 r 1
      hCMap (by simp) (by decide) (by decide)
  have hLower : x≤y+1 := by
    have hh := (terminal16_head_bounds (C++[10]) x hCState).1
    simpa only [hCWord,List.cons_append,List.headD_cons] using hh
  have hRows :
      (x=4 ∧ y=5 ∧ r=0 ∧ s=0 ∧ i=1) ∨
      (x=8 ∧ y=10 ∧ r=1 ∧ s=1 ∧ i=0) ∨
      (x=8 ∧ y=15 ∧ r=1 ∧ s=0 ∧ i=1) := by omega
  have hyDiv : y/10=r := by omega
  have hDState : Terminal16State (D++[10]) (y-x) :=
    terminal16_normal_step (D++[10]) x y
      (by simpa only [hCWord,List.cons_append] using hCState)
      (by omega) (by omega)
  have hDForward : exitCarry D r=0 := by
    simpa only [hBWord,hCWord,exitCarry,Nat.add_zero,hxDiv,hyDiv] using hForward
  let z := y%10+(y+s)%10
  have hZDef : z=y%10+(y+s)%10 := rfl
  have hCForm : aligned C 0 0=z::aligned D r 0 := by
    simp only [hCWord,aligned_cons,hDMap.source_reverse,Nat.add_zero,hyDiv,z]
  have hDImageBit : exitCarry (aligned D r 0).reverse 0≤1 :=
    exit_bound (aligned D r 0).reverse 0 (by decide)
      (fun a ha => hDMap.image_bounded a (List.mem_reverse.mp ha))
  have hSecondInlet : (z+k)/10=i := by omega
  have hSecondPad : (z+exitCarry (aligned D r 0).reverse 0)%10=
      1-i+exitCarry (aligned D r 0).reverse 0 := by omega
  have hDExact : paddedScan (aligned D r 0) i 0
      (1-i+exitCarry (aligned D r 0).reverse 0) 8=R++[16] := by
    have hh := congrArg List.tail hCExact
    simpa only [hCForm,padded_scan_cons,List.tail_cons,hSecondInlet,hSecondPad] using hh
  exact ⟨x,y,D,r,s,i,by rw [hBWord,hCWord],hRows,hDForward,hDState,hDMap,hDExact⟩

#print axioms phase2_u9_excess_two_four_five_complete_cut
#print axioms phase2_u9_zero_terminal_double_nine_complete_cut
end B581PhaseTwoU9ExcessTwoFourFiveCut
end UniformCapLeftTailDynamics
