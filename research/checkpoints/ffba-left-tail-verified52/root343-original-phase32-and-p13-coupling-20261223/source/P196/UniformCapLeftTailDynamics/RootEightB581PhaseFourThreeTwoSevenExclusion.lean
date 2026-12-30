import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourThreeTwoSevenCut
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Phase4 excludes the three phase6-forced Q5 continuations.
All maps retain the original final10 and reflected-one carry.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
open AlignedPaddedTenBoundary B581PhaseFourThreeTwoSevenCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourThreeTwoSevenExclusion

theorem phase4_state_two_double_positive_small_impossible
    (X T : List Nat) (z : Nat) (hz : z≤8)
    (hX : bounded X) (hImage : bounded (aligned X 0 1))
    (hState : Terminal16State X 2)
    (hSource : exitCarry X.reverse 1=1)
    (hImageReverse : exitCarry (aligned X 0 1).reverse 1=1)
    (hExact : paddedScan (aligned X 0 1) 0 1 0 4=z::(T++[10])) :
    False := by
  cases X with
  | nil =>
    have hh := congrArg List.length hExact
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x A =>
    have hUpper : x≤12 := by
      have hh := (terminal16_head_bounds (x::A) 2 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    let g := x%10+(x+s)%10
    let F := aligned A (x/10) 1
    have hForm : aligned (x::A) 0 1=g::F := by
      simp only [aligned_cons,Nat.add_zero,g,F,s]
    have hF : bounded F := fun a ha => hImage a
      (by rw [hForm]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry F.reverse 1
    have hu : u≤1 := exit_bound F.reverse 1 (by decide)
      (fun a ha => hF a (List.mem_reverse.mp ha))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    have hImageCell : (g+u)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10=z := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hExact
      simpa only [hForm,padded_scan_cons,List.headD_cons,Nat.add_zero] using hh
    have hGDef : g=x%10+(x+s)%10 := rfl
    omega

theorem phase4_state_nine_reverse_zero_base_seven_impossible
    (X T : List Nat)
    (hX : bounded X) (hState : Terminal16State X 9)
    (hSource : exitCarry X.reverse 1=0)
    (hExact : paddedScan (aligned X 0 1) 1 1
      (7+exitCarry (aligned X 0 1).reverse 1) 4=7::(T++[10])) :
    False := by
  cases X with
  | nil =>
    have hh := congrArg List.length hExact
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x A =>
    have hLower : 9≤x+1 := by
      have hh := (terminal16_head_bounds (x::A) 9 hState).1
      simpa only [List.cons_append,List.headD_cons] using hh
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    let g := x%10+(x+s)%10
    let F := aligned A (x/10) 1
    let u := exitCarry F.reverse 1
    have hForm : aligned (x::A) 0 1=g::F := by
      simp only [aligned_cons,Nat.add_zero,g,F,s]
    have hSourceCell : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    have hHead : (g+1)%10+(7+(g+u)/10)=7 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hExact
      simpa only [hForm,padded_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,u] using hh
    have hGDef : g=x%10+(x+s)%10 := rfl
    omega

theorem phase4_three_two_seven_ten_thirteen_small_impossible
    (G T : List Nat) (z : Nat) (hz : z≤8)
    (hCut : PhaseFourThreeTwoSevenResidual G (10::13::z::T)) :
    False := by
  have hMap : AlignedPaddedState G (10::13::z::(T++[10])) 1 1 1 7 4 0 := by
    simpa only [List.cons_append] using hCut.aligned_map
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step G (13::z::(T++[10])) 1 1 1 7 4 0 3
      hMap (by simp) (by decide) (by decide)
  have hCases : (x=1 ∧ s=0) ∨ (x=5 ∧ s=1) := by omega
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
  · have hAState : Terminal16State A 2 :=
      terminal16_excess_low_including_zero_step A 3 1 (by decide)
        (by simpa only [hWord,hX] using hCut.terminal_excess)
    have hAMap : AlignedPaddedState A (13::z::(T++[10])) 0 1 1 3 4 0 := by
      simpa only [hS] using hAfter
    obtain ⟨y,D,t,hAWord,hy,ht,hD,hDReverse,hReverseCell,hImageCell,
      hDImage,hDImageReverse,hDExact⟩ :=
      aligned_padded_ten_step A (z::(T++[10])) 0 1 1 3 4 0 hAMap (by simp)
    have hY : y=4 := by omega
    have hT : t=1 := by omega
    have hDState : Terminal16State D 2 :=
      terminal16_normal_step D 2 4
        (by simpa only [hAWord,hY] using hAState)
        (by decide) (by decide)
    have hSource : exitCarry D.reverse 1=1 := by
      simpa only [hT] using hDReverse
    have hImage : bounded (aligned D 0 1) := by
      simpa only [hY,Nat.reduceAdd,Nat.reduceDiv] using hDImage
    have hImageReverse : exitCarry (aligned D 0 1).reverse 1=1 := by
      simpa only [hY,Nat.reduceAdd,Nat.reduceDiv] using hDImageReverse
    have hExact : paddedScan (aligned D 0 1) 0 1 0 4=z::(T++[10]) := by
      simpa only [hY,Nat.reduceAdd,Nat.reduceDiv] using hDExact
    exact phase4_state_two_double_positive_small_impossible D T z hz
      hD hImage hDState hSource hImageReverse hExact
  · have hAMap : AlignedPaddedState A (13::z::(T++[10])) 0 1 1 3 4 1 := by
      simpa only [hS] using hAfter
    have hAReverse : exitCarry A.reverse 1=1 := hAMap.source_reverse
    have hForm : aligned G 1 1=12::aligned A 0 1 := by
      simp only [hWord,hX,aligned_cons,hAReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
    have hPad : (12+exitCarry (aligned A 0 1).reverse 1)%10=
        2+exitCarry (aligned A 0 1).reverse 1 := by omega
    have hExact : paddedScan (aligned A 0 1) 1 1
        (2+exitCarry (aligned A 0 1).reverse 1) 4=13::z::(T++[10]) := by
      have hh := congrArg List.tail hCut.complete_scan
      simpa only [hForm,padded_scan_cons,List.cons_append,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
    have hUpper : 13≤(2+exitCarry (aligned A 0 1).reverse 1)+9 := by
      simpa only [hExact,List.headD_cons] using
        (scan4_head_bounds (aligned A 0 1) 1 1
          (2+exitCarry (aligned A 0 1).reverse 1) (by decide)).2
    omega

theorem phase4_three_two_seven_fifteen_seven_impossible
    (G T : List Nat)
    (hCut : PhaseFourThreeTwoSevenResidual G (15::7::T)) :
    False := by
  have hMap : AlignedPaddedState G (15::7::(T++[10])) 1 1 1 7 4 0 := by
    simpa only [List.cons_append] using hCut.aligned_map
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step G (7::(T++[10])) 1 1 1 7 4 0 8
      hMap (by simp) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
  · have hAMap : AlignedPaddedState A (7::(T++[10])) 0 1 1 8 4 1 := by
      simpa only [hS] using hAfter
    have hAReverse : exitCarry A.reverse 1=1 := hAMap.source_reverse
    have hForm : aligned G 1 1=8::aligned A 0 1 := by
      simp only [hWord,hX,aligned_cons,hAReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
    have hPad : (8+exitCarry (aligned A 0 1).reverse 1)%10=
        8+exitCarry (aligned A 0 1).reverse 1 := by omega
    have hExact : paddedScan (aligned A 0 1) 0 1
        (8+exitCarry (aligned A 0 1).reverse 1) 4=7::(T++[10]) := by
      have hh := congrArg List.tail hCut.complete_scan
      simpa only [hForm,padded_scan_cons,List.cons_append,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
    have hLower : 8+exitCarry (aligned A 0 1).reverse 1≤7 := by
      simpa only [hExact,List.headD_cons] using
        (scan4_head_bounds (aligned A 0 1) 0 1
          (8+exitCarry (aligned A 0 1).reverse 1) (by decide)).1
    omega
  · have hAState : Terminal16State A 9 :=
      terminal16_excess_low_including_zero_step A 3 8 (by decide)
        (by simpa only [hWord,hX] using hCut.terminal_excess)
    have hAMap : AlignedPaddedState A (7::(T++[10])) 0 1 1 8 4 0 := by
      simpa only [hS] using hAfter
    have hAReverse : exitCarry A.reverse 1=0 := hAMap.source_reverse
    have hForm : aligned G 1 1=17::aligned A 0 1 := by
      simp only [hWord,hX,aligned_cons,hAReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
    have hPad : (17+exitCarry (aligned A 0 1).reverse 1)%10=
        7+exitCarry (aligned A 0 1).reverse 1 := by omega
    have hExact : paddedScan (aligned A 0 1) 1 1
        (7+exitCarry (aligned A 0 1).reverse 1) 4=7::(T++[10]) := by
      have hh := congrArg List.tail hCut.complete_scan
      simpa only [hForm,padded_scan_cons,List.cons_append,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
    exact phase4_state_nine_reverse_zero_base_seven_impossible A T
      hAMap.source_bounded hAState hAReverse hExact

#print axioms phase4_state_two_double_positive_small_impossible
#print axioms phase4_state_nine_reverse_zero_base_seven_impossible
#print axioms phase4_three_two_seven_ten_thirteen_small_impossible
#print axioms phase4_three_two_seven_fifteen_seven_impossible
end B581PhaseFourThreeTwoSevenExclusion
end UniformCapLeftTailDynamics
