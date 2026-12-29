import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourTwentyEightHeadSevenRemaining
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighEightSuffix

/-! The same actual high-eight suffixes. The complete six-row return,
including its four other rows and full maps, is retained first.
No new physical premise is introduced. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHeadSevenRemaining
open PhaseTwentySixTwentyEightHighEightSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighEightActual

abbrev HighEightWholeParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
  HeadSevenExcludedWholeParent Q R ∧
      ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        bounded W ∧ bounded Y ∧
        RemainingHeadSevenWords (Q 25) (Q 27) W Y ∧
        Q 26=N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0 ∧
        bounded (Q 26) ∧
        Q 28=N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1 ∧
        bounded (Q 28) ∧
        exitCarry (Q 25) 0=0 ∧ exitCarry (Q 25).reverse 0=0 ∧
        exitCarry (Q 26).reverse 0=1 ∧
        exitCarry (Q 27) 1=1 ∧ exitCarry (Q 27).reverse 1=0 ∧
        exitCarry (Q 28).reverse 1=1 ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) 0 0 0 8=
          Q 27++[16]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1) 0 1
          (7+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1).reverse 1) 4=
          (highThreeTargetPrefix++R)++[10])

theorem returning_head_seven_high_eight_same_suffix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighEightWholeParent Q R ∧
      ∀ z : Nat, (z=1 ∨ z=5) →
        (Q 25).take 8=[7,12,12,9,7,7,3,z] →
        (Q 27).take 8=[5,11,10,15,5,11,11,8] →
        ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
          Q 25=[7,12,12,9,7,7,3,z]++W ∧
          Q 27=[5,11,10,15,5,11,11,8]++Y ∧
          bounded W ∧ bounded Y ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
          exitCarry W 0=0 ∧ exitCarry Y 0=1 ∧
          W.length=Y.length ∧ Y.length=R.length ∧
          HighEightCompleteSuffix W Y R z := by
  have hOld := returning_head_seven_remaining_complete_words Q h R h29 h7
  refine ⟨hOld,?_⟩
  intro z hz hXtake hTtake
  obtain ⟨W,Y,hWdef,hYdef,hW,hY,_,h26,hG26,h28,hG28,
    hXf,_,_,hTf,_,_,hMap26,hMap28⟩ := hOld.2
  have hXword : Q 25=[7,12,12,9,7,7,3,z]++W := by
    have hh := (List.take_append_drop 8 (Q 25)).symm
    rw [hXtake,←hWdef] at hh
    exact hh
  have hTword : Q 27=[5,11,10,15,5,11,11,8]++Y := by
    have hh := (List.take_append_drop 8 (Q 27)).symm
    rw [hTtake,←hYdef] at hh
    exact hh
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) := by
    intro a ha
    apply hG26 a
    rw [h26,hXword]
    rcases hz with rfl|rfl
    all_goals
      simp only [List.cons_append,List.nil_append,
        N152CarrySeparation.NeutralRunInverse.aligned_cons,Nat.reduceAdd,Nat.reduceDiv]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))))))
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) := by
    intro a ha
    apply hG28 a
    rw [h28,hTword]
    simp only [List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,Nat.reduceAdd,Nat.reduceDiv]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))))))
  have hWf : exitCarry W 0=0 := by
    rcases hz with rfl|rfl
    all_goals
      simpa only [hXword,List.cons_append,List.nil_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hXf
  have hYf : exitCarry Y 0=1 := by
    simpa only [hTword,List.cons_append,List.nil_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hRaw26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0)
      0 0 0 8=(5::11::10::15::5::11::11::8::Y)++[16] := by
    simpa only [hXword,hTword,List.cons_append,List.nil_append] using hMap26
  have hRaw28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::8::Y) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::R)++[10] := by
    simpa only [hTword,highThreeTargetPrefix,List.cons_append,List.nil_append] using hMap28
  have hWY : W.length=Y.length := by
    have hl := congrArg List.length hRaw26
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hYR : Y.length=R.length := by
    have hl := congrArg List.length hRaw28
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hCut := phase26_phase28_high_one_five_complete_suffix
    W Y R z hz hW hY hN hK hRaw26 hRaw28
  exact ⟨W,Y,hWdef,hYdef,hXword,hTword,hW,hY,hN,hK,hWf,hYf,hWY,hYR,hCut⟩

#print axioms returning_head_seven_high_eight_same_suffix
end PhaseTwentySixTwentyEightHighEightActual
end UniformCapLeftTailDynamics
