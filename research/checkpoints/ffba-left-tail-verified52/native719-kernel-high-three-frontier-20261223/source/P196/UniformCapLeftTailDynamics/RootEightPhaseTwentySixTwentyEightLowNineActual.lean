import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighEightActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightLowNineSuffix

/-! The exact four remaining SAME-Q suffix cuts, with their whole physical
origin retained first. The row ending13 keeps its true aligned inlet1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighEightActualExclusion
open PhaseTwentySixTwentyEightLowNineSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightLowNineActual

abbrev LowFourWholeParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
  HighEightExclusionWholeResult Q R ∧
      ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        bounded W ∧ bounded Y ∧
        RemainingFourHeadSevenWords (Q 25) (Q 27) W Y ∧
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

theorem returning_head_seven_low_four_same_suffixes
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    LowFourWholeParent Q R ∧
      ∃ k W Y, LowFourIndex k ∧
        W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        Q 25=lowFourPrefix k++W ∧ Q 27=[5,11,10,15,1,6,6,9]++Y ∧
        bounded W ∧ bounded Y ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0) ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
        exitCarry W (lowFourInlet k)=0 ∧ exitCarry Y 0=1 ∧
        LowFourCompleteSuffix W Y R k := by
  have hOld := returning_head_seven_four_complete_words Q h R h29 h7
  refine ⟨hOld,?_⟩
  obtain ⟨W,Y,hWdef,hYdef,hW,hY,hWords,h26,hG26,h28,hG28,
    hXf,_,_,hTf,_,_,hMap26,hMap28⟩ := hOld.2
  obtain ⟨hTword,hFour⟩ := hWords
  obtain ⟨k,hk,hXword⟩ :
      ∃ k, LowFourIndex k ∧ Q 25=lowFourPrefix k++W := by
    rcases hFour with h0|h1|h2|h3
    · exact ⟨0,Or.inl rfl,h0⟩
    · exact ⟨1,Or.inr (Or.inl rfl),h1⟩
    · exact ⟨2,Or.inr (Or.inr (Or.inl rfl)),h2⟩
    · exact ⟨3,Or.inr (Or.inr (Or.inr rfl)),h3⟩
  have hN : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0) := by
    intro a ha
    apply hG26 a
    rw [h26,hXword]
    rcases hk with rfl|rfl|rfl|rfl
    all_goals
      simp only [lowFourPrefix,lowFourInlet,List.cons_append,List.nil_append,
        N152CarrySeparation.NeutralRunInverse.aligned_cons,Nat.reduceAdd,Nat.reduceDiv]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))))))
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) := by
    intro a ha
    apply hG28 a
    rw [h28,hTword]
    simp only [List.cons_append,List.nil_append,
      N152CarrySeparation.NeutralRunInverse.aligned_cons,Nat.reduceAdd,Nat.reduceDiv]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))))))
  have hWf : exitCarry W (lowFourInlet k)=0 := by
    rcases hk with rfl|rfl|rfl|rfl
    all_goals
      simpa only [hXword,lowFourPrefix,lowFourInlet,List.cons_append,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hXf
  have hYf : exitCarry Y 0=1 := by
    simpa only [hTword,List.cons_append,List.nil_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hRaw26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix k++W) 0 0)
      0 0 0 8=(5::11::10::15::1::6::6::9::Y)++[16] := by
    simpa only [hXword,hTword,List.cons_append,List.nil_append] using hMap26
  have hRaw28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::R)++[10] := by
    simpa only [hTword,highThreeTargetPrefix,List.cons_append,List.nil_append] using hMap28
  have hCut := phase26_phase28_low_four_complete_suffix
    W Y R k hk hW hY hN hK hRaw26 hRaw28
  exact ⟨k,W,Y,hk,hWdef,hYdef,hXword,hTword,hW,hY,hN,hK,hWf,hYf,hCut⟩

#print axioms returning_head_seven_low_four_same_suffixes
end PhaseTwentySixTwentyEightLowNineActual
end UniformCapLeftTailDynamics
