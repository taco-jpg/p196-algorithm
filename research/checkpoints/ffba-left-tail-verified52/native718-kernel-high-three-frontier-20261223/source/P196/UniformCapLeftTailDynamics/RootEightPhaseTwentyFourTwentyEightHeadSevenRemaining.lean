import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighNineActualExclusion

/-! Exact remaining same-word obligation after the two existing head7
exclusions. This removes cases from the existing ten-row theorem; no
new enumeration or realizability claim is made. Both complete prior
returns and the actual phase26/28 maps remain in the result.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseSixteenTwentyBadSevenActual
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTwentyTwentyFourHighNineActualExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyFourTwentyEightHeadSevenRemaining

abbrev HeadSevenExcludedWholeParent
    (Q : Nat → List Nat) (R : List Nat) : Prop :=
  (HighSevenFullReturn Q R ∧
    (Q 25).take 8≠[7,12,12,9,7,7,7,11]) ∧
  (HighNineSuffixWholeResult Q R ∧
    ∀ z : Nat, (z=1 ∨ z=6) →
      (Q 25).take 8=[7,12,12,9,7,7,3,z] →
      (Q 27).take 8≠[5,11,10,15,5,11,11,9])

abbrev RemainingHeadSevenWords
    (X T W Y : List Nat) : Prop :=
  (T=[5,11,10,15,1,6,6,9]++Y ∧
    (X=[7,12,12,9,5,2,1,3]++W ∨
     X=[7,12,12,9,5,2,1,8]++W ∨
     X=[7,12,12,9,5,2,5,13]++W ∨
     X=[7,12,12,9,5,6,11,7]++W)) ∨
  (T=[5,11,10,15,5,11,11,8]++Y ∧
    (X=[7,12,12,9,7,7,3,1]++W ∨
     X=[7,12,12,9,7,7,3,5]++W))

theorem remaining_words_of_high_pairs
    (X T : List Nat)
    (hPairs : (T.take 8,X.take 8)∈highThreePhase24HighPairs)
    (hBad : X.take 8≠[7,12,12,9,7,7,7,11])
    (hNine : ∀ z : Nat, (z=1 ∨ z=6) →
      X.take 8=[7,12,12,9,7,7,3,z] →
      T.take 8≠[5,11,10,15,5,11,11,9]) :
    RemainingHeadSevenWords X T (X.drop 8) (T.drop 8) := by
  have rebuild (Z p : List Nat) (hTake : Z.take 8=p) :
      Z=p++Z.drop 8 := by
    have hWord := (List.take_append_drop 8 Z).symm
    rw [hTake] at hWord
    exact hWord
  simp only [highThreePhase24HighPairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hPairs
  rcases hPairs with ⟨hT,hX⟩|⟨hT,hX⟩|⟨hT,hX⟩|⟨hT,hX⟩|⟨hT,hX⟩|
    ⟨hT,hX⟩|⟨hT,hX⟩|⟨hT,hX⟩|⟨hT,hX⟩|⟨hT,hX⟩
  · exact Or.inl ⟨rebuild T _ hT,Or.inl (rebuild X _ hX)⟩
  · exact Or.inl ⟨rebuild T _ hT,Or.inr (Or.inl (rebuild X _ hX))⟩
  · exact Or.inl ⟨rebuild T _ hT,Or.inr (Or.inr (Or.inl (rebuild X _ hX)))⟩
  · exact Or.inl ⟨rebuild T _ hT,Or.inr (Or.inr (Or.inr (rebuild X _ hX)))⟩
  · exact False.elim (hNine 1 (Or.inl rfl) hX hT)
  · exact False.elim (hNine 6 (Or.inr rfl) hX hT)
  · exact False.elim (hBad hX)
  · exact Or.inr ⟨rebuild T _ hT,Or.inl (rebuild X _ hX)⟩
  · exact Or.inr ⟨rebuild T _ hT,Or.inr (rebuild X _ hX)⟩
  · exact False.elim (hBad hX)

theorem returning_head_seven_remaining_complete_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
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
          (highThreeTargetPrefix++R)++[10]) := by
  have hBad := returning_head_seven_bad25_exclusion Q h R h29 h7
  have hNine := returning_high_three_head_seven_no_high_nine_rows Q h R h29 h7
  have hOld := hBad.1
  have hGlobal := hOld.1.1
  have hPhysical := hOld.1.2.1
  obtain ⟨d,V,hd,h25,_,_,_,_,_,_,_,_⟩ := hOld.2.2.2
  have h25head : (Q 25).headD 0=7 := by
    simp only [h25,List.cons_append,List.headD_cons]
  have hHigh :
      exitCarry (Q 28).reverse 1=1 ∧
      ((Q 27).take 8,(Q 25).take 8)∈highThreePhase24HighPairs := by
    rcases hPhysical.2.2 with ⟨_,hLow⟩|⟨hPort,hRows⟩
    · have take_head (Z : List Nat) : (Z.take 8).headD 0=Z.headD 0 := by
        cases Z <;> rfl
      simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at hLow
      rcases hLow with ⟨_,hY⟩|⟨_,hY⟩
      all_goals
        have hh := congrArg (fun Z : List Nat => Z.headD 0) hY
        have h5 : (Q 25).headD 0=5 := by
          simpa only [take_head,List.headD_cons] using hh
        exact False.elim ((by decide : (7:Nat)≠5) (h25head.symm.trans h5))
    · exact ⟨hPort,hRows⟩
  have hWords := remaining_words_of_high_pairs (Q 25) (Q 27)
    hHigh.2 hBad.2 hNine.2
  have h23 := hGlobal.2.1
  rcases h23 with
    ⟨_,_,_,_,_,_,_,_,hX,hXf,hXr,h26,hG26,hG26r,hMap26,_,_,_,_⟩
  have h27 := hGlobal.2.2.1
  rcases h27 with
    ⟨hT,_,hTf,hTr,h28,hG28,hMap28,_,_,_,_,_,_,_,_⟩
  have bounded_drop (Z : List Nat) (hZ : bounded Z) : bounded (Z.drop 8) := by
    intro x hx
    apply hZ x
    rw [←List.take_append_drop 8 Z]
    exact List.mem_append_right _ hx
  have h26raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 25) 0 0) 0 0 0 8=
      Q 27++[16] := by
    simpa only [phase26Prefix,paddedScan,h26] using hMap26
  have h28raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1) 0 1
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 27) 1 1).reverse 1) 4=
      (highThreeTargetPrefix++R)++[10] := by
    simpa only [phase28Prefix,paddedScan,h28,h29] using hMap28
  exact ⟨⟨hBad,hNine⟩,(Q 25).drop 8,(Q 27).drop 8,rfl,rfl,
    bounded_drop (Q 25) hX,bounded_drop (Q 27) hT,hWords,h26,hG26,h28,hG28,
    hXf,hXr,hG26r,hTf,hTr,hHigh.1,h26raw,h28raw⟩

#print axioms remaining_words_of_high_pairs
#print axioms returning_head_seven_remaining_complete_words
end PhaseTwentyFourTwentyEightHeadSevenRemaining
end UniformCapLeftTailDynamics
