import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenRemainingEarlyRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenNineCellMemberships
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenA14PrefixCertificate

/-! The complete existing two-row physical return remains first.
The SAME nine-cell memberships exclude its A14 alternative and retain the
correlated A12 row. No sixth-cell premise or separately chosen inverse
witness is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourLowNineActualRestriction
open PhaseTwentyFourHighSevenA16ActualExclusion
open PhaseTwentyTwentyFourHighSevenSixCellActual
open PhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion
open PhaseTwentyTwentyFourHighSevenA10PrefixCertificate
open PhaseTwentyTwentyFourHighSevenA10ActualPrefix
open PhaseTwentyTwentyFourHighSevenRemainingEarlyRows
open PhaseTwentyTwentyFourHighSevenNineCellMemberships
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenA14ActualExclusion

abbrev WholeRemainingEarlyResult (Q : Nat → List Nat) (R : List Nat) : Prop :=
    LowThreeActualWholeResult Q R ∧
      HighSevenFivePrefixParent Q R ∧
      HighSevenFourteenTwelveWholeResult Q R ∧
      (Q 21).take 6≠[7,10,10,14,16,10] ∧
      bounded (Q 19) ∧ (Q 19).headD 0=13 ∧
      exitCarry (Q 19).tail.reverse 0=0 ∧
      exitCarry (Q 19).reverse 0=1 ∧
      exitCarry (Q 21).reverse 1=0 ∧
      exitCarry (Q 23).reverse 1=0 ∧
      ∃ e V, (e=2 ∨ e=6) ∧
        Q 25=[7,12,12,9,5,e]++V ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
          Q 21++[16]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
          (4+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
          10::Q 23) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
          ([7,12,12,9,5,e]++V)++[4]) ∧
        RemainingEarlyRows (Q 23) (Q 21)

theorem returning_head_seven_only_A12
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    WholeRemainingEarlyResult Q R ∧
      (Q 23).take 4=[7,3,7,11] ∧
      (Q 21).take 4=[7,10,10,12] ∧
      (Q 21).take 5=[7,10,10,12,7] := by
  have hPrior : WholeRemainingEarlyResult Q R :=
    returning_head_seven_remaining_early_rows Q h R h29 h7
  refine ⟨hPrior,?_⟩
  have hData := hPrior
  rcases hData with
    ⟨hLow,hSix,hFourteen,hNo6,hS,h13,hTail,hSr,hAr,hPr,
      e,Vold,he,h25old,h20,h22,h24,hRows⟩
  rcases hRows with ⟨hP4,hA4,hA5⟩ | hA12
  · have hGlobal := hSix.1.1
    have hEarly := hGlobal.1
    have hEarlier := hEarly.2.1.2.1
    rcases hEarlier with ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
    have h23 := hGlobal.2.1
    rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,_,_⟩
    have hGAraw : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
      simpa only [h22word] using hGA
    have hGPraw : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
      simpa only [h24word] using hGP
    obtain ⟨k,W,Y,hk,hk1,hW,hY,hX,hT,hWB,hYB,hWImage,hYImage,
      hWf,hYf,hLate,hHeads,hWords⟩ := hLow.2
    obtain ⟨ys,V,hy,h25nine⟩ :=
      three_words_nine_prefix (Q 25) (Q 27) W Y hWords
    have hys9 : ys.length=9 := (a10_nine_target_properties ys hy).1
    have hSeedS := head_thirteen_seed (Q 19) h13
    have hSeedP : ∃ T, Q 23=[7]++T := by
      refine ⟨[3,3,6]++(Q 23).drop 4,?_⟩
      simpa only [hP4,List.cons_append,List.nil_append] using
        (List.take_append_drop 4 (Q 23)).symm
    have hSeedA : ∃ T, Q 21=[7]++T := by
      refine ⟨[10,10,14,16]++(Q 21).drop 5,?_⟩
      simpa only [hA5,List.cons_append,List.nil_append] using
        (List.take_append_drop 5 (Q 21)).symm
    have h24Q : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
        Q 25++[4] :=
      h24.trans (congrArg (fun X : List Nat => X++[4]) h25old.symm)
    have h24nine : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
        (ys++V)++[4] :=
      h24Q.trans (congrArg (fun X : List Nat => X++[4]) h25nine)
    have hMem := complete_phase20_phase22_phase24_nine_memberships
      (Q 19) (Q 21) (Q 23) ys V hys9 hS hA hP hGS hGAraw hGPraw
      hSr hAr hPr hSeedS hSeedA hSeedP
      (by simpa only [Nat.zero_add] using h20) h22 h24nine
    have hGuards := a14_prefix_guards_on_same_nine_cells (Q 23) (Q 21) hP4 hA5
    exact False.elim
      (PhaseTwentyTwentyFourHighSevenA14PrefixCertificate.a14_nine_memberships_false
        ys ((Q 23).take 9) ((Q 21).take 9) ((Q 19).take 9)
        hy hMem.2.2.2.2.2.2.1 hMem.2.2.2.2.2.2.2.1
        hMem.2.2.2.2.2.2.2.2 hGuards.1 hGuards.2)
  · exact hA12

#print axioms returning_head_seven_only_A12
end PhaseTwentyTwentyFourHighSevenA14ActualExclusion
end UniformCapLeftTailDynamics
