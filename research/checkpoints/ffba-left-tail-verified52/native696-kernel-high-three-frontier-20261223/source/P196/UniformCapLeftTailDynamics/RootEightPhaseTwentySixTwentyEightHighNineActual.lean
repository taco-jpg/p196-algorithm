import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighNineSuffix

/-! Actual high-nine suffix attachment on the same Q25/Q27/Q29 words.
The complete head7 parent is retained first. The two selected row guards
are conclusions' conditions, not additional physical-cap assumptions.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseTwentySixTwentyEightHighNineSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighNineActual

abbrev HighNineActualParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
  HighSevenWholeParent Q R ∧
      Q 29=highThreeTargetPrefix++R ∧ (Q 23).headD 0=7 ∧
      ∃ d V, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V ∧
        exitCarry (Q 19).reverse 0=1 ∧
        exitCarry (Q 21).reverse 1=0 ∧
        exitCarry (Q 23).reverse 1=0 ∧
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
          ([7,12,12,9,d]++V)++[4]) ∧
        (Q 23).take 2=[7,3] ∧ (Q 21).take 3=[7,10,10]

abbrev HighNineCompleteSuffix (W Y R : List Nat) (z : Nat) : Prop :=
  (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) ∧ (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1) 0 1 (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=(10::6::5::4::5::6::6::12::R)++[10]) ∧
    exitCarry Y.reverse 1=0 ∧ exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=0 ∧
    Y≠[] ∧ (Y.headD 0≤4 ∨ Y.headD 0=9) ∧
    Terminal16State Y 3 ∧ R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) 0 1 9 4 ∧ ((z=1 ∧ exitCarry W.reverse 0=1 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)) ∨ (z=6 ∧ exitCarry W.reverse 0=0 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)))

theorem returning_high_three_head_seven_high_nine_suffix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighNineActualParent Q R ∧
      ∀ z : Nat, (z=1 ∨ z=6) →
        (Q 25).take 8=[7,12,12,9,7,7,3,z] →
        (Q 27).take 8=[5,11,10,15,5,11,11,9] →
        ∃ W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
          Q 25=[7,12,12,9,7,7,3,z]++W ∧
          Q 27=[5,11,10,15,5,11,11,9]++Y ∧
          bounded W ∧ bounded Y ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) ∧
          bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) ∧
          HighNineCompleteSuffix W Y R z ∧ 2≤Y.headD 0 := by
  have hParent : HighNineActualParent Q R :=
    returning_high_three_head_seven_prefixes Q h R h29 h7
  refine ⟨hParent,?_⟩
  intro z hz h25take h27take
  let W := (Q 25).drop 8
  let Y := (Q 27).drop 8
  have h25word : Q 25=[7,12,12,9,7,7,3,z]++W := by
    have hb := (List.take_append_drop 8 (Q 25)).symm
    simpa only [h25take,W] using hb
  have h27word : Q 27=[5,11,10,15,5,11,11,9]++Y := by
    have hb := (List.take_append_drop 8 (Q 27)).symm
    simpa only [h27take,Y] using hb
  have hWhole := hParent.1
  have h23 := hWhole.1.2.1
  have h27 := hWhole.1.2.2.1
  rcases h23 with ⟨_,_,_,_,_,_,_,_,hX,_,_,h26word,hGX,_,h26,_⟩
  rcases h27 with ⟨hT,_,_,_,h28word,hGT,h28,_⟩
  have hW : bounded W := by
    intro a ha
    apply hX a
    rw [h25word]
    exact List.mem_append_right _ ha
  have hY : bounded Y := by
    intro a ha
    apply hT a
    rw [h27word]
    exact List.mem_append_right _ ha
  have hExitX : exitCarry [7,12,12,9,7,7,3,z] 0=0 := by
    rcases hz with rfl|rfl <;> decide
  have hExitT : exitCarry [5,11,10,15,5,11,11,9] 1=1 := by decide
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) := by
    intro a ha
    apply hGX a
    rw [h26word,h25word,N152CarrySeparation.NeutralRunInverse.aligned_append,hExitX]
    exact List.mem_append_right _ ha
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) := by
    intro a ha
    apply hGT a
    rw [h28word,h27word,N152CarrySeparation.NeutralRunInverse.aligned_append,hExitT]
    exact List.mem_append_right _ ha
  have h26raw :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned
          (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=
        (5::11::10::15::5::11::11::9::Y)++[16] := by
    simpa only [phase26Prefix,paddedScan,h26word,h25word,h27word,
      List.cons_append,List.nil_append] using h26
  have h28raw :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned
          (5::11::10::15::5::11::11::9::Y) 1 1) 0 1
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned
            (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=
        (10::6::5::4::5::6::6::12::R)++[10] := by
    simpa only [phase28Prefix,paddedScan,h28word,h27word,h29,highThreeTargetPrefix,
      List.cons_append,List.nil_append] using h28
  have hRaw : HighNineCompleteSuffix W Y R z :=
    phase26_phase28_high_one_six_complete_suffix W Y R z hz hW hY hN hK h26raw h28raw
  have hRawData := hRaw
  rcases hRawData with ⟨_,_,_,_,hYne,_,hState,_,_⟩
  have hLower := (terminal16_head_bounds Y 3 hState).1
  have hHead : (Y++[16]).headD 0=Y.headD 0 := by
    cases Y with
    | nil => exact False.elim (hYne rfl)
    | cons y L => rfl
  rw [hHead] at hLower
  have hLower2 : 2≤Y.headD 0 := by omega
  exact ⟨W,Y,rfl,rfl,h25word,h27word,hW,hY,hN,hK,hRaw,hLower2⟩

#print axioms returning_high_three_head_seven_high_nine_suffix
end PhaseTwentySixTwentyEightHighNineActual
end UniformCapLeftTailDynamics
