import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenSixCellRows

/-! Actual six-cell strengthening with the entire preceding head7 result.
The original same-Q parent and all prior witnesses remain a conjunct.
The new finite row membership correlates Q23.take4 with Q21.take5 using
the same actual Q25 six-cell prefix and complete terminal maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyTwoTwentyEightHighThreeRows
open PhaseTwentyTwentyFourHighSevenActual
open PhaseTwentyTwentyFourHighSevenSixCellRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourHighSevenSixCellActual

abbrev HighSevenFivePrefixParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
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

private theorem high_pairs_six_prefix
    (X Y : List Nat)
    (hRows : (X.take 8,Y.take 8)∈highThreePhase24HighPairs) :
    ∃ d e V, ((d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7)) ∧
      Y=[7,12,12,9,d,e]++V := by
  have extend (d e b c : Nat)
      (hde : (d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7))
      (hY : Y.take 8=[7,12,12,9,d,e,b,c]) :
      ∃ d e V, ((d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7)) ∧
        Y=[7,12,12,9,d,e]++V := by
    refine ⟨d,e,[b,c]++Y.drop 8,hde,?_⟩
    have hRebuild := (List.take_append_drop 8 Y).symm
    rw [hY] at hRebuild
    simpa only [List.cons_append,List.nil_append] using hRebuild
  simp only [highThreePhase24HighPairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hRows
  rcases hRows with ⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|
    ⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩|⟨_,hY⟩
  · exact extend 5 2 1 3 (Or.inl ⟨rfl,rfl⟩) hY
  · exact extend 5 2 1 8 (Or.inl ⟨rfl,rfl⟩) hY
  · exact extend 5 2 5 13 (Or.inl ⟨rfl,rfl⟩) hY
  · exact extend 5 6 11 7 (Or.inr (Or.inl ⟨rfl,rfl⟩)) hY
  · exact extend 7 7 3 1 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hY
  · exact extend 7 7 3 6 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hY
  · exact extend 7 7 7 11 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hY
  · exact extend 7 7 3 1 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hY
  · exact extend 7 7 3 5 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hY
  · exact extend 7 7 7 11 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hY

theorem returning_high_three_head_seven_six_cell_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    HighSevenFivePrefixParent Q R ∧
      ∃ d e V, ((d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7)) ∧
        Q 25=[7,12,12,9,d,e]++V ∧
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
          ([7,12,12,9,d,e]++V)++[4]) ∧
        ((Q 23).take 4,(Q 21).take 5)∈highSevenSixCorrelatedRows d := by
  have hParent : HighSevenFivePrefixParent Q R :=
    returning_high_three_head_seven_prefixes Q h R h29 h7
  have hData := hParent
  rcases hData with
    ⟨hWhole,_,_,d0,V0,_,h25old,hSr,hAr,hPr,h20raw,h22raw,h24old,_,_⟩
  have hGlobal := hWhole.1
  have hPhysical := hWhole.2.1
  have hEarly := hGlobal.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have h21 : (Q 21).headD 0=7 := hEarly.2.2.2.2
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
  have h23 := hGlobal.2.1
  rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,_,_⟩
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    have hBound := hStep.1
    intro x hx
    exact hBound x (List.mem_append_left _ hx)
  have hSeedS : ∃ S0, Q 19=13::S0 := by
    cases hWord : Q 19 with
    | nil =>
      have hz : (0 : Nat)=13 := by
        simpa only [hWord,List.headD_nil] using h19
      exact False.elim ((by decide : (0 : Nat)≠13) hz)
    | cons a S0 =>
      have ha : a=13 := by
        simpa only [hWord,List.headD_cons] using h19
      exact ⟨S0,by simp only [hWord,ha]⟩
  have hSeedA : ∃ A0, Q 21=7::A0 := by
    cases hWord : Q 21 with
    | nil =>
      have hz : (0 : Nat)=7 := by
        simpa only [hWord,List.headD_nil] using h21
      exact False.elim ((by decide : (0 : Nat)≠7) hz)
    | cons a A0 =>
      have ha : a=7 := by
        simpa only [hWord,List.headD_cons] using h21
      exact ⟨A0,by simp only [hWord,ha]⟩
  have h25head : (Q 25).headD 0=7 := by
    simpa only [List.cons_append,List.headD_cons] using
      congrArg (fun W : List Nat => W.headD 0) h25old
  have hTakeHead (W : List Nat) :
      (W.take 8).headD 0=W.headD 0 := by
    cases W <;> rfl
  have h25prefix :
      ∃ d e V, ((d=5 ∧ e=2) ∨ (d=5 ∧ e=6) ∨ (d=7 ∧ e=7)) ∧
        Q 25=[7,12,12,9,d,e]++V := by
    rcases hPhysical.2.2 with ⟨_,hLow⟩|⟨_,hHigh⟩
    · simp only [highThreePhase22LowPairs,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at hLow
      rcases hLow with ⟨_,hY⟩|⟨_,hY⟩
      all_goals
        have hHead := congrArg (fun W : List Nat => W.headD 0) hY
        have h5 : (Q 25).headD 0=5 := by
          simpa only [hTakeHead,List.headD_cons] using hHead
        exact False.elim ((by decide : (7 : Nat)≠5) (h25head.symm.trans h5))
    · exact high_pairs_six_prefix (Q 27) (Q 25) hHigh
  obtain ⟨d,e,V,hde,h25⟩ := h25prefix
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have h24full : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] := by
    simpa only [←h25old] using h24old
  have h24raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      ([7,12,12,9,d,e]++V)++[4] := by
    simpa only [h25] using h24full
  have hRaw := complete_phase20_phase22_phase24_high_seven_six_cell_rows
    (Q 19) (Q 21) (Q 23) V d e hS hA hP hGS hGAraw hGPraw
    hSr hAr hPr hSeedS hSeedA hde h20raw h22raw h24raw
  exact ⟨hParent,d,e,V,hde,h25,h20raw,h22raw,h24raw,hRaw.2.2.2⟩

#print axioms high_pairs_six_prefix
#print axioms returning_high_three_head_seven_six_cell_rows
end PhaseTwentyTwentyFourHighSevenSixCellActual
end UniformCapLeftTailDynamics
