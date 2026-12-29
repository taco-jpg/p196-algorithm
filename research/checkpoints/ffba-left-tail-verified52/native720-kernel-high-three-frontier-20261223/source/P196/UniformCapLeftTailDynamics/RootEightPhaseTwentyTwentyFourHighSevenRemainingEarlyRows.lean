import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourHighSevenA10ActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourHighSevenA16ActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenSixCellActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion

/-! Exact remaining early rows from the existing whole low-three return.
The finite five-row theorem is reused literally. Its A10 and A16 rows are
removed by the existing actual consumers. The A14,16 row remains: the
separate fifth-seven exclusion does not apply to the actual fifth-five
low-three words. Every complete phase20/22/24 map uses the same Q.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourLowNineActualRestriction
open PhaseTwentyFourHighSevenA10ActualExclusion
open PhaseTwentyFourHighSevenA16ActualExclusion
open PhaseTwentyTwentyFourHighSevenSixCellRows
open PhaseTwentyTwentyFourHighSevenSixCellActual
open PhaseTwentyTwentyFourHighSevenFourteenSixteenTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenRemainingEarlyRows

abbrev RemainingEarlyRows (P A : List Nat) : Prop :=
  (P.take 4=[7,3,3,6] ∧
    A.take 4=[7,10,10,14] ∧ A.take 5=[7,10,10,14,16]) ∨
  (P.take 4=[7,3,7,11] ∧
    A.take 4=[7,10,10,12] ∧ A.take 5=[7,10,10,12,7])

theorem low_three_fifth_five (X T W Y : List Nat)
    (hWords : LowThreeCompleteWords X T W Y) :
    X.take 5=[7,12,12,9,5] := by
  rcases hWords.2 with ⟨hX,_⟩|⟨hX,_⟩|⟨hX,_⟩
  all_goals
    exact (congrArg (fun Z : List Nat => Z.take 5) hX).trans rfl

theorem six_rows_five_after_A10_A16 (P A : List Nat)
    (hRows : (P.take 4,A.take 5)∈highSevenSixRowsFive)
    (hNo10 : A.take 4≠[7,10,10,10])
    (hNo16 : A.take 4≠[7,10,10,16]) :
    RemainingEarlyRows P A := by
  have four (d e : Nat) (hTake : A.take 5=[7,10,10,d,e]) :
      A.take 4=[7,10,10,d] := by
    have hWord : A=[7,10,10,d,e]++A.drop 5 :=
      (List.take_append_drop 5 A).symm.trans
        (congrArg (fun Z : List Nat => Z++A.drop 5) hTake)
    exact (congrArg (fun Z : List Nat => Z.take 4) hWord).trans rfl
  simp only [highSevenSixRowsFive,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hRows
  rcases hRows with ⟨hP,hA⟩|⟨hP,hA⟩|⟨hP,hA⟩|⟨hP,hA⟩|⟨hP,hA⟩
  · exact False.elim (hNo10 (four 10 6 hA))
  · exact Or.inl ⟨hP,four 14 16 hA,hA⟩
  · exact Or.inr ⟨hP,four 12 7 hA,hA⟩
  · exact False.elim (hNo16 (four 16 12 hA))
  · exact False.elim (hNo16 (four 16 17 hA))

theorem returning_head_seven_remaining_early_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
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
        RemainingEarlyRows (Q 23) (Q 21) := by
  obtain ⟨hPrior,hNo10⟩ := returning_head_seven_A10_rejected Q h R h29 h7
  have hNo16 := (returning_head_seven_A16_exclusion Q h R h29 h7).2
  have hFourteen :=
    returning_high_three_head_seven_no_71010141610 Q h R h29 h7
  obtain ⟨hSixParent,d,e,V,hde,h25,h20,h22,h24,hRows⟩ :=
    returning_high_three_head_seven_six_cell_rows Q h R h29 h7
  obtain ⟨k,W,Y,hk,hk1,hW,hY,hX,hT,hWB,hYB,hWImage,hYImage,
    hWf,hYf,hLate,hHeads,hWords⟩ := hPrior.2
  have hLow5 : (Q 25).take 5=[7,12,12,9,5] :=
    low_three_fifth_five (Q 25) (Q 27) W Y hWords
  have hFive : [7,12,12,9,5]=[7,12,12,9,d] := by
    calc
      [7,12,12,9,5]=(Q 25).take 5 := hLow5.symm
      _=([7,12,12,9,d,e]++V).take 5 :=
        congrArg (fun Z : List Nat => Z.take 5) h25
      _=[7,12,12,9,d] := rfl
  have hd : d=5 := by
    have h1 := (List.cons.inj hFive).2
    have h2 := (List.cons.inj h1).2
    have h3 := (List.cons.inj h2).2
    have h4 := (List.cons.inj h3).2
    exact (List.cons.inj h4).1.symm
  subst d
  have he : e=2 ∨ e=6 := by
    rcases hde with ⟨_,he⟩|⟨_,he⟩|⟨hBad,_⟩
    · exact Or.inl he
    · exact Or.inr he
    · exact False.elim ((by decide : (5:Nat)≠7) hBad)
  have hRowsFive :
      ((Q 23).take 4,(Q 21).take 5)∈highSevenSixRowsFive := by
    simpa only [highSevenSixCorrelatedRows] using hRows
  have hRemaining := six_rows_five_after_A10_A16
    (Q 23) (Q 21) hRowsFive hNo10 hNo16
  have hEarly := hSixParent.1.1.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have hTail : exitCarry (Q 19).tail.reverse 0=0 := hEarly.2.2.2.1
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    intro x hx
    exact hStep.1 x (List.mem_append_left _ hx)
  obtain ⟨d0,V0,_,_,hSr,hAr,hPr,_,_,_,_,_⟩ := hSixParent.2.2.2
  exact ⟨hPrior,hSixParent,hFourteen.1,hFourteen.2,hS,h19,hTail,
    hSr,hAr,hPr,e,V,he,h25,h20,h22,h24,hRemaining⟩

#print axioms low_three_fifth_five
#print axioms six_rows_five_after_A10_A16
#print axioms returning_head_seven_remaining_early_rows
end PhaseTwentyTwentyFourHighSevenRemainingEarlyRows
end UniformCapLeftTailDynamics
