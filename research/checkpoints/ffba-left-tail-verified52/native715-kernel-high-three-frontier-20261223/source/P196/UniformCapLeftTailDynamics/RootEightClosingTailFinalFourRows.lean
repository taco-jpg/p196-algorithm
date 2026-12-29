import P196.UniformCapLeftTailDynamics.RootEightPhaseOneFinalFourEight
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The actual closing tail has forward exit one. Its aligned image supplies
the complete opening map, whose final output is four or eight. The same
closing word therefore has four correlated final-cell/carry alternatives.
The whole closing and opening parent is retained first.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseOneFinalFourEight ClosingOpeningSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailFinalFourRows

private theorem closing_last_scalar
    (d c q a y : Nat) (hd : d≤18) (hc : c≤1) (hq : q≤1)
    (hForward : (d+c)/10=1)
    (ha : a=(d+c)%10+(d+1)%10)
    (hy : y=2+(a+q)/10+a%10) (hLast : y=4 ∨ y=8) :
    (d=10 ∧ c=1 ∧ y=4) ∨
    (d=12 ∧ c=1 ∧ y=8) ∨
    (d=15 ∧ c=0 ∧ y=4) ∨
    (d=17 ∧ c=0 ∧ y=8) := by
  have hdLow : 9≤d := by omega
  have hdCases :
      d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨
      d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 := by omega
  have hcBit : c=0 ∨ c=1 := by omega
  have hqBit : q=0 ∨ q=1 := by omega
  subst a
  rcases hdCases with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    rcases hcBit with rfl | rfl <;>
    rcases hqBit with rfl | rfl <;>
    rcases hLast with rfl | rfl <;> omega

theorem closing_final_source_choices
    (P Y : List Nat) (d : Nat) (hP : bounded P) (hd : d≤18)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (P++[d]) 0 1))
    (hForward : exitCarry (P++[d]) 0=1)
    (hMap :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (P++[d]) 0 1)
        1 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (P++[d]) 0 1).reverse 0)
        2=Y)
    (hLast : Y.reverse.headD 0=4 ∨ Y.reverse.headD 0=8) :
    (d=10 ∧ exitCarry P 0=1 ∧ Y.reverse.headD 0=4) ∨
    (d=12 ∧ exitCarry P 0=1 ∧ Y.reverse.headD 0=8) ∨
    (d=15 ∧ exitCarry P 0=0 ∧ Y.reverse.headD 0=4) ∨
    (d=17 ∧ exitCarry P 0=0 ∧ Y.reverse.headD 0=8) := by
  let c := exitCarry P 0
  have hc : c≤1 := exit_bound P 0 (by decide) hP
  have hForwardCell : (d+c)/10=1 := by
    simpa only [exit_append,exitCarry] using hForward
  have hdLow : 9≤d := by omega
  have hRightQ : (d+1)/10=1 := by omega
  have hRight : exitCarry ([d] : List Nat).reverse 1=1 := by
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry]
      using hRightQ
  let a := (d+c)%10+(d+1)%10
  have hSingle :
      N152CarrySeparation.NeutralRunInverse.aligned [d] c 1=[a] := by
    rfl
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (P++[d]) 0 1=
        N152CarrySeparation.NeutralRunInverse.aligned P 0 1++[a] := by
    have h := N152CarrySeparation.NeutralRunInverse.aligned_append P [d] 0 1
    rw [hRight,hSingle] at h
    exact h
  let U := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  have hU : bounded U := by
    intro z hz
    apply hImage z
    rw [hAligned]
    exact List.mem_append_left _ hz
  let q := exitCarry U 1
  have hq : q≤1 := exit_bound U 1 (by decide) hU
  have hMapExact :
      paddedScan (U++[a]) 1 0 (3+exitCarry (U++[a]).reverse 0) 2=Y := by
    simpa only [hAligned] using hMap
  obtain ⟨F,hF⟩ :=
    padded_scan_last_cell U a 1 0 (3+exitCarry (U++[a]).reverse 0) 2
  have hFinal : Y.reverse.headD 0=2+(a+q)/10+a%10 := by
    have h := congrArg (fun W : List Nat => W.reverse.headD 0)
      (hMapExact.symm.trans hF)
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons,
      exit_append,exitCarry,Nat.add_zero] using h
  exact closing_last_scalar d c q a (Y.reverse.headD 0)
    hd hc hq hForwardCell rfl hFinal hLast

theorem closing_tail_final_four_rows
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      ∃ P,
        (ClosingTail Q=P++[10] ∧ exitCarry P 0=1 ∧ (Q 1).reverse.headD 0=4) ∨
        (ClosingTail Q=P++[12] ∧ exitCarry P 0=1 ∧ (Q 1).reverse.headD 0=8) ∨
        (ClosingTail Q=P++[15] ∧ exitCarry P 0=0 ∧ (Q 1).reverse.headD 0=4) ∨
        (ClosingTail Q=P++[17] ∧ exitCarry P 0=0 ∧ (Q 1).reverse.headD 0=8) := by
  have h := hWhole.2
  have hLast : (Q 1).reverse.headD 0=4 ∨ (Q 1).reverse.headD 0=8 := by
    obtain ⟨_,P,hP⟩ := phase1_final_four_eight Q B n hWhole.1.1
    rcases hP with ⟨hP,_⟩ | ⟨hP,_⟩
    · left
      rw [hP]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.headD_cons]
    · right
      rw [hP]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.headD_cons]
  have hNonempty : ClosingTail Q≠[] := by
    intro hEmpty
    have hBad : (0 : Nat)=1 := by
      simpa only [hEmpty,exitCarry] using h.source_forward
    cases hBad
  cases hReverse : (ClosingTail Q).reverse with
  | nil =>
    have hEmpty : ClosingTail Q=[] := by
      have h := congrArg List.reverse hReverse
      simpa only [List.reverse_reverse,List.reverse_nil] using h
    exact False.elim (hNonempty hEmpty)
  | cons d R =>
    have hWord : ClosingTail Q=R.reverse++[d] := by
      have h := congrArg List.reverse hReverse
      simpa only [List.reverse_reverse,List.reverse_cons] using h
    have hP : bounded R.reverse := by
      intro z hz
      apply h.source_bounded z
      rw [hWord]
      exact List.mem_append_left _ hz
    have hd : d≤18 := by
      apply h.source_bounded d
      rw [hWord]
      exact List.mem_append_right _ (by simp only [List.mem_cons_self])
    have hImage :
        bounded (N152CarrySeparation.NeutralRunInverse.aligned (R.reverse++[d]) 0 1) := by
      rw [←hWord]
      exact h.image_bounded
    have hForward : exitCarry (R.reverse++[d]) 0=1 := by
      rw [←hWord]
      exact h.source_forward
    have hMap :
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (R.reverse++[d]) 0 1)
          1 0
          (3+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (R.reverse++[d]) 0 1).reverse 0)
          2=Q 1 := by
      rw [←hWord]
      exact h.same_one_map
    have hChoices := closing_final_source_choices R.reverse (Q 1) d
      hP hd hImage hForward hMap hLast
    refine ⟨hWhole,R.reverse,?_⟩
    rcases hChoices with ⟨rfl,hCarry,hLast⟩ | ⟨rfl,hCarry,hLast⟩ |
      ⟨rfl,hCarry,hLast⟩ | ⟨rfl,hCarry,hLast⟩
    · exact Or.inl ⟨hWord,hCarry,hLast⟩
    · exact Or.inr (Or.inl ⟨hWord,hCarry,hLast⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hWord,hCarry,hLast⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hWord,hCarry,hLast⟩))

#print axioms UniformCapLeftTailDynamics.ClosingTailFinalFourRows.closing_last_scalar
#print axioms UniformCapLeftTailDynamics.ClosingTailFinalFourRows.closing_final_source_choices
#print axioms UniformCapLeftTailDynamics.ClosingTailFinalFourRows.closing_tail_final_four_rows
end ClosingTailFinalFourRows
end UniformCapLeftTailDynamics
