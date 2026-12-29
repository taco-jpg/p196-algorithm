import P196.UniformCapLeftTailDynamics.RootEightClosingTailNineAnnotatedPrefix

/-! Two exact carry guards make the same ten-cell Q1 cut strict.
The residual guard uses the actual reverse inlet0. The alternative uses
the saved prefix at forward inlet1, whose value would be zero at a full cut.
These guards do not identify reverse inlet0 with reverse inlet1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseOneThreeSameWordPredecessor
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailTenCarryGuard

theorem one_take_ten_carry_guard_length
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hGuard : exitCarry ((Q 1).drop 10).reverse 0=1 ∨ exitCarry Y 1≠0) :
    PhaseOneThreeWholeState Q B n ∧
      (exitCarry ((Q 1).drop 10).reverse 0=1 ∨ exitCarry Y 1≠0) ∧
      10<(Q 1).length := by
  have hTakeLength : ((Q 1).take 10).length=10 := by
    rw [hTake,hY]
  have hLower : 10≤(Q 1).length := by
    have hBound := List.length_take_le' 10 (Q 1)
    rw [hTakeLength] at hBound
    exact hBound
  have hNe : (Q 1).length≠10 := by
    intro hLength
    have hTakeAll : (Q 1).take 10=Q 1 :=
      List.take_of_length_le (by omega)
    have hWord : Q 1=Y := hTakeAll.symm.trans hTake
    rcases hGuard with hResidual | hForward
    · have hDrop : (Q 1).drop 10=[] := by
        rw [←hLength,List.drop_length]
      have hBad : (0 : Nat)=1 := by
        simpa only [hDrop,List.reverse_nil,exitCarry] using hResidual
      cases hBad
    · exact hForward (by simpa only [hWord] using hParent.2.2.one_forward)
  exact ⟨hParent,hGuard,by omega⟩

theorem closing_tail_ten_from_one_carry_guard
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hGuard : exitCarry ((Q 1).drop 10).reverse 0=1 ∨ exitCarry Y 1≠0) :
    ClosingOpeningWholeState Q B n ∧
      (exitCarry ((Q 1).drop 10).reverse 0=1 ∨ exitCarry Y 1≠0) ∧
      ClosingFilteredCut Q [] 10 ∧
      10<(Q 1).length ∧ 10≤(ClosingTail Q).length ∧
      Q 1=Y++(Q 1).drop 10 ∧ (Q 1).drop 10≠[] ∧
      ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [] := by
  obtain ⟨_,hExactGuard,hStrict⟩ :=
    one_take_ten_carry_guard_length Q B Y n hWhole.1.1 hY hTake hGuard
  have hTen : 10≤(ClosingTail Q).length := by
    have hLength := hWhole.2.length_one
    omega
  obtain ⟨hParent,hCut⟩ := closing_tail_filtered_cut Q B [] n 10 hWhole
    hTen ⟨ClosingTail Q,rfl⟩
  have hWholeTarget : Q 1=Y++(Q 1).drop 10 := by
    simpa only [hTake] using (List.take_append_drop 10 (Q 1)).symm
  have hResidual : (Q 1).drop 10≠[] := by
    intro hNil
    have hLength := congrArg List.length hWholeTarget
    simp only [hNil,List.append_nil,hY] at hLength
    omega
  have hFiltered : ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [] := by
    rw [←hTake]
    exact hCut.filtered_member
  exact ⟨hParent,hExactGuard,hCut,hStrict,hTen,hWholeTarget,hResidual,hFiltered⟩

#print axioms UniformCapLeftTailDynamics.ClosingTailTenCarryGuard.one_take_ten_carry_guard_length
#print axioms UniformCapLeftTailDynamics.ClosingTailTenCarryGuard.closing_tail_ten_from_one_carry_guard
end ClosingTailTenCarryGuard
end UniformCapLeftTailDynamics
