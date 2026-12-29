import P196.UniformCapLeftTailDynamics.RootEightClosingTailNineAnnotatedPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseOneFinalFourEight

/-! A saved ten-cell Q1 prefix with final cell different from four and eight
cannot be the whole Q1 word. The resulting strict target length gives the
ten-cell closing-tail guard. The full M-length-ten endpoint remains allowed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseOneThreeSameWordPredecessor PhaseOneFinalFourEight
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailTenGuardedPrefix

theorem one_take_ten_nonfinal_length
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hNotFour : Y.reverse.headD 0≠4) (hNotEight : Y.reverse.headD 0≠8) :
    PhaseOneThreeWholeState Q B n ∧
      (∃ P, (Q 1=P++[4] ∧ exitCarry P 1=0) ∨
        (Q 1=P++[8] ∧ exitCarry P 1=1)) ∧
      10<(Q 1).length := by
  have hFinal := (phase1_final_four_eight Q B n hParent).2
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
    obtain ⟨P,hRows⟩ := hFinal
    rcases hRows with ⟨hFour,_⟩ | ⟨hEight,_⟩
    · have hLast : Y.reverse.headD 0=4 := by
        rw [←hWord,hFour]
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,List.headD_cons]
      exact hNotFour hLast
    · have hLast : Y.reverse.headD 0=8 := by
        rw [←hWord,hEight]
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,List.headD_cons]
      exact hNotEight hLast
  exact ⟨hParent,hFinal,by omega⟩

theorem closing_tail_ten_from_nonfinal_one_take_ten
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y)
    (hNotFour : Y.reverse.headD 0≠4) (hNotEight : Y.reverse.headD 0≠8) :
    ClosingOpeningWholeState Q B n ∧
      (∃ P, (Q 1=P++[4] ∧ exitCarry P 1=0) ∨
        (Q 1=P++[8] ∧ exitCarry P 1=1)) ∧
      ClosingFilteredCut Q [] 10 ∧
      10<(Q 1).length ∧ 10≤(ClosingTail Q).length ∧
      Q 1=Y++(Q 1).drop 10 ∧ (Q 1).drop 10≠[] ∧
      ClosingTailEndpoint Q 10∈ClosingTerminalRows Y [] := by
  obtain ⟨_,hFinal,hStrict⟩ := one_take_ten_nonfinal_length Q B Y n hWhole.1.1
    hY hTake hNotFour hNotEight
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
  exact ⟨hParent,hFinal,hCut,hStrict,hTen,hWholeTarget,hResidual,hFiltered⟩

#print axioms UniformCapLeftTailDynamics.ClosingTailTenGuardedPrefix.one_take_ten_nonfinal_length
#print axioms UniformCapLeftTailDynamics.ClosingTailTenGuardedPrefix.closing_tail_ten_from_nonfinal_one_take_ten
end ClosingTailTenGuardedPrefix
end UniformCapLeftTailDynamics
