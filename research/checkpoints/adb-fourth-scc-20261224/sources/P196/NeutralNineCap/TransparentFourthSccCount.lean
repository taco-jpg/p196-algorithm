import P196.NeutralNineCap.TransparentFourthSccData
import P196.NeutralNineCap.TransparentFourthCountSplit
import Lean.PrivateName
namespace NeutralNineCap.TransparentFourthSccCount
open NeutralNineCap.TransparentFourthScc NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sccCountPair (a x : Nat) : Nat :=
  ((List.range 19).filter (fun w => fourthSupport a x w && recurrent a x w)).length
def sccCountRow (a : Nat) : Nat := ((List.range 19).map (sccCountPair a)).sum

/-- No old finite count is reevaluated for an unchanged pair. -/
theorem unchanged_pair (a x : Nat) (h4 : a≠4 ∨ x≠9) (h10 : a≠10 ∨ x≠8) :
    sccCountPair a x = countPair a x := by
  have hr (w : Nat) : recurrent a x w=true := by
    rcases h4 with h4|h4 <;> rcases h10 with h10|h10 <;>
      simp [recurrent,h4,h10]
  have hp : (fun w => fourthSupport a x w && recurrent a x w) =
      (fun w => fourthSupport a x w) := by
    funext w
    simp only [hr w,Bool.and_true]
  exact congrArg (fun p : Nat → Bool => ((List.range 19).filter p).length) hp

theorem unchanged_row (a : Nat) (h4 : a≠4) (h10 : a≠10) :
    sccCountRow a = countRow a := by
  have heq : sccCountPair a = countPair a :=
    funext (fun x => unchanged_pair a x (Or.inl h4) (Or.inl h10))
  simp only [sccCountRow,countRow,heq]

/-- Only the two changed nineteen-element filters are newly evaluated. -/
theorem scc_pair49 : sccCountPair 4 9 = 5 := by decide
theorem scc_pair108 : sccCountPair 10 8 = 6 := by decide

macro "sccOld49" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFourthCountRow04
    `NeutralNineCap.TransparentFourthCountSplit.pair9))
macro "sccOld108" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFourthCountRow10
    `NeutralNineCap.TransparentFourthCountSplit.pair8))

theorem scc_row4 : sccCountRow 4 = 5 := by
  have H := row4
  have HP : countPair 4 9 = 8 := sccOld49
  have e0 := unchanged_pair 4 0 (by decide) (by decide)
  have e1 := unchanged_pair 4 1 (by decide) (by decide)
  have e2 := unchanged_pair 4 2 (by decide) (by decide)
  have e3 := unchanged_pair 4 3 (by decide) (by decide)
  have e4 := unchanged_pair 4 4 (by decide) (by decide)
  have e5 := unchanged_pair 4 5 (by decide) (by decide)
  have e6 := unchanged_pair 4 6 (by decide) (by decide)
  have e7 := unchanged_pair 4 7 (by decide) (by decide)
  have e8 := unchanged_pair 4 8 (by decide) (by decide)
  have e10 := unchanged_pair 4 10 (by decide) (by decide)
  have e11 := unchanged_pair 4 11 (by decide) (by decide)
  have e12 := unchanged_pair 4 12 (by decide) (by decide)
  have e13 := unchanged_pair 4 13 (by decide) (by decide)
  have e14 := unchanged_pair 4 14 (by decide) (by decide)
  have e15 := unchanged_pair 4 15 (by decide) (by decide)
  have e16 := unchanged_pair 4 16 (by decide) (by decide)
  have e17 := unchanged_pair 4 17 (by decide) (by decide)
  have e18 := unchanged_pair 4 18 (by decide) (by decide)
  unfold countRow at H
  unfold sccCountRow
  rw [range19] at H ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H ⊢
  rw [HP] at H
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e10,e11,e12,e13,e14,e15,e16,e17,e18,scc_pair49]
  omega

theorem scc_row10 : sccCountRow 10 = 41 := by
  have H := row10
  have HP : countPair 10 8 = 10 := sccOld108
  have e0 := unchanged_pair 10 0 (by decide) (by decide)
  have e1 := unchanged_pair 10 1 (by decide) (by decide)
  have e2 := unchanged_pair 10 2 (by decide) (by decide)
  have e3 := unchanged_pair 10 3 (by decide) (by decide)
  have e4 := unchanged_pair 10 4 (by decide) (by decide)
  have e5 := unchanged_pair 10 5 (by decide) (by decide)
  have e6 := unchanged_pair 10 6 (by decide) (by decide)
  have e7 := unchanged_pair 10 7 (by decide) (by decide)
  have e9 := unchanged_pair 10 9 (by decide) (by decide)
  have e10 := unchanged_pair 10 10 (by decide) (by decide)
  have e11 := unchanged_pair 10 11 (by decide) (by decide)
  have e12 := unchanged_pair 10 12 (by decide) (by decide)
  have e13 := unchanged_pair 10 13 (by decide) (by decide)
  have e14 := unchanged_pair 10 14 (by decide) (by decide)
  have e15 := unchanged_pair 10 15 (by decide) (by decide)
  have e16 := unchanged_pair 10 16 (by decide) (by decide)
  have e17 := unchanged_pair 10 17 (by decide) (by decide)
  have e18 := unchanged_pair 10 18 (by decide) (by decide)
  unfold countRow at H
  unfold sccCountRow
  rw [range19] at H ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H ⊢
  rw [HP] at H
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,scc_pair108]
  omega

/-- Exact retained-triple count, using the original1005 theorem algebraically. -/
theorem scc_fourth_counts : (List.range 19 |>.map sccCountRow).sum = 998 := by
  have H := fourth_counts
  have e0 := unchanged_row 0 (by decide) (by decide)
  have e1 := unchanged_row 1 (by decide) (by decide)
  have e2 := unchanged_row 2 (by decide) (by decide)
  have e3 := unchanged_row 3 (by decide) (by decide)
  have e5 := unchanged_row 5 (by decide) (by decide)
  have e6 := unchanged_row 6 (by decide) (by decide)
  have e7 := unchanged_row 7 (by decide) (by decide)
  have e8 := unchanged_row 8 (by decide) (by decide)
  have e9 := unchanged_row 9 (by decide) (by decide)
  have e11 := unchanged_row 11 (by decide) (by decide)
  have e12 := unchanged_row 12 (by decide) (by decide)
  have e13 := unchanged_row 13 (by decide) (by decide)
  have e14 := unchanged_row 14 (by decide) (by decide)
  have e15 := unchanged_row 15 (by decide) (by decide)
  have e16 := unchanged_row 16 (by decide) (by decide)
  have e17 := unchanged_row 17 (by decide) (by decide)
  have e18 := unchanged_row 18 (by decide) (by decide)
  rw [range19] at H ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H ⊢
  rw [row4,row10] at H
  rw [e0,e1,e2,e3,e5,e6,e7,e8,e9,e11,e12,e13,e14,e15,e16,e17,e18,scc_row4,scc_row10]
  omega

#print axioms unchanged_pair
#print axioms unchanged_row
#print axioms scc_pair49
#print axioms scc_pair108
#print axioms scc_row4
#print axioms scc_row10
#print axioms scc_fourth_counts
end NeutralNineCap.TransparentFourthSccCount
