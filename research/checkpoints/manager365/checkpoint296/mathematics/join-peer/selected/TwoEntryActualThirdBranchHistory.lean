import P196.Direct196Nongrowth.TwoEntryActualOneNextContraction
import P196.Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
import P196.Direct196Nongrowth.TwoEntryActualSeventeenAncestry

/-! SOURCE_ONLY_UNCOMPILED. A single existing canonical w/W carries the
complete third cover, the unchanged one-next correlation and the new
necessary seventeen ancestry. All other third alternatives remain explicit.
The original7 inputs and every retained guard/start field are unchanged. -/
namespace Direct196Nongrowth.TwoEntryActualThirdBranchHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryGrowingThirdCover
open Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
open Direct196Nongrowth.TwoEntryActualOneNextContraction
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
set_option autoImplicit false
set_option Elab.async false

def ActualThirdBranchHistory (t P : Nat) (d p g : Nat → Nat) : Prop :=
  ActualGrowingCoupledPredecessor t P d p g ∧
  Next349FourthData P P (columnSum d P) p g ∧
  NineBandAt P g 3 ∧ CoupledNineAt P (columnSum d P) p g 3 ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
    (columnSum w W 3 = 1 →
      columnSum w W 4 = 17 ∧
      carry (columnSum w W) 4 = 0 ∧
      carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 3) = 0 ∧
      carry (columnSum w W) (W - 4) = 1 ∧
      GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
      GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
      columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
      p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9) ∧
    ((columnSum w W 3 = 1 ∧ columnSum d P 3 = 9 ∧
        columnSum w W 4 = 17 ∧
        Actual12117117Ancestry (t - 5) W w) ∨
      (columnSum w W 3 = 10 ∧ columnSum d P 3 = 9) ∨
      (columnSum w W 3 = 6 ∧ columnSum d P 3 = 14) ∨
      (columnSum w W 3 = 15 ∧ columnSum d P 3 = 14) ∨
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))

theorem retain_same_actual_branch_history
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualThirdBranchHistory t P d p g := by
  have hP : 5 ≤ P := fourth.2.2.1
  have coupledStart := nine_coupled_at P (columnSum d P) p g 3
    old.2.1 (by omega) start
  obtain ⟨retained, w, W, hw, stepw, map, surviving, membership, digits,
      coupled, oneNext⟩ :=
    retain_existing_one_next t P d p g ht old coupledStart
  have q0 : columnSum w W 0 = 12 := surviving.2.2.2.1
  have q1 : columnSum w W 1 = 1 := surviving.2.2.2.2.2.1
  have q2 : columnSum w W 2 = 17 := surviving.2.2.2.2.2.2.2.2.1
  have width : P = W + 1 := coupled.1
  have hW : 4 ≤ W := by omega
  have covered := same_third_cover W P (columnSum w W) (columnSum d P) p g
    coupled hW q0 q1 q2 fourth.2.1 start.1
  have hPrefix : wordPrefix (columnSum w W) 3 = [12,1,17] := by
    change [columnSum w W 0, columnSum w W 1, columnSum w W 2] = [12,1,17]
    rw [q0, q1, q2]
  have history (hq : columnSum w W 3 = 1) :
      Actual12117117Ancestry (t - 5) W w :=
    actual_12117117_ancestry (t - 5) W w (by omega) hw hPrefix hq (oneNext hq).1
  refine ⟨retained, fourth, start, coupledStart,
    w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext, ?_⟩
  rcases covered with ⟨h9, h3⟩ | ⟨h14, h3⟩ | ⟨hq18, h3⟩
  · rcases h9 with hq1 | hq10
    · exact Or.inl ⟨hq1, h3, (oneNext hq1).1, history hq1⟩
    · exact Or.inr (Or.inl ⟨hq10, h3⟩)
  · rcases h14 with hq6 | hq15
    · exact Or.inr (Or.inr (Or.inl ⟨hq6, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq15, h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq18, h3⟩)))

theorem retain_both_old_results
    (t P : Nat) (d p g : Nat → Nat)
    (h : ActualThirdBranchHistory t P d p g) :
    (ActualGrowingCoupledPredecessor t P d p g ∧
    ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
      step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
      SameIncomingDigits w d W P ∧
      Surviving349 (columnSum w W) W P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
      Output349Digits d P ∧
      SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
      (columnSum w W 3 = 1 →
        columnSum w W 4 = 17 ∧
        carry (columnSum w W) 4 = 0 ∧
        carry (columnSum w W) 5 = 1 ∧
        carry (columnSum w W) (W - 3) = 0 ∧
        carry (columnSum w W) (W - 4) = 1 ∧
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
        columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
        p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9)) ∧
    (ActualGrowingCoupledPredecessor t P d p g ∧
    Next349FourthData P P (columnSum d P) p g ∧
    NineBandAt P g 3 ∧
    ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
      step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
      SameIncomingDigits w d W P ∧
      Surviving349 (columnSum w W) W P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
      Output349Digits d P ∧
      SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
      ((((columnSum w W 3 = 1 ∨ columnSum w W 3 = 10) ∧
          columnSum d P 3 = 9) ∨
        ((columnSum w W 3 = 6 ∨ columnSum w W 3 = 15) ∧
          columnSum d P 3 = 14) ∨
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)))) := by
  rcases h with ⟨old, fourth, start, _coupledStart,
    w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext, branches⟩
  have covered :
      (((columnSum w W 3 = 1 ∨ columnSum w W 3 = 10) ∧ columnSum d P 3 = 9) ∨
        ((columnSum w W 3 = 6 ∨ columnSum w W 3 = 15) ∧ columnSum d P 3 = 14) ∨
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) := by
    rcases branches with h1 | h10 | h6 | h15 | h18
    · exact Or.inl ⟨Or.inl h1.1, h1.2.1⟩
    · exact Or.inl ⟨Or.inr h10.1, h10.2⟩
    · exact Or.inr (Or.inl ⟨Or.inl h6.1, h6.2⟩)
    · exact Or.inr (Or.inl ⟨Or.inr h15.1, h15.2⟩)
    · exact Or.inr (Or.inr h18)
  exact ⟨⟨old, w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext⟩,
    ⟨old, fourth, start, w, W, hw, stepw, map, surviving, membership, digits,
      coupled, covered⟩⟩

#print axioms ActualThirdBranchHistory
#print axioms retain_same_actual_branch_history
#print axioms retain_both_old_results
end Direct196Nongrowth.TwoEntryActualThirdBranchHistory
