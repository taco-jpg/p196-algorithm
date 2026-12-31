import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineContextFullAudit

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext

set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    ActualGrowingCoupledPredecessor t P d p g ↔
      (Actual349Ancestry (t - 4) P d ∧
  SameCoupledContext P (columnSum d P) p g ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g) := Iff.rfl

example
    (t P : Nat) (d p g : Nat → Nat)
    (ancestry : Actual349Ancestry (t - 4) P d)
    (old : SameCoupledContext P (columnSum d P) p g) :
    ActualGrowingCoupledPredecessor t P d p g := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.retain_existing_actual_predecessor t P d p g ancestry old

example
    (t P : Nat) (d p g : Nat → Nat) (s k : Nat)
    (ancestry : Actual349Ancestry (t - 4) P d)
    (old : SameCoupledContext P (columnSum d P) p g)
    (hs : 0 < s) (hcenter : s + k ≤ (P - 1) / 2)
    (exited : CoupledLowExit P (columnSum d P) p g (s + k))
    (before : ∀ j, j < k → CoupledNineAt P (columnSum d P) p g (s + j)) :
    Actual349Ancestry (t - 4) P d ∧
    SameCoupledContext P (columnSum d P) p g ∧
    CoupledLowExit P (columnSum d P) p g (s + k) ∧
    (∀ j, j < k → CoupledNineAt P (columnSum d P) p g (s + j)) ∧
    ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
      step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
      SameIncomingDigits w d W P ∧
      Surviving349 (columnSum w W) W P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
      Output349Digits d P ∧
      SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
      GrowingCoupledLowExit W P (columnSum w W) (columnSum d P) p g (s + k) ∧
      ∀ j, j < k →
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g (s + j) := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.enrich_same_actual_first_exit t P d p g s k ancestry old hs hcenter exited before

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.retain_existing_actual_predecessor
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.enrich_same_actual_first_exit
end Direct196Nongrowth.TwoEntryGrowingCoupledNineContextFullAudit
