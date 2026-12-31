import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

/-!
SOURCE_ONLY_UNCOMPILED. Pointwise extraction from the existing Original7
ancestry field. Its already-selected predecessor is destructured once;
no previous_columns call, membership premise, age premise, or full
Original7 wrapper is added. All old actual fields remain in the result.
-/
namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

def ActualGrowingCoupledPredecessor
    (t P : Nat) (d p g : Nat → Nat) : Prop :=
  Actual349Ancestry (t - 4) P d ∧
  SameCoupledContext P (columnSum d P) p g ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g

theorem retain_existing_actual_predecessor
    (t P : Nat) (d p g : Nat → Nat)
    (ancestry : Actual349Ancestry (t - 4) P d)
    (old : SameCoupledContext P (columnSum d P) p g) :
    ActualGrowingCoupledPredecessor t P d p g := by
  have original := ancestry
  rcases ancestry with ⟨_hd, w, W, hw, stepw, map, surviving, membership, digits⟩
  have clock : t - 4 - 1 = t - 5 := by omega
  have sameCanonical : Canonical (orbit 196 (t - 5)) w W := by
    simpa only [clock] using hw
  have sameStep : step (orbit 196 (t - 5)) = orbit 196 (t - 4) := by
    simpa only [clock] using stepw
  have admissible : Admissible W (columnSum w W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 5)) w W sameCanonical
  have width : P = W + 1 := surviving.1
  have outgoing : carry (columnSum w W) W = 1 := surviving.2.2.1
  have coupled : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g :=
    ⟨width, admissible, outgoing, map.columns, old⟩
  exact ⟨original, old, w, W, sameCanonical, sameStep, map, surviving,
    membership, digits, coupled⟩

/-- Retain the old first-exit record verbatim and enrich it with the same
actual q. The center bound is already in selected_original_nine_run. -/
theorem enrich_same_actual_first_exit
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
  have retained := retain_existing_actual_predecessor t P d p g ancestry old
  rcases retained with
    ⟨_ancestry, _old, w, W, hw, stepw, map, surviving, membership, digits, coupled⟩
  have width := coupled.1
  have bound : s + k < W := by omega
  have joined := enrich_existing_first_exit W P (columnSum w W) (columnSum d P)
    p g s k coupled hs bound exited before
  exact ⟨ancestry, old, exited, before, w, W, hw, stepw, map, surviving,
    membership, digits, coupled, joined.1, joined.2⟩

#print axioms ActualGrowingCoupledPredecessor
#print axioms retain_existing_actual_predecessor
#print axioms enrich_same_actual_first_exit
end Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
