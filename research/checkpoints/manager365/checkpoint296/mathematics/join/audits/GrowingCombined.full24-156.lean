import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineCoreFullAudit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) :
    SameGrowingCoupledContext W P q h p g ↔
      (P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧
  (∀ i, i < P → nextColumns q W i = h i) ∧
  SameCoupledContext P h p g) := Iff.rfl

example (W : Nat) (q h : Nat → Nat) (i : Nat) :
    GrowingAdjacentTransition W q h i ↔
      ((q i ≤ 18 ∧ q (i - 1) ≤ 18 ∧
    carry q (i - 1) ≤ 1 ∧ carry q i ≤ 1 ∧ carry q (i + 1) ≤ 1 ∧
    carry q (W - i + 1) ≤ 1 ∧ carry q (W - i) ≤ 1 ∧
    carry q (W - 1 - i) ≤ 1) ∧
  (carry q i = (q (i - 1) + carry q (i - 1)) / 10 ∧
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (W - i + 1) = (q (i - 1) + carry q (W - i)) / 10 ∧
    carry q (W - i) = (q i + carry q (W - 1 - i)) / 10) ∧
  h i + 10 * (carry q (i + 1) + carry q (W - i + 1)) =
    q i + q (i - 1) + carry q i + carry q (W - i)) := Iff.rfl

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    GrowingCoupledNineAt W P q h p g i ↔
      (CoupledNineAt P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) +
      40 * (carry q (i + 1) + carry q (W - i + 1)) =
    4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
      2 * (carry h i + carry h (P - 1 - i)) + 1) := Iff.rfl

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    GrowingCoupledLowExit W P q h p g i ↔
      (CoupledLowExit P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  ((carry h (i + 1) = carry h (P - i) ∧
      h i ≤ 16 ∧ p i ≤ 12 ∧
      g i + 40 * carry h (i + 1) + 20 * carry p (i + 1) +
          40 * (carry q (i + 1) + carry q (W - i + 1)) =
        4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
          2 * (carry h i + carry h (P - 1 - i)) +
          carry p i + carry p (P - 1 - i)) ∨
    (h i = 9 ∧ p i = 9 ∧ g i = 0 ∧
      carry h i + carry h (P - 1 - i) = 1 ∧
      carry p i = 1 ∧ carry p (P - 1 - i) = 1 ∧
      carry h (i + 1) ≠ carry h (P - i) ∧
      q i + q (i - 1) + carry q i + carry q (W - i) =
        9 + 10 * (carry q (i + 1) + carry q (W - i + 1)) ∧
      (q i + q (i - 1) + carry q i + carry q (W - i) = 9 ∨
       q i + q (i - 1) + carry q i + carry q (W - i) = 19 ∨
       q i + q (i - 1) + carry q i + carry q (W - i) = 29)))) := Iff.rfl

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W) :
    GrowingAdjacentTransition W q h i := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.same_growing_adjacent_transition W P q h p g i ctx hi0 hi

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W)
    (old : CoupledNineAt P h p g i) :
    GrowingCoupledNineAt W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_nine_at W P q h p g i ctx hi0 hi old

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W)
    (old : CoupledLowExit P h p g i) :
    GrowingCoupledLowExit W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_low_exit W P q h p g i ctx hi0 hi old

example
    (W P : Nat) (q h p g : Nat → Nat) (s k : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hs : 0 < s) (hbound : s + k < W)
    (exited : CoupledLowExit P h p g (s + k))
    (before : ∀ j, j < k → CoupledNineAt P h p g (s + j)) :
    GrowingCoupledLowExit W P q h p g (s + k) ∧
      ∀ j, j < k → GrowingCoupledNineAt W P q h p g (s + j) := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.enrich_existing_first_exit W P q h p g s k ctx hs hbound exited before

example
    (W P : Nat) (q h p g : Nat → Nat) (s n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hs : 0 < s) (hbound : s + n < W)
    (start : NineBandAt P g s) :
    (∀ k, k ≤ n → GrowingCoupledNineAt W P q h p g (s + k)) ∨
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ GrowingCoupledLowExit W P q h p g (s + k) ∧
        ∀ j, j < k → GrowingCoupledNineAt W P q h p g (s + j) := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_finite_run_or_exit W P q h p g s n ctx hs hbound start

example
    (W P : Nat) (q h p g : Nat → Nat) (s : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hs : 0 < s) (hleft : s ≤ (P - 1) / 2)
    (start : NineBandAt P g s) :
    ∃ k, 1 ≤ k ∧ s + k ≤ (P - 1) / 2 ∧
      GrowingCoupledLowExit W P q h p g (s + k) ∧
      ∀ j, j < k → GrowingCoupledNineAt W P q h p g (s + j) := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_first_low_exit_by_center W P q h p g s ctx hs hleft start

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingAdjacentTransition
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledLowExit
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.same_growing_adjacent_transition
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_nine_at
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_low_exit
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.enrich_existing_first_exit
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_finite_run_or_exit
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_first_low_exit_by_center
end Direct196Nongrowth.TwoEntryGrowingCoupledNineCoreFullAudit

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineFamilyFullAudit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryCoupledNineExitFamily
open Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily

set_option autoImplicit false
set_option Elab.async false

example (k : Nat) :
    alternatingQ k =
      (1 + 7 * (k % 2)) := rfl

example :
    Initial349Cell ↔
      ((12 + 0) / 10 = 1 ∧ (1 + 1) / 10 = 0 ∧
  (17 + 0) / 10 = 1 ∧ (1 + 1) / 10 = 0 ∧
  (12 + 0) / 10 = 1 ∧ (1 + 1) / 10 = 0 ∧
  (17 + 0) / 10 = 1 ∧ (1 + 0) / 10 = 0 ∧
  3 + 10 * 1 = 12 + 1 ∧
  4 + 10 * (0 + 1) = 1 + 12 + 1 + 0 ∧
  9 + 10 * (1 + 0) = 17 + 1 + 0 + 1 ∧
  9 + 10 * (0 + 1) = 1 + 17 + 1 + 0) := Iff.rfl

example :
    RegularDownstreamCell ↔
      ((9 + 0) / 10 = 0 ∧ (9 + 1) / 10 = 1 ∧
  9 + 10 * (0 + 1) = 2 * 9 + 0 + 1 ∧
  (9 + 0) / 10 = 0 ∧ (9 + 1) / 10 = 1 ∧
  9 + 10 * (0 + 1) = 2 * 9 + 0 + 1 ∧
  (9 + 1) / 10 = 1 ∧ (9 + 0) / 10 = 0 ∧
  9 + 10 * (1 + 0) = 9 + 9 + 1 + 0 ∧
  (9 + 0) / 10 = 0 ∧ (9 + 1) / 10 = 1 ∧ LowGuard 9 0 1) := Iff.rfl

example (a b l r : Nat) :
    RegularGrowingCell a b l r ↔
      (a ≤ 8 ∧ b ≤ 8 ∧ l ≤ 1 ∧ r ≤ 1 ∧
  (a + l) / 10 = 0 ∧ (b + 0) / 10 = 0 ∧
  (a + 0) / 10 = 0 ∧ (b + r) / 10 = 0 ∧
  9 + 10 * (0 + 0) = b + a + 0 + 0 ∧ RegularDownstreamCell) := Iff.rfl

example (x a b : Nat) :
    DownstreamExitCell x a b ↔
      ((15 + x / 4 + 0) / 10 = 1 ∧
  (15 + x / 4 + (x / 2) % 2) / 10 = 1 ∧
  (10 + x / 2) + 10 * (1 + 1) =
    2 * (15 + x / 4) + 0 + (x / 2) % 2 ∧
  (10 + x / 2 + 0) / 10 = 1 ∧
  (10 + x / 2 + x % 2) / 10 = 1 ∧
  x + 10 * (1 + 1) = 2 * (10 + x / 2) + 0 + x % 2 ∧
  (x + 1) / 10 = 0 ∧ (x + a) / 10 = 0 ∧
  (x + 10) + 10 * (0 + 0) = x + 9 + 1 + 0 ∧
  (x + 10 + 0) / 10 = 1 ∧ (x + 10 + b) / 10 = 1 ∧
  LowGuard (x + 10) 0 b) := Iff.rfl

example (x e r a b : Nat) :
    ThreeMapExitCell x e r a b ↔
      (7 + x / 4 + 9 * e ≤ 18 ∧ e ≤ 1 ∧ r ≤ 1 ∧
  (8 + 0) / 10 = 0 ∧
  (7 + x / 4 + 9 * e + 0) / 10 = e ∧
  (8 + e) / 10 = 0 ∧
  (7 + x / 4 + 9 * e + r) / 10 = e ∧
  (15 + x / 4) + 10 * (e + 0) =
    (7 + x / 4 + 9 * e) + 8 + 0 + e ∧
  DownstreamExitCell x a b) := Iff.rfl

example : Initial349Cell := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.initial_349_cell

example : RegularDownstreamCell := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.regular_downstream_cell

example
    (k l r : Nat) (hl : l ≤ 1) (hr : r ≤ 1) :
    RegularGrowingCell (alternatingQ k) (alternatingQ (k + 1)) l r := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.regular_growing_cell k l r hl hr

example
    (x e r a b : Nat)
    (hx : x ≤ 4) (he : e ≤ 1) (hr : r ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    ThreeMapExitCell x e r a b := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.three_map_exit_cell x e r a b hx he hr ha hb

example
    (n x e r a b : Nat)
    (hx : x ≤ 4) (he : e ≤ 1) (hr : r ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    Initial349Cell ∧ alternatingQ (2 * n + 1) = 8 ∧
      (∀ k, k ≤ 2 * n →
        RegularGrowingCell (alternatingQ k) (alternatingQ (k + 1))
          (if k = 0 then 1 else 0) (if k = 2 * n then e else 0)) ∧
      ThreeMapExitCell x e r a b := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.arbitrarily_long_local_run n x e r a b hx he hr ha hb

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.alternatingQ
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.Initial349Cell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.RegularDownstreamCell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.RegularGrowingCell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.DownstreamExitCell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.ThreeMapExitCell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.initial_349_cell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.regular_downstream_cell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.regular_growing_cell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.three_map_exit_cell
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineFamily.arbitrarily_long_local_run
end Direct196Nongrowth.TwoEntryGrowingCoupledNineFamilyFullAudit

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
