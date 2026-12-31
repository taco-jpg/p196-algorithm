import P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore

namespace Direct196Nongrowth.TwoEntryPostReturnCarryCoreFullAudit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore

set_option autoImplicit false
set_option Elab.async false

example (P : Nat) (g : Nat → Nat) (r : Nat) :
    NextReturnCell P g r ↔
      (let i := r + 1
        let R := nextColumns g P
        FirstReturnColumn P g r ∧ g i ≤ 18 ∧
        carry g i = 1 ∧ carry g (P - r) = 1 ∧
        carry g (P - i) ≤ 1 ∧ carry g (P - 1 - i) ≤ 1 ∧
        carry g (i + 1) = (g i + 1) / 10 ∧
        carry g (P - i) = (g i + carry g (P - 1 - i)) / 10 ∧
        R i + 10 * (carry g (i + 1) + 1) =
          g i + g r + 1 + carry g (P - i) ∧
        carry R i = (R r + carry R r) / 10 ∧
        carry R (P - r) = (R i + carry R (P - i)) / 10 ∧
        GuardedRColumn P g i) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    UpperNineAt P g i ↔
      (g i = 9 ∧ carry g i = 1 ∧ carry g (P - 1 - i) = 1) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    UpperNineExit P g i ↔
      (((10 ≤ g i ∧ g i ≤ 13) ∨ g i = 18) ∧
        carry g i = 1 ∧ carry g (i + 1) = 1 ∧
        carry g (P - i) = 1 ∧ carry g (P - 1 - i) ≤ 1 ∧
        nextColumns g P i = g i - 9 ∧ GuardedRColumn P g i) := Iff.rfl

example (P : Nat) (p : Nat → Nat) (r : Nat) :
    EighteenNinePFamily P p r ↔
      (let i := r + 1;
        (p r = 8 ∧ carry p r = 1 ∧ carry p (P - 1 - r) = 1 ∧
          carry p i = 0 ∧ carry p (P - 1 - i) = 1 ∧
          (p i = 9 ∨ p i = 14)) ∨
        (p r = 9 ∧ carry p r = 0 ∧ carry p (P - 1 - r) = 0 ∧
          carry p i = 0 ∧ carry p (P - 1 - i) = 1 ∧ p i = 4) ∨
        (p r = 18 ∧ carry p r = 1 ∧ carry p (P - 1 - r) = 1 ∧
          carry p i = 1 ∧ carry p (P - 1 - i) = 0 ∧ p i = 14)) := Iff.rfl

example (W P : Nat) (q h p g : Nat → Nat) (r : Nat) :
    AdjacentQJoin W P q h p g r ↔
      (let _scope := (P, p, g);
        GrowingAdjacentTransition W q h r ∧
        GrowingAdjacentTransition W q h (r + 1) ∧
        h r + 10 * (carry q (r + 1) + carry q (W - r + 1)) +
            q (r + 1) + carry q (r + 1) + carry q (W - 1 - r) =
          h (r + 1) + 10 * (carry q (r + 2) + carry q (W - r)) +
            q (r - 1) + carry q r + carry q (W - r)) := Iff.rfl

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    UpperCoupledAt W P q h p g i ↔
      (UpperNineAt P g i ∧ AllIncomingBalance W P q h p g i) := Iff.rfl

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    UpperCoupledExit W P q h p g i ↔
      (UpperNineExit P g i ∧ AllIncomingBalance W P q h p g i) := Iff.rfl

example
    (P : Nat) (g : Nat → Nat) (j r : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P)
    (first : FirstGReturn P g j r) (hn : r + 1 < P) :
    NextReturnCell P g r := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_return_cell P g j r hag hout guard first hn

example
    (P : Nat) (g : Nat → Nat) (r : Nat)
    (cell : NextReturnCell P g r) :
    NextReturnCell P g r ∧
    ((g (r + 1) ≤ 8 ∧ carry g (r + 2) = 0 ∧
        carry g (P - (r + 1)) = 0 ∧
        nextColumns g P (r + 1) = g r + g (r + 1) - 9 ∧
        ((10 ≤ g r + g (r + 1) ∧ g r + g (r + 1) ≤ 13) ∨
          g r + g (r + 1) = 18 ∨
          (19 ≤ g r + g (r + 1) ∧ g r + g (r + 1) ≤ 23))) ∨
      (g (r + 1) = 9 ∧ carry g (r + 2) = 1 ∧
        carry g (P - (r + 1)) = carry g (P - 1 - (r + 1)) ∧
        nextColumns g P (r + 1) = g r - 10 + carry g (P - 1 - (r + 1)) ∧
        (g r + carry g (P - 1 - (r + 1)) ≤ 14 ∨
          (g r = 18 ∧ carry g (P - 1 - (r + 1)) = 1))) ∨
      (10 ≤ g (r + 1) ∧ carry g (r + 2) = 1 ∧
        carry g (P - (r + 1)) = 1 ∧
        nextColumns g P (r + 1) = g r + g (r + 1) - 18 ∧
        ((20 ≤ g r + g (r + 1) ∧ g r + g (r + 1) ≤ 22) ∨
          g r + g (r + 1) = 27 ∨
          (28 ≤ g r + g (r + 1) ∧ g r + g (r + 1) ≤ 32)))) := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_return_alternatives P g r cell

example
    (P : Nat) (g : Nat → Nat) (r : Nat)
    (cell : NextReturnCell P g r)
    (high : 15 ≤ g r) (nine : g (r + 1) = 9) :
    g r = 18 ∧ UpperNineAt P g (r + 1) ∧ nextColumns g P (r + 1) = 9 := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_nine_after_high_return P g r cell high nine

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P)
    (hi : i + 1 < P) (band : UpperNineAt P g i) :
    UpperNineAt P g (i + 1) ∨ UpperNineExit P g (i + 1) := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.upper_nine_step P g i hag hout guard hi band

example
    (P : Nat) (g : Nat → Nat) (s n : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P)
    (hbound : s + n < P) (start : UpperNineAt P g s) :
    (∀ k, k ≤ n → UpperNineAt P g (s + k)) ∨
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ UpperNineExit P g (s + k) ∧
        ∀ j, j < k → UpperNineAt P g (s + j) := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.upper_nine_run_or_first_high P g s n hag hout guard hbound start

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (hag : Admissible P g) (hi : i < P)
    (band : UpperNineAt P g i) (center : i = P - 1 - i) :
    False := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.upper_nine_not_self_reflected P g i hag hi band center

example
    (W P : Nat) (q h p g : Nat → Nat) (r : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hr0 : 0 < r) (hn : r + 1 < W) :
    AdjacentQJoin W P q h p g r := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.adjacent_q_join W P q h p g r ctx hr0 hn

example
    (W P : Nat) (q h p g : Nat → Nat) (s n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hs : 0 < s) (hbound : s + n < W)
    (start : UpperNineAt P g s) :
    (∀ k, k ≤ n → UpperCoupledAt W P q h p g (s + k)) ∨
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ UpperCoupledExit W P q h p g (s + k) ∧
        ∀ j, j < k → UpperCoupledAt W P q h p g (s + j) := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_upper_nine_run W P q h p g s n ctx hs hbound start

example
    (W P : Nat) (q h p g : Nat → Nat) (r : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hn : r + 1 < P) (eighteen : g r = 18) (nine : g (r + 1) = 9) :
    EighteenNinePFamily P p r := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_eighteen_nine_p_family W P q h p g r ctx hn eighteen nine

example
    (W P : Nat) (q h p g : Nat → Nat) (j r : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (first : FirstGReturn P g j r) :
    FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
    (r = W ∨
      (r + 1 < P ∧ NextReturnCell P g r ∧
        (15 ≤ g r → g (r + 1) = 9 →
          g r = 18 ∧ UpperNineAt P g (r + 1) ∧
          nextColumns g P (r + 1) = 9 ∧ EighteenNinePFamily P p r) ∧
        ((r + 1 < W ∧ AdjacentQJoin W P q h p g r ∧
            AllIncomingBalance W P q h p g r ∧
            AllIncomingBalance W P q h p g (r + 1)) ∨
          (r + 1 = W ∧ h (r + 1) = h 0 ∧ p (r + 1) = p 0 ∧
            g (r + 1) = g 0 ∧ h (r + 1) + 10 * carry q 1 = q 0 + 1)))) := by
  exact Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_post_return W P q h p g j r ctx first

#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.NextReturnCell
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineAt
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineExit
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.EighteenNinePFamily
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.AdjacentQJoin
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperCoupledAt
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperCoupledExit
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_return_cell
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_return_alternatives
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_nine_after_high_return
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.upper_nine_step
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.upper_nine_run_or_first_high
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.upper_nine_not_self_reflected
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.adjacent_q_join
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_upper_nine_run
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_eighteen_nine_p_family
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_post_return
end Direct196Nongrowth.TwoEntryPostReturnCarryCoreFullAudit
