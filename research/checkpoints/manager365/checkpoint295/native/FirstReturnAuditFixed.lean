import P196.Direct196Nongrowth.TwoEntryFirstCarryReturnCore

namespace Direct196Nongrowth.TwoEntryFirstCarryReturnCoreFullAudit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore

set_option autoImplicit false
set_option Elab.async false

example (x l b : Nat) :
    GuardedAlphabet x l b ↔
      ((x ≤ 4 ∧ 2 * x + l + b ≤ 9) ∨
        (x = 9 ∧ 1 ≤ l + b) ∨
        (10 ≤ x ∧ x ≤ 14 ∧ 2 * (x - 10) + l + b ≤ 9)) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (j r : Nat) :
    FirstGReturn P g j r ↔
      (j < r ∧ r < P ∧ carry g r = 0 ∧ carry g (r + 1) = 1 ∧
        10 ≤ g r ∧ ∀ i, j ≤ i → i < r → carry g (i + 1) = 0) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    GuardedRColumn P g i ↔
      (let R := nextColumns g P;
        R i ≤ 18 ∧ carry R i ≤ 1 ∧ carry R (P - i) ≤ 1 ∧
        carry R (i + 1) ≤ 1 ∧ carry R (P + 1 - i) ≤ 1 ∧
        carry R (i + 1) = (R i + carry R i) / 10 ∧
        carry R (P + 1 - i) = (R i + carry R (P - i)) / 10 ∧
        LowGuard (R i) (carry R i) (carry R (P - i)) ∧
        GuardedAlphabet (R i) (carry R i) (carry R (P - i))) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    ZeroCarryCorridorCell P g i ↔
      (g i ≤ 9 ∧ g (i - 1) ≤ 9 ∧ carry g i = 0 ∧ carry g (i + 1) = 0 ∧
        carry g (P - i) ≤ 1 ∧ carry g (P - i + 1) ≤ 1 ∧
        carry g (P - 1 - i) ≤ 1 ∧
        carry g (P - i) = (g i + carry g (P - 1 - i)) / 10 ∧
        carry g (P - i + 1) = (g (i - 1) + carry g (P - i)) / 10 ∧
        nextColumns g P i + 10 * carry g (P - i + 1) =
          g i + g (i - 1) + carry g (P - i) ∧
        GuardedRColumn P g i) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (r : Nat) :
    FirstReturnColumn P g r ↔
      (let R := nextColumns g P;
        10 ≤ g r ∧ g r ≤ 18 ∧ g (r - 1) ≤ 9 ∧
        carry g r = 0 ∧ carry g (r + 1) = 1 ∧ carry g (P - r) = 1 ∧
        R r + 10 * (1 + carry g (P - r + 1)) = g r + g (r - 1) + 1 ∧
        GuardedRColumn P g r ∧
        ((g (r - 1) = 9 ∧ carry g (P - r + 1) = 1 ∧ g r ≤ 14 ∧
            R r = g r - 10 ∧
            2 * (g r - 10) + carry R r + carry R (P - r) ≤ 9) ∨
          (g (r - 1) ≤ 8 ∧ carry g (P - r + 1) = 0 ∧
            R r = g r + g (r - 1) - 9 ∧
            ((g r + g (r - 1) ≤ 13 ∧
                2 * (g r + g (r - 1) - 9) + carry R r + carry R (P - r) ≤ 9) ∨
             (g r + g (r - 1) = 18 ∧
                1 ≤ carry R r + carry R (P - r)) ∨
             (19 ≤ g r + g (r - 1) ∧ g r + g (r - 1) ≤ 23 ∧
                2 * (g r + g (r - 1) - 19) + carry R r + carry R (P - r) ≤ 9))))) := Iff.rfl

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    AllIncomingBalance W P q h p g i ↔
      (CoupledPortTransition P h p g i ∧ GrowingAdjacentTransition W q h i ∧
        g i + 20 * (carry h (i + 1) + carry h (P - i)) +
            10 * (carry p (i + 1) + carry p (P - i)) +
            40 * (carry q (i + 1) + carry q (W - i + 1)) =
          4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
            2 * (carry h i + carry h (P - 1 - i)) +
            carry p i + carry p (P - 1 - i)) := Iff.rfl

example
    (x l b : Nat) (hx : x ≤ 18) (guard : LowGuard x l b) :
    GuardedAlphabet x l b := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.guard_alphabet x l b hx guard

example
    (P : Nat) (g : Nat → Nat) (j : Nat)
    (hag : Admissible P g) (hout : carry g P = 1) (hj : j < P)
    (exited : NineLowExit P g j) :
    ∃ r, FirstGReturn P g j r := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.least_g_return P g j hag hout hj exited

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P) (hi : i < P + 1) :
    GuardedRColumn P g i := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.guarded_r_column P g i hag hout guard hi

example
    (P : Nat) (g : Nat → Nat) (j r i : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P)
    (first : FirstGReturn P g j r) (hji : j < i) (hir : i < r) :
    ZeroCarryCorridorCell P g i := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.zero_carry_corridor_cell P g j r i hag hout guard first hji hir

example
    (P : Nat) (g : Nat → Nat) (j r : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P)
    (first : FirstGReturn P g j r) :
    FirstReturnColumn P g r := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.first_return_column P g j r hag hout guard first

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (cell : ZeroCarryCorridorCell P g i)
    (previousNine : g (i - 1) = 9) (currentNine : g i = 9) :
    nextColumns g P i = 9 ∧ carry g i = 0 ∧ carry g (i + 1) = 0 ∧
    carry g (P - i + 1) = 1 ∧ carry g (P - i) = 1 ∧
    carry g (P - 1 - i) = 1 ∧
    carry (nextColumns g P) (i + 1) = carry (nextColumns g P) i ∧
    carry (nextColumns g P) (P + 1 - i) = carry (nextColumns g P) (P - i) ∧
    1 ≤ carry (nextColumns g P) i + carry (nextColumns g P) (P - i) := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.double_nine_corridor P g i cell previousNine currentNine

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W) :
    AllIncomingBalance W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.all_incoming_balance W P q h p g i ctx hi0 hi

example
    (W P : Nat) (q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
    ∃ r, FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
      (∀ i, j < i → i < r →
        ZeroCarryCorridorCell P g i ∧ AllIncomingBalance W P q h p g i) ∧
      ((r < W ∧ AllIncomingBalance W P q h p g r) ∨
        (r = W ∧ h r = h 0 ∧ p r = p 0 ∧ g r = g 0 ∧
          h r + 10 * carry q 1 = q 0 + 1)) := by
  exact Direct196Nongrowth.TwoEntryFirstCarryReturnCore.same_first_return W P q h p g j ctx hj exited

#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedAlphabet
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstGReturn
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.ZeroCarryCorridorCell
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstReturnColumn
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.AllIncomingBalance
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.guard_alphabet
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.least_g_return
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.guarded_r_column
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.zero_carry_corridor_cell
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.first_return_column
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.double_nine_corridor
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.all_incoming_balance
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.same_first_return
end Direct196Nongrowth.TwoEntryFirstCarryReturnCoreFullAudit
