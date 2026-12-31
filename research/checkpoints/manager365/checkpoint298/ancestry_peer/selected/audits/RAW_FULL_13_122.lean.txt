import P196.Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
set_option autoImplicit false
set_option Elab.async false

example (a u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.WeightedCut a u v i =
    (4 * carry a i + 2 * carry u i + carry v i) := rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.WeightedCut

example (W : Nat) (a u v q : Nat → Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ThreeNongrowingHistory W a u v q ↔
    (Admissible W a ∧ Admissible W u ∧ Admissible W v ∧ Admissible W q ∧
  carry a W = 0 ∧ carry u W = 0 ∧ carry v W = 0 ∧
  (∀ i, i < W → nextColumns a W i = u i) ∧
  (∀ i, i < W → nextColumns u W i = v i) ∧
  (∀ i, i < W → nextColumns v W i = q i)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ThreeNongrowingHistory

example (W : Nat) (a u v q : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.UpstreamColumnBalance W a u v q i ↔
    (q i + 10 * (WeightedCut a u v (i + 1) + WeightedCut a u v (W - i)) =
    8 * a i + WeightedCut a u v i + WeightedCut a u v (W - 1 - i)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.UpstreamColumnBalance

example (W P : Nat) (a u v q h p : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralIn W P a u v q h p i =
    (4 * (WeightedCut a u v i + WeightedCut a u v (W - 1 - i) +
    WeightedCut a u v (i - 1) + WeightedCut a u v (W - i)) +
  4 * (carry q i + carry q (W - i)) +
  2 * (carry h i + carry h (P - 1 - i)) +
  carry p i + carry p (P - 1 - i)) := rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralIn

example (W P : Nat) (a u v q h p : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralOut W P a u v q h p i =
    (4 * (WeightedCut a u v (i + 1) + WeightedCut a u v (W - i) +
    WeightedCut a u v i + WeightedCut a u v (W - i + 1)) +
  4 * (carry q (i + 1) + carry q (W - i + 1)) +
  2 * (carry h (i + 1) + carry h (P - i)) +
  carry p (i + 1) + carry p (P - i)) := rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralOut

example (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralColumnBalance W P a u v q h p g i ↔
    (UpstreamColumnBalance W a u v q i ∧
  UpstreamColumnBalance W a u v q (i - 1) ∧
  AllIncomingBalance W P q h p g i ∧
  AncestralIn W P a u v q h p i ≤ 126 ∧
  AncestralOut W P a u v q h p i ≤ 126 ∧
  g i + 10 * AncestralOut W P a u v q h p i =
    32 * (a i + a (i - 1)) + AncestralIn W P a u v q h p i) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralColumnBalance

example (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AdjacentAncestralBalance W P a u v q h p g i ↔
    (AncestralColumnBalance W P a u v q h p g i ∧
  AncestralColumnBalance W P a u v q h p g (i + 1) ∧
  32 * a (i + 1) + AncestralIn W P a u v q h p (i + 1) +
      10 * AncestralOut W P a u v q h p i + g i =
    32 * a (i - 1) + AncestralIn W P a u v q h p i +
      10 * AncestralOut W P a u v q h p (i + 1) + g (i + 1)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AdjacentAncestralBalance

example (W P : Nat) (a u v q h p g : Nat → Nat) (j r : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralReturnData W P a u v q h p g j r ↔
    (FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
  (∀ i, j < i → i < r →
    ZeroCarryCorridorCell P g i ∧ AllIncomingBalance W P q h p g i) ∧
  ((r < W ∧ AllIncomingBalance W P q h p g r) ∨
    (r = W ∧ h r = h 0 ∧ p r = p 0 ∧ g r = g 0 ∧
      h r + 10 * carry q 1 = q 0 + 1)) ∧
  (FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
    (r = W ∨
      (r + 1 < P ∧ NextReturnCell P g r ∧
        (15 ≤ g r → g (r + 1) = 9 →
          g r = 18 ∧ UpperNineAt P g (r + 1) ∧
          nextColumns g P (r + 1) = 9 ∧ EighteenNinePFamily P p r) ∧
        ((r + 1 < W ∧ AdjacentQJoin W P q h p g r ∧
            AllIncomingBalance W P q h p g r ∧
            AllIncomingBalance W P q h p g (r + 1)) ∨
          (r + 1 = W ∧ h (r + 1) = h 0 ∧ p (r + 1) = p 0 ∧
            g (r + 1) = g 0 ∧
            h (r + 1) + 10 * carry q 1 = q 0 + 1))))) ∧
  ThreeNongrowingHistory W a u v q ∧
  (∀ i, i ≤ W → WeightedCut a u v i ≤ 7) ∧
  (∀ i, i < W → UpstreamColumnBalance W a u v q i) ∧
  (∀ i, 0 < i → i < W → AncestralColumnBalance W P a u v q h p g i) ∧
  (∀ i, 0 < i → i + 1 < W → AdjacentAncestralBalance W P a u v q h p g i) ∧
  (r + 1 < W → 15 ≤ g r → g (r + 1) = 9 →
    g r = 18 ∧
    32 * a (r + 1) + AncestralIn W P a u v q h p (r + 1) +
        10 * AncestralOut W P a u v q h p r + 9 =
      32 * a (r - 1) + AncestralIn W P a u v q h p r +
        10 * AncestralOut W P a u v q h p (r + 1))) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralReturnData

example
    (W : Nat) (a u v q : Nat → Nat) (i : Nat)
    (history : ThreeNongrowingHistory W a u v q) (hi : i ≤ W) :
    WeightedCut a u v i ≤ 7 :=
  Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.weighted_cut_bound W a u v q i history hi
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.weighted_cut_bound

example
    (W : Nat) (a u v q : Nat → Nat) (i : Nat)
    (history : ThreeNongrowingHistory W a u v q) (hi : i < W) :
    UpstreamColumnBalance W a u v q i :=
  Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.upstream_column_balance W a u v q i history hi
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.upstream_column_balance

example
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hi0 : 0 < i) (hi : i < W) :
    AncestralColumnBalance W P a u v q h p g i :=
  Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ancestral_column_balance W P a u v q h p g i ctx history hi0 hi
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ancestral_column_balance

example
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hi0 : 0 < i) (hi : i + 1 < W) :
    AdjacentAncestralBalance W P a u v q h p g i :=
  Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.adjacent_ancestral_balance W P a u v q h p g i ctx history hi0 hi
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.adjacent_ancestral_balance

example
    (W P : Nat) (a u v q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
      ∃ r, AncestralReturnData W P a u v q h p g j r :=
  Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.same_ancestral_return W P a u v q h p g j ctx history hj exited
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.same_ancestral_return
