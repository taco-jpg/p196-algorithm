import P196.Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
import P196.Direct196Nongrowth.TwoEntryActualAncestralReturnBalance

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

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryActualAncestralReturnBalance

example (tau W : Nat) (w v u rho a : Nat → Nat) (L : Nat) :
    Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.SameAncestralWords tau W w v u rho a L ↔
    (6 ≤ W ∧ 5 ≤ L ∧ 100 ≤ tau - 4 ∧ L + 1 = W ∧
  Canonical (orbit 196 tau) w W ∧
  Canonical (orbit 196 (tau - 1)) v W ∧
  step (orbit 196 (tau - 1)) = orbit 196 tau ∧
  SameIncomingDigits v w W W ∧
  SixZeroEighteenPorts (columnSum v W) W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v W) 3) ∧
  TwelveOneSeventeenDigits w W ∧
  Canonical (orbit 196 (tau - 2)) u W ∧
  step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
  SameIncomingDigits u v W W ∧
  ThreeZeroNinePorts (columnSum u W) W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u W) 3) ∧
  SixZeroEighteenDigits v W ∧
  columnSum v W 3 = 10 ∧ carry (columnSum v W) 4 = 1 ∧
  carry (columnSum v W) (W - 4) = 0 ∧
  columnSum v W 4 = 8 ∧ carry (columnSum v W) 5 = 0 ∧
  carry (columnSum v W) (W - 5) = 0 ∧
  columnSum u W 3 = 5 ∧ carry (columnSum u W) 4 = 0 ∧
  carry (columnSum u W) (W - 4) = 0 ∧
  columnSum u W 4 = 4 ∧ carry (columnSum u W) 5 = 0 ∧
  carry (columnSum u W) (W - 5) = 0 ∧
  Canonical (orbit 196 (tau - 3)) rho W ∧
  step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
  SameIncomingDigits rho u W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum rho W) 3) ∧
  Canonical (orbit 196 (tau - 4)) a L ∧
  step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) ∧
  SameIncomingDigits a rho L W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
  carry (columnSum rho W) W = 0 ∧ carry (columnSum a L) L = 1 ∧
  Forced11922Ports W (columnSum rho W) ∧
  Growing1018Ports L (columnSum a L)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.SameAncestralWords

example (W : Nat) (rho u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.AncestralCutStart W rho u v ↔
    (WeightedCut rho u v 3 = 5 ∧
  WeightedCut rho u v 4 = 1 ∧
  WeightedCut rho u v 5 = 0 ∧
  WeightedCut rho u v (W - 3) = 1 ∧
  WeightedCut rho u v (W - 4) = 0 ∧
  WeightedCut rho u v (W - 5) = 0) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.AncestralCutStart

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.ActualAncestralReturns t P d p g ↔
    (ActualThirdBranchHistory t P d p g ∧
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
    (columnSum w W 3 = 1 →
      Actual12117117Ancestry (t - 5) W w ∧
      ∃ v u rho a L,
        SameAncestralWords (t - 5) W w v u rho a L ∧
        ThreeNongrowingHistory W
          (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) ∧
        AncestralCutStart W (columnSum rho W) (columnSum u W) (columnSum v W) ∧
        AncestralIn W P (columnSum rho W) (columnSum u W) (columnSum v W)
          (columnSum w W) (columnSum d P) p 4 = 31 ∧
        AncestralOut W P (columnSum rho W) (columnSum u W) (columnSum v W)
          (columnSum w W) (columnSum d P) p 4 = 15 ∧
        ∃ k r, 1 ≤ k ∧ 5 ≤ 3 + k ∧ 3 + k ≤ (P - 1) / 2 ∧
          GrowingCoupledLowExit W P (columnSum w W) (columnSum d P) p g (3 + k) ∧
          (∀ i, i < k →
            GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g (3 + i)) ∧
          AncestralReturnData W P
            (columnSum rho W) (columnSum u W) (columnSum v W)
            (columnSum w W) (columnSum d P) p g (3 + k) r)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.ActualAncestralReturns

example
    (tau W : Nat) (w : Nat → Nat)
    (history : Actual12117117Ancestry tau W w) :
    Actual12117117Ancestry tau W w ∧
    ∃ v u rho a L,
      SameAncestralWords tau W w v u rho a L ∧
      ThreeNongrowingHistory W
        (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) ∧
      AncestralCutStart W (columnSum rho W) (columnSum u W) (columnSum v W) :=
  Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retained_actual_ancestral_words tau W w history
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retained_actual_ancestral_words

example
    (t P : Nat) (d p g : Nat → Nat)
    (old : ActualThirdBranchHistory t P d p g) :
    ActualAncestralReturns t P d p g :=
  Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retain_existing_true_ancestry_returns t P d p g old
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retain_existing_true_ancestry_returns

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualAncestralReturns t P d p g :=
  Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.same_actual_ancestry_to_return t P d p g ht old fourth start
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.same_actual_ancestry_to_return
