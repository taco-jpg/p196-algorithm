import P196.Direct196Nongrowth.TwoEntryActualAncestralReturnBalance

open Lychrel196
open DecimalDigits
open FoldedDecimal
open SevenColumnProjection
open Direct196Nongrowth
open Direct196History100
open Agent124.CodeCert
open Agent124.FwdW3
open Agent124.Forward
open NormalizationBridge
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryGrowingThirdCover
open Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
open Direct196Nongrowth.TwoEntryActualOneNextContraction
open OverflowCarryNormalization
open CarryHistory
open SevenColumn.Certificate
open Agent124.PrefixK
open Agent124.PrefixR
open Agent124.LeadOne
open Agent124.PrefixL
open SevenColumnKernel.PalindromeBridge
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualAncestralReturnBalance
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

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl
#print axioms DecimalDigits.Canonical

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := rfl
#print axioms DecimalDigits.columnSum

example (q : Nat → Nat) :
    DecimalDigits.carry q = (fun | 0 => 0 | i + 1 => (q i + carry q i) / 10) := by
  funext i
  cases i <;> rfl
#print axioms DecimalDigits.carry

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  DecimalDigits.carry_bounded q L hq
#print axioms DecimalDigits.carry_bounded

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := Iff.rfl
#print axioms FoldedDecimal.Admissible

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := rfl
#print axioms FoldedDecimal.nextColumns

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) :=
  FoldedDecimal.next_column_no_overflow q L i hi hs hc
#print axioms FoldedDecimal.next_column_no_overflow

example (n : Nat) :
    Lychrel196.step n =
    (n + reverse10 n) := rfl
#print axioms Lychrel196.step

example (n : Nat) :
    Lychrel196.orbit n = (fun | 0 => n | k + 1 => step (orbit n k)) := by
  funext k
  cases k <;> rfl
#print axioms Lychrel196.orbit

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) :
    Admissible L (columnSum d L) :=
  NormalizationBridge.canonical_admissible n d L hc
#print axioms NormalizationBridge.canonical_admissible

example (t : CodeTree) (w : List Nat) :
    Agent124.Forward.Mem t w ↔
    ((lookupC t (wordCode w)).isSome = true) := Iff.rfl
#print axioms Agent124.Forward.Mem

example :
    Agent124.FwdW3.fset =
    ((.node 10527 0 (.node 9080 0 (.node 8365 0 (.node 7754 0 leaf0000 leaf0001) (.node 8656 0 leaf0002 leaf0003)) (.node 9948 0 (.node 9488 0 leaf0004 leaf0005) (.node 10230 0 leaf0006 leaf0007))) (.node 12190 0 (.node 11399 0 (.node 10854 0 leaf0008 leaf0009) (.node 11739 0 leaf0010 leaf0011)) (.node 13121 0 (.node 12843 0 leaf0012 leaf0013) (.node 13416 0 leaf0014 leaf0015))))) := rfl
#print axioms Agent124.FwdW3.fset

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k =
    (segment q 0 k) := rfl
#print axioms SevenColumnProjection.wordPrefix

example (w z : Nat → Nat) (K R : Nat) :
    Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R ↔
    (nextWidth (columnSum w K) K = R ∧
      (∀ i, i < R → nextColumns (columnSum w K) K i = columnSum z R i) ∧
      (∀ i, i ≤ K → carry (columnSum w K) i ≤ 1) ∧
      ((carry (columnSum w K) K = 0 ∧ R = K ∧
          ∀ i, i < K → output (columnSum w K) i = z i) ∨
        (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
          ∀ i, i < K + 1 → extended (columnSum w K) K i = z i))) := by
  constructor
  · intro h
    exact ⟨h.width, h.columns, h.carry_bounds, h.digits⟩
  · rintro ⟨hw, hc, hb, hd⟩
    exact ⟨hw, hc, hb, hd⟩
#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349 q K H ↔
    (H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits d H ↔
    (d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
  d (H - 1) = 1 ∧ d (H - 2) = 2 ∧ d (H - 3) = 2) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 6 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 1 ∧
  q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 1) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 0 ∧
  q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits d H ↔
    (d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
  d (H - 1) = 6 ∧ d (H - 2) = 1 ∧ d (H - 3) = 9) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits d H ↔
    (d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
  d (H - 1) = 3 ∧ d (H - 2) = 0 ∧ d (H - 3) = 9) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  wordPrefix (columnSum d H) 3 = [12,1,17] ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    SixZeroEighteenPorts (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ v J, Canonical (orbit 196 (tau - 2)) v J ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits v w J K ∧
      ThreeZeroNinePorts (columnSum v J) J K ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v J) 3) ∧
      SixZeroEighteenDigits w K) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry tau H d ↔
    (Actual12117Ancestry tau H d ∧
  columnSum d H 3 = 1 ∧ columnSum d H 4 = 17 ∧
  ∃ v V, Canonical (orbit 196 (tau - 1)) v V ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits v d V H ∧
    SixZeroEighteenPorts (columnSum v V) V H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ u U, Canonical (orbit 196 (tau - 2)) u U ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      H = V ∧ V = U ∧ 6 ≤ U ∧
      columnSum v V 3 = 10 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 0 ∧
      columnSum v V 4 = 8 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V - 5) = 0 ∧
      columnSum u U 3 = 5 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      columnSum u U 4 = 4 ∧ carry (columnSum u U) 5 = 0 ∧
      carry (columnSum u U) (U - 5) = 0 ∧
      ∃ r M, Canonical (orbit 196 (tau - 3)) r M ∧
        step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
        SameIncomingDigits r u M U ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum r M) 3) ∧
        ∃ a L, Canonical (orbit 196 (tau - 4)) a L ∧
          step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) ∧
          SameIncomingDigits a r L M ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          100 ≤ tau - 4 ∧ 5 ≤ L ∧
          carry (columnSum r M) M = 0 ∧ M = U ∧
          carry (columnSum a L) L = 1 ∧ L + 1 = M ∧
          Forced11922Ports M (columnSum r M) ∧
          Growing1018Ports L (columnSum a L)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor t P d p g ↔
    (Actual349Ancestry (t - 4) P d ∧
  SameCoupledContext P (columnSum d P) p g ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData H P h p g ↔
    (Next349GuardPorts H P h p g ∧
  Third349CarryCases H P h p g ∧
  5 ≤ H ∧
  carry h 4 = h 3 / 10 ∧
  carry p 4 = p 3 / 10 ∧
  carry g 4 = (g 3 + 1) / 10 ∧
  carry (nextColumns g P) 4 = nextColumns g P 3 / 10 ∧
  p 4 + 10 * (carry h 5 + carry h (H - 4)) =
    2 * h 4 + carry h 4 + carry h (H - 5) ∧
  g 4 + 10 * (carry p 5 + carry p (P - 4)) =
    2 * p 4 + carry p 4 + carry p (P - 5) ∧
  nextColumns g P 4 + 10 * (carry g 5 + carry g (P - 3)) =
    g 4 + g 3 + carry g 4 + carry g (P - 4) ∧
  carry h (H - 4) = (h 4 + carry h (H - 5)) / 10 ∧
  carry p (P - 4) = (p 4 + carry p (P - 5)) / 10 ∧
  carry g (P - 4) = (g 4 + carry g (P - 5)) / 10 ∧
  carry (nextColumns g P) (P - 3) =
    (nextColumns g P 4 + carry (nextColumns g P) (P - 4)) / 10 ∧
  LowGuard (nextColumns g P 4) (carry (nextColumns g P) 4)
    (carry (nextColumns g P) (P - 4)) ∧
  FourthGuardCases P g) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData

example (M : Nat) (r : Nat → Nat) :
    Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Forced11922Ports M r ↔
    (r 0 = 1 ∧ r 1 = 10 ∧ r 2 = 9 ∧ r 3 = 2 ∧ r 4 = 2 ∧
  carry r 1 = 0 ∧ carry r 2 = 1 ∧ carry r 3 = 1 ∧
  carry r 4 = 0 ∧ carry r 5 = 0 ∧
  carry r (M - 1) = 1 ∧ carry r (M - 2) = 0 ∧
  carry r (M - 3) = 0 ∧ carry r (M - 4) = 0 ∧ carry r (M - 5) = 0) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Forced11922Ports

example (L : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Growing1018Ports L a ↔
    (a 0 = 10 ∧ a 1 = 18 ∧
  carry a 1 = 1 ∧ carry a 2 = 1 ∧ carry a (L - 1) = 1 ∧
  ((a 2 = 0 ∧ carry a 3 = 0 ∧ carry a (L - 2) = 0 ∧
      ((a 3 = 2 ∧ carry a 4 = 0 ∧ carry a (L - 3) = 0 ∧
          a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
       (a 3 = 11 ∧ carry a 4 = 1 ∧ carry a (L - 3) = 1 ∧
          ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
           (a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
             carry a (L - 5) = 1))))) ∨
    (a 2 = 9 ∧ carry a 3 = 1 ∧ carry a (L - 2) = 1 ∧
      carry a (L - 3) = 1 ∧ a 3 = 11 ∧ carry a 4 = 1 ∧
      ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
       (a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
         carry a (L - 5) = 1))))) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Growing1018Ports

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualThirdBranchHistory.ActualThirdBranchHistory t P d p g ↔
    (ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.ActualThirdBranchHistory

example (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualThirdBranchHistory t P d p g :=
  Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history t P d p g ht old fourth start
#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt P g i ↔
    (g i = 9 ∧ nextColumns g P i = 9 ∧
  carry g (i + 1) = 1 ∧ carry g (P - 1 - i) = 0 ∧
  carry (nextColumns g P) (i + 1) = 0 ∧
  carry (nextColumns g P) (P - i) = 1) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt

example (P : Nat) (g : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryUniformNineBandCore.NineLowExit P g j ↔
    (g j ≤ 4 ∧ nextColumns g P j = g j + 10 ∧
  carry g j = 1 ∧ carry g (j + 1) = 0 ∧
  carry g (P - j) = 0 ∧
  carry (nextColumns g P) j = 0 ∧
  carry (nextColumns g P) (j + 1) = 1 ∧
  carry (nextColumns g P) (P + 1 - j) = 1 ∧
  carry g (P - 1 - j) ≤ 1 ∧
  carry (nextColumns g P) (P - j) ≤ 1 ∧
  LowGuard (nextColumns g P j) (carry (nextColumns g P) j)
    (carry (nextColumns g P) (P - j))) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.NineLowExit

example (P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext P h p g ↔
    (Admissible P h ∧ Admissible P p ∧ Admissible P g ∧
  carry h P = 0 ∧ carry p P = 0 ∧ carry g P = 1 ∧
  (∀ i, i < P → nextColumns h P i = p i) ∧
  (∀ i, i < P → nextColumns p P i = g i) ∧
  Direct196History100.SourceGuard g P) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext

example (P : Nat) (h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledPortTransition P h p g i ↔
    (carry h i ≤ 1 ∧ carry h (P - 1 - i) ≤ 1 ∧
  carry p i ≤ 1 ∧ carry p (P - 1 - i) ≤ 1 ∧
  carry h (i + 1) = (h i + carry h i) / 10 ∧
  carry h (P - i) = (h i + carry h (P - 1 - i)) / 10 ∧
  carry p (i + 1) = (p i + carry p i) / 10 ∧
  carry p (P - i) = (p i + carry p (P - 1 - i)) / 10 ∧
  p i + 10 * (carry h (i + 1) + carry h (P - i)) =
    2 * h i + carry h i + carry h (P - 1 - i) ∧
  g i + 10 * (carry p (i + 1) + carry p (P - i)) =
    2 * p i + carry p i + carry p (P - 1 - i)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledPortTransition

example (P : Nat) (h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledNineAt P h p g i ↔
    (NineBandAt P g i ∧ CoupledPortTransition P h p g i ∧
  carry p i + carry p (P - 1 - i) = 1 ∧
  (p i = 4 ∨ p i = 9 ∨ p i = 14) ∧
  p i = 4 + 5 * (carry p (i + 1) + carry p (P - i)) ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) =
    4 * h i + 2 * (carry h i + carry h (P - 1 - i)) + 1) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledNineAt

example (P : Nat) (h p g : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledLowExit P h p g j ↔
    (NineLowExit P g j ∧ CoupledPortTransition P h p g j ∧
  carry p (j + 1) = carry p (P - j) ∧
  (carry h (j + 1) = carry h (P - j) ∨
    (h j = 9 ∧ p j = 9 ∧ g j = 0 ∧
      carry h j + carry h (P - 1 - j) = 1 ∧
      carry p j = 1 ∧ carry p (P - 1 - j) = 1 ∧
      carry h (j + 1) ≠ carry h (P - j)))) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledLowExit

example (W P : Nat) (q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext W P q h p g ↔
    (P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧
  (∀ i, i < P → nextColumns q W i = h i) ∧
  SameCoupledContext P h p g) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext

example (W : Nat) (q h : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingAdjacentTransition W q h i ↔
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
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingAdjacentTransition

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt W P q h p g i ↔
    (CoupledNineAt P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) +
      40 * (carry q (i + 1) + carry q (W - i + 1)) =
    4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
      2 * (carry h i + carry h (P - 1 - i)) + 1) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledLowExit W P q h p g i ↔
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
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledLowExit

example (W P : Nat) (q h p g : Nat → Nat) (s : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hs : 0 < s) (hleft : s ≤ (P - 1) / 2)
    (start : NineBandAt P g s) :
    ∃ k, 1 ≤ k ∧ s + k ≤ (P - 1) / 2 ∧
      GrowingCoupledLowExit W P q h p g (s + k) ∧
      ∀ j, j < k → GrowingCoupledNineAt W P q h p g (s + j) :=
  Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_first_low_exit_by_center W P q h p g s ctx hs hleft start
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_first_low_exit_by_center

example (x l b : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedAlphabet x l b ↔
    ((x ≤ 4 ∧ 2 * x + l + b ≤ 9) ∨
  (x = 9 ∧ 1 ≤ l + b) ∨
  (10 ≤ x ∧ x ≤ 14 ∧ 2 * (x - 10) + l + b ≤ 9)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedAlphabet

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn P g i ↔
    (let R := nextColumns g P
  R i ≤ 18 ∧ carry R i ≤ 1 ∧ carry R (P - i) ≤ 1 ∧
  carry R (i + 1) ≤ 1 ∧ carry R (P + 1 - i) ≤ 1 ∧
  carry R (i + 1) = (R i + carry R i) / 10 ∧
  carry R (P + 1 - i) = (R i + carry R (P - i)) / 10 ∧
  LowGuard (R i) (carry R i) (carry R (P - i)) ∧
  GuardedAlphabet (R i) (carry R i) (carry R (P - i))) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn

example (P : Nat) (g : Nat → Nat) (j r : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstGReturn P g j r ↔
    (j < r ∧ r < P ∧ carry g r = 0 ∧ carry g (r + 1) = 1 ∧
  10 ≤ g r ∧ ∀ i, j ≤ i → i < r → carry g (i + 1) = 0) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstGReturn

example (P : Nat) (g : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstReturnColumn P g r ↔
    (let R := nextColumns g P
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
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstReturnColumn

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.ZeroCarryCorridorCell P g i ↔
    (g i ≤ 9 ∧ g (i - 1) ≤ 9 ∧ carry g i = 0 ∧ carry g (i + 1) = 0 ∧
  carry g (P - i) ≤ 1 ∧ carry g (P - i + 1) ≤ 1 ∧
  carry g (P - 1 - i) ≤ 1 ∧
  carry g (P - i) = (g i + carry g (P - 1 - i)) / 10 ∧
  carry g (P - i + 1) = (g (i - 1) + carry g (P - i)) / 10 ∧
  nextColumns g P i + 10 * carry g (P - i + 1) =
    g i + g (i - 1) + carry g (P - i) ∧
  GuardedRColumn P g i) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.ZeroCarryCorridorCell

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.AllIncomingBalance W P q h p g i ↔
    (CoupledPortTransition P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  g i + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) +
      40 * (carry q (i + 1) + carry q (W - i + 1)) =
    4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
      2 * (carry h i + carry h (P - 1 - i)) +
      carry p i + carry p (P - 1 - i)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.AllIncomingBalance

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W) :
    AllIncomingBalance W P q h p g i :=
  Direct196Nongrowth.TwoEntryFirstCarryReturnCore.all_incoming_balance W P q h p g i ctx hi0 hi
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.all_incoming_balance

example (W P : Nat) (q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
    ∃ r, FirstGReturn P g j r ∧ FirstReturnColumn P g r ∧
      (∀ i, j < i → i < r →
        ZeroCarryCorridorCell P g i ∧ AllIncomingBalance W P q h p g i) ∧
      ((r < W ∧ AllIncomingBalance W P q h p g r) ∨
        (r = W ∧ h r = h 0 ∧ p r = p 0 ∧ g r = g 0 ∧
          h r + 10 * carry q 1 = q 0 + 1)) :=
  Direct196Nongrowth.TwoEntryFirstCarryReturnCore.same_first_return W P q h p g j ctx hj exited
#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.same_first_return

example (P : Nat) (g : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.NextReturnCell P g r ↔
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
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.NextReturnCell

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineAt P g i ↔
    (g i = 9 ∧ carry g i = 1 ∧ carry g (P - 1 - i) = 1) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineAt

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineExit P g i ↔
    (((10 ≤ g i ∧ g i ≤ 13) ∨ g i = 18) ∧
  carry g i = 1 ∧ carry g (i + 1) = 1 ∧
  carry g (P - i) = 1 ∧ carry g (P - 1 - i) ≤ 1 ∧
  nextColumns g P i = g i - 9 ∧ GuardedRColumn P g i) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineExit

example (P : Nat) (p : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.EighteenNinePFamily P p r ↔
    (let i := r + 1
  (p r = 8 ∧ carry p r = 1 ∧ carry p (P - 1 - r) = 1 ∧
    carry p i = 0 ∧ carry p (P - 1 - i) = 1 ∧
    (p i = 9 ∨ p i = 14)) ∨
  (p r = 9 ∧ carry p r = 0 ∧ carry p (P - 1 - r) = 0 ∧
    carry p i = 0 ∧ carry p (P - 1 - i) = 1 ∧ p i = 4) ∨
  (p r = 18 ∧ carry p r = 1 ∧ carry p (P - 1 - r) = 1 ∧
    carry p i = 1 ∧ carry p (P - 1 - i) = 0 ∧ p i = 14)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.EighteenNinePFamily

example (W P : Nat) (q h p g : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.AdjacentQJoin W P q h p g r ↔
    (let _scope := (P, p, g)
  GrowingAdjacentTransition W q h r ∧
  GrowingAdjacentTransition W q h (r + 1) ∧
  h r + 10 * (carry q (r + 1) + carry q (W - r + 1)) +
      q (r + 1) + carry q (r + 1) + carry q (W - 1 - r) =
    h (r + 1) + 10 * (carry q (r + 2) + carry q (W - r)) +
      q (r - 1) + carry q r + carry q (W - r)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.AdjacentQJoin

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperCoupledAt W P q h p g i ↔
    (UpperNineAt P g i ∧ AllIncomingBalance W P q h p g i) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperCoupledAt

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperCoupledExit W P q h p g i ↔
    (UpperNineExit P g i ∧ AllIncomingBalance W P q h p g i) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperCoupledExit

example (P : Nat) (g : Nat → Nat) (j r : Nat)
    (hag : Admissible P g) (hout : carry g P = 1)
    (guard : Direct196History100.SourceGuard g P)
    (first : FirstGReturn P g j r) (hn : r + 1 < P) :
    NextReturnCell P g r :=
  Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_return_cell P g j r hag hout guard first hn
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_return_cell

example (P : Nat) (g : Nat → Nat) (r : Nat)
    (cell : NextReturnCell P g r)
    (high : 15 ≤ g r) (nine : g (r + 1) = 9) :
    g r = 18 ∧ UpperNineAt P g (r + 1) ∧ nextColumns g P (r + 1) = 9 :=
  Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_nine_after_high_return P g r cell high nine
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.next_nine_after_high_return

example (W P : Nat) (q h p g : Nat → Nat) (j r : Nat)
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
            g (r + 1) = g 0 ∧ h (r + 1) + 10 * carry q 1 = q 0 + 1)))) :=
  Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_post_return W P q h p g j r ctx first
#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_post_return

example (q : Nat → Nat) (L : Nat) :
    Direct196History100.SourceGuard q L ↔
    (∀ i, i < L + 1 → LowGuard (sourceCoefficient q L i)
    (carry (nextColumns q L) i) (carry (nextColumns q L) (L - i))) := Iff.rfl
#print axioms Direct196History100.SourceGuard

example (a l h : Nat) :
    Direct196Nongrowth.LowGuard a l h ↔
    ((a = 9 ∧ 1 ≤ l + h) ∨
    (a ≠ 9 ∧ 2 * (a % 10) + l + h ≤ 9)) := Iff.rfl
#print axioms Direct196Nongrowth.LowGuard
