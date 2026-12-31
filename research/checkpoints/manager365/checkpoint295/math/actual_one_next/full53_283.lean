import P196.Direct196Nongrowth.TwoEntryActualOneNextContraction
import P196.Direct196Nongrowth.TwoEntryCoupledNineContext

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth Direct196History100
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
set_option autoImplicit false
set_option Elab.async false
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineContext

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 7) : False :=
  Direct196Nongrowth.TwoEntryActualOneNextContraction.actual_1211717_impossible tau H d ht hcan hprefix h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualOneNextContraction.actual_1211717_impossible

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (start : CoupledNineAt P (columnSum d P) p g 3) :
    ActualGrowingCoupledPredecessor t P d p g ∧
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
        p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9) :=
  Direct196Nongrowth.TwoEntryActualOneNextContraction.retain_existing_one_next t P d p g ht old start

#print axioms Direct196Nongrowth.TwoEntryActualOneNextContraction.retain_existing_one_next


example
    (L : Nat) (u v q : Nat → Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (cu : carry u L = 0) (cv : carry v L = 0)
    (uv : ∀ i, i < L → nextColumns u L i = v i)
    (vq : ∀ i, i < L → nextColumns v L i = q i)
    (hL : 5 ≤ L)
    (ul : carry u 3 = 0) (ub : carry u (L - 3) = 0)
    (vl : carry v 3 = 1) (vb : carry v (L - 3) = 1)
    (q3 : q 3 = 1) (q4 : q 4 = 7) :
    v 3 = 10 ∧ carry v 4 = 1 ∧ carry v (L - 4) = 0 ∧
    v 4 = 3 ∧ u 3 = 5 ∧ carry u 4 = 0 ∧
    carry u (L - 4) = 0 ∧ u 4 = 1 :=
  Direct196Nongrowth.TwoEntryOneNextContractionCore.retained_ng_maps_force_30951_tail_seven L u v q hu hv cu cv uv vq hL ul ub vl vb q3 q4

#print axioms Direct196Nongrowth.TwoEntryOneNextContractionCore.retained_ng_maps_force_30951_tail_seven

example
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 5 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (qb1 : carry q (W - 1) = 0) (qb2 : carry q (W - 2) = 1)
    (start : CoupledNineAt P h p g 3) (q3 : q 3 = 1) :
    GrowingCoupledNineAt W P q h p g 3 ∧
    GrowingCoupledNineAt W P q h p g 4 ∧
    h 3 = 9 ∧ h 4 = 9 ∧ p 3 = 9 ∧ p 4 = 9 ∧
    g 3 = 9 ∧ g 4 = 9 ∧ carry q 4 = 0 ∧ carry q (W - 3) = 0 ∧
    ((q 4 = 8 ∧ carry q 5 = 0 ∧ carry q (W - 4) = 0) ∨
     (q 4 = 17 ∧ carry q 5 = 1 ∧ carry q (W - 4) = 1)) :=
  Direct196Nongrowth.TwoEntryOneNextContractionCore.one_at_retained_nine W P q h p g ctx hW q0 q1 q2 qb1 qb2 start q3

#print axioms Direct196Nongrowth.TwoEntryOneNextContractionCore.one_at_retained_nine

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := Iff.rfl

#print axioms FoldedDecimal.Admissible

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := rfl

#print axioms DecimalDigits.reflected

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := rfl

#print axioms DecimalDigits.columnSum

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.carry q i = (match i with
      | 0 => 0
      | n + 1 => (q n + carry q n) / 10) := by
  cases i <;> rfl

#print axioms DecimalDigits.carry

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.output q i =
    ((q i + carry q i) % 10) := rfl

#print axioms DecimalDigits.output

example (q : Nat → Nat) (L i : Nat) :
    DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := rfl

#print axioms DecimalDigits.extended

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := rfl

#print axioms FoldedDecimal.nextColumns

example (q : Nat → Nat) (L : Nat) :
    FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := rfl

#print axioms FoldedDecimal.nextWidth

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) :=
  FoldedDecimal.next_column_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.next_column_no_overflow

example (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) :
    nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 :=
  FoldedDecimal.next_column_overflow_outer q L hL hc

#print axioms FoldedDecimal.next_column_overflow_outer

example (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) :=
  FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc

#print axioms FoldedDecimal.next_column_overflow_interior

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl

#print axioms DecimalDigits.Canonical

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) :=
  NormalizationBridge.canonical_admissible n d L hc

#print axioms NormalizationBridge.canonical_admissible

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 :=
  DecimalWidthGrowth.numeric196_width_bounds K

#print axioms DecimalWidthGrowth.numeric196_width_bounds

example {n : Nat} {d e : Nat → Nat} {L W : Nat}
    (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → d i = e i :=
  @SevenColumnKernel.PalindromeBridge.canonical_unique n d e L W hd he

#print axioms SevenColumnKernel.PalindromeBridge.canonical_unique

example (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i :=
  Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hcan

#print axioms Direct196Overflow.ZeroGapASecondActual.previous_columns

example (w z : Nat → Nat) (K R : Nat) :
    SameIncomingDigits w z K R ↔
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

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17]) :
    Actual12117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry tau H d ht hcan hprefix

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry

example (a l h : Nat) :
    Direct196Nongrowth.LowGuard a l h ↔
    (  (a = 9 ∧ 1 ≤ l + h) ∨
    (a ≠ 9 ∧ 2 * (a % 10) + l + h ≤ 9)) := Iff.rfl

#print axioms Direct196Nongrowth.LowGuard

example (x y a b : Nat) :
    Direct196History100.mix x y a b =
    (  (y + (x + a) / 10) % 10 + (x + (y + b) / 10) % 10) := rfl

#print axioms Direct196History100.mix

example (q : Nat → Nat) (L i : Nat) :
    Direct196History100.sourceCoefficient q L i =
    (  if i = 0 ∨ i = L then q 0 % 10 + 1
  else mix (q (i - 1)) (q i) (carry q (i - 1)) (carry q (L - 1 - i))) := rfl

#print axioms Direct196History100.sourceCoefficient

example (q : Nat → Nat) (L : Nat) :
    Direct196History100.SourceGuard q L ↔
    (  ∀ i, i < L + 1 → LowGuard (sourceCoefficient q L i)
    (carry (nextColumns q L) i) (carry (nextColumns q L) (L - i))) := Iff.rfl

#print axioms Direct196History100.SourceGuard

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt P g i ↔
    (  g i = 9 ∧ nextColumns g P i = 9 ∧
  carry g (i + 1) = 1 ∧ carry g (P - 1 - i) = 0 ∧
  carry (nextColumns g P) (i + 1) = 0 ∧
  carry (nextColumns g P) (P - i) = 1) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt

example (P : Nat) (g : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryUniformNineBandCore.NineLowExit P g j ↔
    (  g j ≤ 4 ∧ nextColumns g P j = g j + 10 ∧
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
    (  Admissible P h ∧ Admissible P p ∧ Admissible P g ∧
  carry h P = 0 ∧ carry p P = 0 ∧ carry g P = 1 ∧
  (∀ i, i < P → nextColumns h P i = p i) ∧
  (∀ i, i < P → nextColumns p P i = g i) ∧
  Direct196History100.SourceGuard g P) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext

example (P : Nat) (h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledPortTransition P h p g i ↔
    (  carry h i ≤ 1 ∧ carry h (P - 1 - i) ≤ 1 ∧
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
    (  NineBandAt P g i ∧ CoupledPortTransition P h p g i ∧
  carry p i + carry p (P - 1 - i) = 1 ∧
  (p i = 4 ∨ p i = 9 ∨ p i = 14) ∧
  p i = 4 + 5 * (carry p (i + 1) + carry p (P - i)) ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) =
    4 * h i + 2 * (carry h i + carry h (P - 1 - i)) + 1) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledNineAt

example
    (W : Nat) (q h : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingAdjacentTransition W q h i ↔
    (  (q i ≤ 18 ∧ q (i - 1) ≤ 18 ∧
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

example
    (W P : Nat) (q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext W P q h p g ↔
    (  P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧
  (∀ i, i < P → nextColumns q W i = h i) ∧
  SameCoupledContext P h p g) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt W P q h p g i ↔
    (  CoupledNineAt P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) +
      40 * (carry q (i + 1) + carry q (W - i + 1)) =
    4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
      2 * (carry h i + carry h (P - 1 - i)) + 1) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349 q K H ↔
    (  H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits d H ↔
    (  d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
  d (H - 1) = 1 ∧ d (H - 2) = 2 ∧ d (H - 3) = 2) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry tau H d ↔
    (  Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry

example
    (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor t P d p g ↔
    (  Actual349Ancestry (t - 4) P d ∧
  SameCoupledContext P (columnSum d P) p g ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor

example
    (L M N : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (hAr : nextWidth a L = M) (hRu : nextWidth r M = N)
    (mapAr : ∀ i, i < M → nextColumns a L i = r i)
    (mapRu : ∀ i, i < N → nextColumns r M i = u i)
    (hN : 6 ≤ N)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9)
    (u3 : u 3 = 5) (u4 : u 4 = 1) : False :=
  Direct196Nongrowth.TwoEntryPrefix30951Obstruction.no_two_incoming_three_zero_nine_five_one L M N a r u ha hr hAr hRu mapAr mapRu hN u0 u1 u2 u3 u4

#print axioms Direct196Nongrowth.TwoEntryPrefix30951Obstruction.no_two_incoming_three_zero_nine_five_one

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 8) : False :=
  Direct196Nongrowth.TwoEntryActual1211718Obstruction.actual_1211718_impossible tau H d ht hcan hprefix h3 h4

#print axioms Direct196Nongrowth.TwoEntryActual1211718Obstruction.actual_1211718_impossible

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (ha : Admissible P g) (hout : carry g P = 1)
    (hguard : Direct196History100.SourceGuard g P)
    (hi : i + 1 < P) (hband : NineBandAt P g i) :
    (NineBandAt P g (i + 1) ↔ g (i + 1) = 9) ∧
      (NineLowExit P g (i + 1) ↔ g (i + 1) ≤ 4) :=
  Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step_iff P g i ha hout hguard hi hband

#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step_iff

example
    (P : Nat) (h p g : Nat → Nat) (i : Nat)
    (ctx : SameCoupledContext P h p g) (hi : i < P)
    (band : NineBandAt P g i) :
    CoupledNineAt P h p g i :=
  Direct196Nongrowth.TwoEntryCoupledNineBandCore.nine_coupled_at P h p g i ctx hi band

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.nine_coupled_at

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W)
    (old : CoupledNineAt P h p g i) :
    GrowingCoupledNineAt W P q h p g i :=
  Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_nine_at W P q h p g i ctx hi0 hi old

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_nine_at

example
    (tau H P W : Nat) (h p g : Nat → Nat) (growing : Bool)
    (ht : 108 ≤ tau)
    (hcan : Canonical (orbit 196 (tau - 2)) h H)
    (hPW : P = W)
    (hpr : SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
      growing (carry (columnSum h H) (H - 3)) (carry (columnSum p P) (P - 3))
      (carry (columnSum g W) (W - 3))
      (carry (nextColumns (columnSum g W) W) (W - 2)))
    (hprefix : wordPrefix (columnSum h H) 3 = [3,4,9])
    (hsurv : Survives growing (columnSum h H 1) (columnSum h H 2)
      (carry (columnSum h H) (H - 3)) (carry (columnSum p P) (P - 3))
      (carry (columnSum g W) (W - 3))
      (carry (nextColumns (columnSum g W) W) (W - 2)))
    (hdata : Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))
    (hw0 : carry (columnSum g W) (W - 3) = 0)
    (hnine : columnSum g W 3 = 9) :
    NineBandAt W (columnSum g W) 3 ∧
      ∃ offset, 1 ≤ offset ∧ 3 + offset ≤ (W - 1) / 2 ∧
        NineLowExit W (columnSum g W) (3 + offset) ∧
        ∀ j, j < offset → NineBandAt W (columnSum g W) (3 + j) :=
  Direct196Nongrowth.TwoEntryUniformNineBandStart.selected_original_nine_run tau H P W h p g growing ht hcan hPW hpr hprefix hsurv hdata hw0 hnine

#print axioms Direct196Nongrowth.TwoEntryUniformNineBandStart.selected_original_nine_run

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hports : Next349GuardPorts H P h p g) :
    H = P ∧ SameCoupledContext P h p g :=
  Direct196Nongrowth.TwoEntryCoupledNineContext.same_context_from_original_fields H P h p g growing hpr hports

#print axioms Direct196Nongrowth.TwoEntryCoupledNineContext.same_context_from_original_fields

example
    (t P : Nat) (d p g : Nat → Nat)
    (ancestry : Actual349Ancestry (t - 4) P d)
    (old : SameCoupledContext P (columnSum d P) p g) :
    ActualGrowingCoupledPredecessor t P d p g :=
  Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.retain_existing_actual_predecessor t P d p g ancestry old

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.retain_existing_actual_predecessor
