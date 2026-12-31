import P196.Direct196Nongrowth.TwoEntryActualThirdBranchHistory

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
open Direct196Nongrowth Direct196History100
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore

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

example
    (W P : Nat) (q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext W P q h p g ↔
    (  P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧
  (∀ i, i < P → nextColumns q W i = h i) ∧
  SameCoupledContext P h p g) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext

example (P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext P h p g ↔
    (  Admissible P h ∧ Admissible P p ∧ Admissible P g ∧
  carry h P = 0 ∧ carry p P = 0 ∧ carry g P = 1 ∧
  (∀ i, i < P → nextColumns h P i = p i) ∧
  (∀ i, i < P → nextColumns p P i = g i) ∧
  Direct196History100.SourceGuard g P) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext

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

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt P g i ↔
    (  g i = 9 ∧ nextColumns g P i = 9 ∧
  carry g (i + 1) = 1 ∧ carry g (P - 1 - i) = 0 ∧
  carry (nextColumns g P) (i + 1) = 0 ∧
  carry (nextColumns g P) (P - i) = 1) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt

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

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases H P h p g ↔
    (((h 3 = 9 ∨ h 3 = 14) ∧
    carry h (H - 4) = 1 ∧ carry p (P - 4) = 1 ∧ p 3 = 9 ∧ g 3 = 9) ∨
  (h 3 = 15 ∧ p 3 = 10 + carry h (H - 4) ∧
    g 3 = 2 * carry h (H - 4) + carry p (P - 4)) ∨
  (h 3 = 16 ∧ carry h (H - 4) = 0 ∧ carry p (P - 4) = 0 ∧
    p 3 = 12 ∧ g 3 = 4) ∨
  (h 3 = 17 ∧
    ((carry h (H - 4) = 0 ∧ carry p (P - 4) = 1 ∧ p 3 = 14 ∧ g 3 = 9) ∨
     (carry h (H - 4) = 1 ∧ p 3 = 15 ∧ g 3 = 10 + carry p (P - 4))))) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases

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

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k = SevenColumnProjection.segment q 0 k := rfl

#print axioms SevenColumnProjection.wordPrefix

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
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualGrowingCoupledPredecessor t P d p g ∧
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
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))) :=
  Direct196Nongrowth.TwoEntryGrowingThirdCoverActual.retain_same_actual_third_cover t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryGrowingThirdCoverActual.retain_same_actual_third_cover

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryActualSeventeenAncestry.actual_12117117_ancestry tau H d ht hcan hprefix h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.actual_12117117_ancestry

example
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 4 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (oldThird : Third349CarryCases P P h p g)
    (g3 : g 3 = 9) :
    (((q 3 = 1 ∨ q 3 = 10) ∧ h 3 = 9) ∨
      ((q 3 = 6 ∨ q 3 = 15) ∧ h 3 = 14) ∨
      (q 3 = 18 ∧ h 3 = 17)) :=
  Direct196Nongrowth.TwoEntryGrowingThirdCover.same_third_cover W P q h p g ctx hW q0 q1 q2 oldThird g3

#print axioms Direct196Nongrowth.TwoEntryGrowingThirdCover.same_third_cover

example
    (P : Nat) (h p g : Nat → Nat) (i : Nat)
    (ctx : SameCoupledContext P h p g) (hi : i < P)
    (band : NineBandAt P g i) :
    CoupledNineAt P h p g i :=
  Direct196Nongrowth.TwoEntryCoupledNineBandCore.nine_coupled_at P h p g i ctx hi band

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.nine_coupled_at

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

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualThirdBranchHistory t P d p g :=
  Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history

example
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
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)))) :=
  Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_both_old_results t P d p g h

#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_both_old_results

