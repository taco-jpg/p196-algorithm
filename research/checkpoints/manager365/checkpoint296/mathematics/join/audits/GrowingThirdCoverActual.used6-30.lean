import P196.Direct196Nongrowth.TwoEntryGrowingThirdCoverActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196History100
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryGrowingThirdCover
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

example (H P : Nat) (h p g : Nat → Nat) :
    Next349FourthData H P h p g ↔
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

example (q : Nat → Nat) (K H : Nat) :
    Surviving349 q K H ↔
    (H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := Iff.rfl

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    NineBandAt P g i ↔
    (g i = 9 ∧ nextColumns g P i = 9 ∧
  carry g (i + 1) = 1 ∧ carry g (P - 1 - i) = 0 ∧
  carry (nextColumns g P) (i + 1) = 0 ∧
  carry (nextColumns g P) (P - i) = 1) := Iff.rfl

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
  same_third_cover W P q h p g ctx hW q0 q1 q2 oldThird g3

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 :=
  DecimalWidthGrowth.numeric196_width_bounds K

#print axioms ActualGrowingCoupledPredecessor
#print axioms Next349FourthData
#print axioms Surviving349
#print axioms NineBandAt
#print axioms same_third_cover
#print axioms DecimalWidthGrowth.numeric196_width_bounds
