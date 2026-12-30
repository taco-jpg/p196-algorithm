import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

open Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

open Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.actual_three_four_ten_source_lower; all 8 explicit inputs
example
    (t J : Nat) (u : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u J)
    (hJ5 : 5 ≤ J)
    (h0 : columnSum u J 0 = 3)
    (h1 : columnSum u J 1 = 4)
    (h2 : columnSum u J 2 = 10) :
    13 ≤ t ∧ 8 ≤ columnSum u J 3 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.actual_three_four_ten_source_lower t J u hu hJ5 h0 h1 h2

-- Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.SameProjectedZeroThirdOrderAndExclusion; full predicate body, all 13 inputs
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.SameProjectedZeroThirdOrderAndExclusion t L W U V R M e g b x z y ↔
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    ProjectedEarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    ProjectedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∧
    ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9)) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.same_supplied_zero_third_order; all 29 explicit inputs
example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    SameProjectedZeroThirdExclusion t L W U V R M e g b x z y ∧
    SameProjectedZeroThirdOrderAndExclusion t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.same_supplied_zero_third_order t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.actual_three_four_ten_source_lower
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.SameProjectedZeroThirdOrderAndExclusion
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual.same_supplied_zero_third_order
