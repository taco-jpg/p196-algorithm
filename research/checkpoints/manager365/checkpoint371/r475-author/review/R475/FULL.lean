import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion

import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut

import P196.Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
import P196.Direct196Nongrowth.TwoEntryBothReversedOneFourExit
import P196.Direct196Nongrowth.TwoEntryBothReversedNineTransport
import P196.Direct196Nongrowth.TwoEntryReversedPHighNineReduction
import P196.Direct196Nongrowth.TwoEntryReversedPDepartureTransport
import P196.Direct196Nongrowth.TwoEntryReversedPNineTransport
import P196.Direct196Nongrowth.TwoEntryReversedHFourTransport
import P196.Direct196Nongrowth.TwoEntryReversedHNineTransport
import P196.Direct196Nongrowth.TwoEntryTenSixDepartureTransition
import P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
import P196.Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
import P196.Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
import P196.Direct196Nongrowth.TwoEntryTenSeventeenShortExit
import P196.Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
import P196.Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
import P196.Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
import P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
import P196.Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
import P196.Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
import P196.Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
import P196.Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
import P196.Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
import P196.Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
import P196.Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
import P196.Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
import P196.Direct196Nongrowth.TwoEntryTenNextCore
import P196.Direct196Nongrowth.TwoEntryActualTenNextHistory
import P196.Direct196Nongrowth.TwoEntryActualThirdBranchHistory
import P196.Direct196Nongrowth.TwoEntryTenIncomingCore
import P196.Direct196Nongrowth.TwoEntryActualTenIncomingHistory
import P196.Direct196Nongrowth.TwoEntryTenGrowingJoinCore
import P196.Direct196Nongrowth.TwoEntryActualTenGrowingHistory
import P196.Direct196Nongrowth.TwoEntryTenThreeObstructionCore
import P196.Direct196Nongrowth.TwoEntryActualTenThreeExclusion
import P196.Direct196Nongrowth.TwoEntryTenZeroObstructionCore
import P196.Direct196Nongrowth.TwoEntryActualTenZeroExclusion
import P196.Direct196Nongrowth.TwoEntryTenContinuationTransportCore
import P196.Direct196Nongrowth.TwoEntryActualTenContinuation
import P196.Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
import P196.Direct196Nongrowth.TwoEntryActualTenShiftedPhase
import P196.Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
import P196.Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
import P196.Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
import P196.Direct196Nongrowth.TwoEntryCoupledNineBandCore
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
import P196.Direct196Nongrowth.TwoEntryTenEightFirstExitCore
import P196.Direct196Nongrowth.TwoEntryActualTenEightFirstExit
import P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
import P196.Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
import P196.Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
import P196.Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
import P196.Direct196Nongrowth.TwoEntryH11RejoinTransport
import P196.Direct196Nongrowth.TwoEntryReversedHSixExit
import P196.Direct196Nongrowth.TwoEntryBothReversedFourRejoin
import P196.Direct196Nongrowth.TwoEntryReversedClusterCertificate

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

example
    (L : Nat) (u v q : Nat → Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (cu : carry u L = 0) (cv : carry v L = 0)
    (uv : ∀ i, i < L → nextColumns u L i = v i)
    (vq : ∀ i, i < L → nextColumns v L i = q i)
    (hL : 5 ≤ L)
    (ul : carry u 3 = 0) (ub : carry u (L - 3) = 0)
    (vl : carry v 3 = 1) (vb : carry v (L - 3) = 1)
    (q3 : q 3 = 10) (q4 : q 4 = 8 ∨ q 4 = 17) :
    v 3 = 14 ∧ carry v 4 = 1 ∧ carry v (L - 4) = 1 ∧
    u 3 = 7 ∧ carry u 4 = 0 ∧ carry u (L - 4) = 0 ∧
    ((q 4 = 8 ∧
      v 4 = 13 ∧ carry v 5 = 1 ∧ carry v (L - 5) = 1 ∧
      u 4 = 6 ∧ carry u 5 = 0 ∧ carry u (L - 5) = 1) ∨
     (q 4 = 17 ∧
      v 4 = 18 ∧ carry v 5 = 1 ∧ carry v (L - 5) = 0 ∧
      u 4 = 9 ∧ carry u 5 = 0 ∧ carry u (L - 5) = 0)) := by
  exact Direct196Nongrowth.TwoEntryTenNextCore.retained_ng_maps_force_3097_tail L u v q hu hv cu cv uv vq hL ul ub vl vb q3 q4

example
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 5 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (qb1 : carry q (W - 1) = 0) (qb2 : carry q (W - 2) = 1)
    (start : CoupledNineAt P h p g 3) (q3 : q 3 = 10) :
    GrowingCoupledNineAt W P q h p g 3 ∧
    GrowingCoupledNineAt W P q h p g 4 ∧
    h 3 = 9 ∧ h 4 = 9 ∧ p 3 = 9 ∧ p 4 = 9 ∧
    g 3 = 9 ∧ g 4 = 9 ∧ carry q 4 = 1 ∧ carry q (W - 3) = 1 ∧
    ((q 4 = 8 ∧ carry q 5 = 0 ∧ carry q (W - 4) = 0) ∨
     (q 4 = 17 ∧ carry q 5 = 1 ∧ carry q (W - 4) = 1)) := by
  exact Direct196Nongrowth.TwoEntryTenNextCore.ten_at_retained_nine W P q h p g ctx hW q0 q1 q2 qb1 qb2 start q3

example
    (W P : Nat) (q h p g u v : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 6 ≤ W)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ i, i < W → nextColumns u W i = v i)
    (vq : ∀ i, i < W → nextColumns v W i = q i)
    (h0 : h 0 = 3) (h1 : h 1 = 4) (h2 : h 2 = 9)
    (h3 : h 3 = 9) (h4 : h 4 = 9) (p4 : p 4 = 9)
    (ports :
      (q 4 = 8 ∧ carry q 5 = 0 ∧ carry q (W - 4) = 0 ∧
        carry v 5 = 1 ∧ carry v (W - 5) = 1 ∧
        carry u 5 = 0 ∧ carry u (W - 5) = 1) ∨
      (q 4 = 17 ∧ carry q 5 = 1 ∧ carry q (W - 4) = 1 ∧
        carry v 5 = 1 ∧ carry v (W - 5) = 0 ∧
        carry u 5 = 0 ∧ carry u (W - 5) = 0)) :
    (q 4 = 8 ∧ 15 ≤ u 5 ∧ u 5 ≤ 18) ∨
      (q 4 = 17 ∧ u 5 ≤ 4) := by
  exact Direct196Nongrowth.TwoEntryTenNextCore.same_ten_following_ranges W P q h p g u v ctx hW hu hv cu cv uv vq h0 h1 h2 h3 h4 p4 ports

#print axioms Direct196Nongrowth.TwoEntryTenNextCore.retained_ng_maps_force_3097_tail
#print axioms Direct196Nongrowth.TwoEntryTenNextCore.ten_at_retained_nine
#print axioms Direct196Nongrowth.TwoEntryTenNextCore.same_ten_following_ranges

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryTenNextCore
open Direct196Nongrowth.TwoEntryActualTenNextHistory
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenNextHistory.TenHistoryAt t W P w d p g ↔
    (columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4))) := by
  exact Iff.rfl

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenNextHistory.ActualTenNextHistory t P d p g ↔
    (ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g)) := by
  exact Iff.rfl

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenNextHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenNextHistory.retain_same_ten_history t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenNextHistory.TenHistoryAt
#print axioms Direct196Nongrowth.TwoEntryActualTenNextHistory.ActualTenNextHistory
#print axioms Direct196Nongrowth.TwoEntryActualTenNextHistory.retain_same_ten_history

set_option autoImplicit false
set_option Elab.async false

namespace FoldedDecimal
open DecimalDigits

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by
  exact Iff.rfl
#print axioms FoldedDecimal.Admissible
end FoldedDecimal

namespace DecimalDigits


example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := by
  exact Iff.rfl
#print axioms DecimalDigits.Canonical
end DecimalDigits

namespace DecimalDigits


example (q : Nat → Nat) :
    DecimalDigits.carry q = (fun n => match n with
      | 0 => 0
      | i + 1 => (q i + DecimalDigits.carry q i) / 10) := by
  funext n
  cases n <;> rfl
#print axioms DecimalDigits.carry
end DecimalDigits

namespace DecimalDigits


example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := by
  exact rfl
#print axioms DecimalDigits.reflected
end DecimalDigits

namespace DecimalDigits


example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := by
  exact rfl
#print axioms DecimalDigits.columnSum
end DecimalDigits

namespace DecimalDigits


example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.output q i =
    ((q i + carry q i) % 10) := by
  exact rfl
#print axioms DecimalDigits.output
end DecimalDigits

namespace DecimalDigits


example (q : Nat → Nat) (L i : Nat) :
    DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := by
  exact rfl
#print axioms DecimalDigits.extended
end DecimalDigits

namespace FoldedDecimal
open DecimalDigits

example (q : Nat → Nat) (L : Nat) :
    FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := by
  exact rfl
#print axioms FoldedDecimal.nextWidth
end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := by
  exact rfl
#print axioms FoldedDecimal.nextColumns
end FoldedDecimal

namespace DecimalDigits


example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq
#print axioms DecimalDigits.carry_bounded
end DecimalDigits

namespace FoldedDecimal
open DecimalDigits

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs
#print axioms FoldedDecimal.folded_carry_transition
end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) := by
  exact FoldedDecimal.next_column_no_overflow q L i hi hs hc
#print axioms FoldedDecimal.next_column_no_overflow
end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits

example (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) :
    nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 := by
  exact FoldedDecimal.next_column_overflow_outer q L hL hc
#print axioms FoldedDecimal.next_column_overflow_outer
end FoldedDecimal

namespace FoldedDecimal
open DecimalDigits

example (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) := by
  exact FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc
#print axioms FoldedDecimal.next_column_overflow_interior
end FoldedDecimal

namespace DecimalDigits


example (d : Nat → Nat) (L i : Nat) (hi : i < L) :
    columnSum d L i = columnSum d L (L - 1 - i) := by
  exact DecimalDigits.columnSum_symmetric d L i hi
#print axioms DecimalDigits.columnSum_symmetric
end DecimalDigits

namespace NormalizationBridge
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact NormalizationBridge.canonical_admissible n d L hc
#print axioms NormalizationBridge.canonical_admissible
end NormalizationBridge

namespace Direct196History100
open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth

example (q : Nat → Nat) (L : Nat) :
    Direct196History100.SourceGuard q L ↔
    (∀ i, i < L + 1 → LowGuard (sourceCoefficient q L i)
    (carry (nextColumns q L) i) (carry (nextColumns q L) (L - i))) := by
  exact Iff.rfl
#print axioms Direct196History100.SourceGuard
end Direct196History100

namespace Direct196Nongrowth.TwoEntryUniformNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt P g i ↔
    (g i = 9 ∧ nextColumns g P i = 9 ∧
  carry g (i + 1) = 1 ∧ carry g (P - 1 - i) = 0 ∧
  carry (nextColumns g P) (i + 1) = 0 ∧
  carry (nextColumns g P) (P - i) = 1) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.NineBandAt
end Direct196Nongrowth.TwoEntryUniformNineBandCore

namespace Direct196Nongrowth.TwoEntryUniformNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal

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
    (carry (nextColumns g P) (P - j))) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.NineLowExit
end Direct196Nongrowth.TwoEntryUniformNineBandCore

namespace Direct196Nongrowth.TwoEntryUniformNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (ha : Admissible P g) (hout : carry g P = 1)
    (hguard : Direct196History100.SourceGuard g P)
    (hi : i + 1 < P) (hband : NineBandAt P g i) :
    (NineBandAt P g (i + 1) ↔ g (i + 1) = 9) ∧
      (NineLowExit P g (i + 1) ↔ g (i + 1) ≤ 4) := by
  exact Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step_iff P g i ha hout hguard hi hband
#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step_iff
end Direct196Nongrowth.TwoEntryUniformNineBandCore

namespace Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore

example (P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext P h p g ↔
    (Admissible P h ∧ Admissible P p ∧ Admissible P g ∧
  carry h P = 0 ∧ carry p P = 0 ∧ carry g P = 1 ∧
  (∀ i, i < P → nextColumns h P i = p i) ∧
  (∀ i, i < P → nextColumns p P i = g i) ∧
  Direct196History100.SourceGuard g P) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext
end Direct196Nongrowth.TwoEntryCoupledNineBandCore

namespace Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore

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
    2 * p i + carry p i + carry p (P - 1 - i)) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledPortTransition
end Direct196Nongrowth.TwoEntryCoupledNineBandCore

namespace Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore

example (P : Nat) (h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledNineAt P h p g i ↔
    (NineBandAt P g i ∧ CoupledPortTransition P h p g i ∧
  carry p i + carry p (P - 1 - i) = 1 ∧
  (p i = 4 ∨ p i = 9 ∨ p i = 14) ∧
  p i = 4 + 5 * (carry p (i + 1) + carry p (P - i)) ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) =
    4 * h i + 2 * (carry h i + carry h (P - 1 - i)) + 1) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledNineAt
end Direct196Nongrowth.TwoEntryCoupledNineBandCore

namespace Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore

example
    (P : Nat) (h p g : Nat → Nat) (i : Nat)
    (ctx : SameCoupledContext P h p g) (hi : i < P)
    (band : NineBandAt P g i) :
    CoupledNineAt P h p g i := by
  exact Direct196Nongrowth.TwoEntryCoupledNineBandCore.nine_coupled_at P h p g i ctx hi band
#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.nine_coupled_at
end Direct196Nongrowth.TwoEntryCoupledNineBandCore

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore

example (W P : Nat) (q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext W P q h p g ↔
    (P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧
  (∀ i, i < P → nextColumns q W i = h i) ∧
  SameCoupledContext P h p g) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext
end Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore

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
    q i + q (i - 1) + carry q i + carry q (W - i)) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingAdjacentTransition
end Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt W P q h p g i ↔
    (CoupledNineAt P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  9 + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) +
      40 * (carry q (i + 1) + carry q (W - i + 1)) =
    4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
      2 * (carry h i + carry h (P - 1 - i)) + 1) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledNineAt
end Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W)
    (old : CoupledNineAt P h p g i) :
    GrowingCoupledNineAt W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_nine_at W P q h p g i ctx hi0 hi old
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_nine_at
end Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

namespace Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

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
  · rintro ⟨width, columns, carry_bounds, digits⟩
    exact ⟨width, columns, carry_bounds, digits⟩
#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits
end Direct196Nongrowth.KFourUnitFourPreviousImageCore

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 6 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 1 ∧
  q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 1) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts
end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 0 ∧
  q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts
end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits d H ↔
    (d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
  d (H - 1) = 6 ∧ d (H - 2) = 1 ∧ d (H - 3) = 9) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits
end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits d H ↔
    (d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
  d (H - 1) = 3 ∧ d (H - 2) = 0 ∧ d (H - 3) = 9) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits
end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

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
      SixZeroEighteenDigits w K) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry
end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17]) :
    Actual12117Ancestry tau H d := by
  exact Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry tau H d ht hcan hprefix
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry
end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349 q K H ↔
    (H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349
end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits d H ↔
    (d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
  d (H - 1) = 1 ∧ d (H - 2) = 2 ∧ d (H - 3) = 2) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits
end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry
end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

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
  FourthGuardCases P g) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData
end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

namespace Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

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
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineContext.ActualGrowingCoupledPredecessor
end Direct196Nongrowth.TwoEntryGrowingCoupledNineContext

namespace Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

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
          Growing1018Ports L (columnSum a L)) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry
end Direct196Nongrowth.TwoEntryActualSeventeenAncestry

namespace SevenColumnProjection
open DecimalDigits FoldedDecimal OverflowCarryNormalization

example (q : Nat → Nat) (start : Nat) :
    SevenColumnProjection.segment q start = (fun n => match n with
      | 0 => []
      | n + 1 => q start :: SevenColumnProjection.segment q (start + 1) n) := by
  funext n
  cases n <;> rfl
#print axioms SevenColumnProjection.segment
end SevenColumnProjection

namespace SevenColumnProjection
open DecimalDigits FoldedDecimal OverflowCarryNormalization

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k =
    (segment q 0 k) := by
  exact rfl
#print axioms SevenColumnProjection.wordPrefix
end SevenColumnProjection

namespace Direct196Nongrowth.TwoEntryActualThirdBranchHistory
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.ActualThirdBranchHistory
end Direct196Nongrowth.TwoEntryActualThirdBranchHistory

namespace Direct196Nongrowth.TwoEntryActualThirdBranchHistory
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

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualThirdBranchHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history t P d p g ht old fourth start
#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history
end Direct196Nongrowth.TwoEntryActualThirdBranchHistory

namespace Direct196History100
open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth

example (q : Nat → Nat) (L i : Nat) :
    Direct196History100.sourceCoefficient q L i =
    (if i = 0 ∨ i = L then q 0 % 10 + 1
  else mix (q (i - 1)) (q i) (carry q (i - 1)) (carry q (L - 1 - i))) := by
  exact rfl
#print axioms Direct196History100.sourceCoefficient
end Direct196History100

namespace Direct196Nongrowth


example (a l h : Nat) :
    Direct196Nongrowth.LowGuard a l h ↔
    ((a = 9 ∧ 1 ≤ l + h) ∨
    (a ≠ 9 ∧ 2 * (a % 10) + l + h ≤ 9)) := by
  exact Iff.rfl
#print axioms Direct196Nongrowth.LowGuard
end Direct196Nongrowth

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example
    (L M U b : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (widthA : nextWidth a L = M)
    (mapA : ∀ i, i < M → nextColumns a L i = r i)
    (widthR : nextWidth r M = U)
    (mapR : ∀ i, i < U → nextColumns r M i = u i)
    (hU : 6 ≤ U)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9) (u3 : u 3 = 7)
    (branch :
      (b = 0 ∧ u 4 = 6 ∧ 15 ≤ u 5 ∧ u 5 ≤ 18) ∨
      (b = 1 ∧ u 4 = 9 ∧ u 5 ≤ 4)) :
    M = U ∧ carry r M = 0 ∧
    carry a L = 1 ∧ L + 1 = M ∧ a 0 = 10 ∧ a 1 = 18 ∧
    carry a 1 = 1 ∧ carry a 2 = 1 ∧ carry a (L - 1) = 1 ∧
    r 0 = 1 ∧ r 1 = 10 ∧ r 2 = 9 ∧ r 3 = 3 ∧
    carry r 1 = 0 ∧ carry r 2 = 1 ∧ carry r 3 = 1 ∧ carry r 4 = 0 ∧
    carry r (M - 1) = 1 ∧ carry r (M - 2) = 0 ∧
    carry r (M - 3) = 0 ∧ carry r (M - 4) = 0 ∧
    carry r 5 = 0 ∧ carry r 6 = b ∧ carry r (M - 5) = b ∧
    u 5 + 20 * b = 2 * r 5 + carry r (M - 6) ∧
    ((b = 0 ∧ u 4 = 6 ∧ r 4 = 3 ∧ 7 ≤ r 5 ∧ r 5 ≤ 9) ∨
     (b = 1 ∧ u 4 = 9 ∧ r 4 = 4 ∧ 10 ≤ r 5 ∧ r 5 ≤ 12)) := by
  exact Direct196Nongrowth.TwoEntryTenIncomingCore.same_3097_incoming_correlation L M U b a r u ha hr widthA mapA widthR mapR hU u0 u1 u2 u3 branch

#print axioms Direct196Nongrowth.TwoEntryTenIncomingCore.same_3097_incoming_correlation

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
set_option autoImplicit false
set_option Elab.async false

example (L M U b : Nat) (a r u : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenIncomingHistory.EarlierTenPorts L M U b a r u ↔
    (M = U ∧ carry r M = 0 ∧
    carry a L = 1 ∧ L + 1 = M ∧ a 0 = 10 ∧ a 1 = 18 ∧
    carry a 1 = 1 ∧ carry a 2 = 1 ∧ carry a (L - 1) = 1 ∧
    r 0 = 1 ∧ r 1 = 10 ∧ r 2 = 9 ∧ r 3 = 3 ∧
    carry r 1 = 0 ∧ carry r 2 = 1 ∧ carry r 3 = 1 ∧ carry r 4 = 0 ∧
    carry r (M - 1) = 1 ∧ carry r (M - 2) = 0 ∧
    carry r (M - 3) = 0 ∧ carry r (M - 4) = 0 ∧
    carry r 5 = 0 ∧ carry r 6 = b ∧ carry r (M - 5) = b ∧
    u 5 + 20 * b = 2 * r 5 + carry r (M - 6) ∧
    ((b = 0 ∧ u 4 = 6 ∧ r 4 = 3 ∧ 7 ≤ r 5 ∧ r 5 ≤ 9) ∨
     (b = 1 ∧ u 4 = 9 ∧ r 4 = 4 ∧ 10 ≤ r 5 ∧ r 5 ≤ 12))) := by
  exact Iff.rfl

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenIncomingHistory.TenIncomingHistoryAt t W P w d p g ↔
    (TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U)) := by
  exact Iff.rfl

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ht : 110 ≤ t) (history : TenHistoryAt t W P w d p g) :
    TenIncomingHistoryAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenIncomingHistory.enrich_same_ten_history t W P w d p g ht history

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenIncomingHistory.retain_same_ten_incoming_history t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenIncomingHistory.EarlierTenPorts
#print axioms Direct196Nongrowth.TwoEntryActualTenIncomingHistory.TenIncomingHistoryAt
#print axioms Direct196Nongrowth.TwoEntryActualTenIncomingHistory.enrich_same_ten_history
#print axioms Direct196Nongrowth.TwoEntryActualTenIncomingHistory.retain_same_ten_incoming_history

set_option autoImplicit false
set_option Elab.async false

namespace Direct196Nongrowth.KFourUnitFourOneTenAncestryCore
open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore

example
    (X R : Nat → Nat) (L D : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hD4 : 4 ≤ D) (h0 : R 0 = 1) (h1 : R 1 = 10) :
    carry X L = 1 ∧ L + 1 = D ∧ X 0 = 10 ∧ X 1 = 18 ∧
      carry X 1 = 1 ∧ carry X 2 = 1 ∧ backCarry X L 1 = 1 ∧
      8 ≤ R 2 := by
  exact Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower X R L D hX hD hXR hD4 h0 h1
#print axioms Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower
end Direct196Nongrowth.KFourUnitFourOneTenAncestryCore

namespace Direct196Overflow.ZeroGapASecondActual
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge SevenColumnProjection Agent124.PrefixK
open SevenColumn Agent124.FastPred

example (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i := by
  exact Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hcan
#print axioms Direct196Overflow.ZeroGapASecondActual.previous_columns
end Direct196Overflow.ZeroGapASecondActual

namespace DecimalZeroGap
open DecimalDigits FoldedDecimal DecimalMass

example (q : Nat → Nat) (L i : Nat) :
    DecimalZeroGap.backCarry q L i =
    (carry q (L - i)) := by
  exact rfl
#print axioms DecimalZeroGap.backCarry
end DecimalZeroGap

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
set_option autoImplicit false
set_option Elab.async false

example (L b : Nat) (a r u : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenGrowingJoinCore.GrowingTenJoin L b a r u ↔
    (7 ≤ L ∧
  ((a 2 = 0 ∧ carry a 3 = 0 ∧ carry a (L - 2) = 0 ∧
      ((a 3 = 3 ∧ carry a 4 = 0 ∧ carry a (L - 3) = 0) ∨
       (a 3 = 12 ∧ carry a 4 = 1 ∧ carry a (L - 3) = 1))) ∨
    (a 2 = 9 ∧ carry a 3 = 1 ∧ carry a (L - 2) = 1 ∧
      a 3 = 12 ∧ carry a 4 = 1 ∧ carry a (L - 3) = 1)) ∧
  carry a 5 = carry a (L - 4) ∧
  a 4 = b + 9 * carry a 5 ∧
  r 5 + 10 * carry a 6 = a 5 + b + carry a (L - 5) ∧
  carry a (L - 5) = (a 5 + carry a (L - 6)) / 10 ∧
  ((b = 0 ∧
      ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0 ∧
          a 5 = r 5 ∧ carry a 6 = 0 ∧ carry a (L - 5) = 0) ∨
       (a 5 = r 5 + 9 ∧ carry a 6 = 1 ∧ carry a (L - 5) = 1))) ∨
    (b = 1 ∧ r 5 ≤ 11 ∧ u 5 ≤ 3 ∧
      ((a 4 = 1 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0 ∧
          a 5 = 9 ∧ carry a 6 = 0 ∧
          carry a (L - 5) = carry a (L - 6) ∧
          r 5 = 10 + carry a (L - 5)) ∨
       (a 5 = 18 ∧ carry a 6 = 1 ∧ carry a (L - 5) = 1 ∧ r 5 = 10))))) := by
  exact Iff.rfl

example
    (L M U b : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (widthA : nextWidth a L = M)
    (mapA : ∀ i, i < M → nextColumns a L i = r i)
    (widthR : nextWidth r M = U)
    (mapR : ∀ i, i < U → nextColumns r M i = u i)
    (hU : 6 ≤ U)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9) (u3 : u 3 = 7)
    (branch :
      (b = 0 ∧ u 4 = 6 ∧ 15 ≤ u 5 ∧ u 5 ≤ 18) ∨
      (b = 1 ∧ u 4 = 9 ∧ u 5 ≤ 4)) :
    GrowingTenJoin L b a r u := by
  exact Direct196Nongrowth.TwoEntryTenGrowingJoinCore.same_3097_growing_joint L M U b a r u ha hr widthA mapA widthR mapR hU u0 u1 u2 u3 branch

#print axioms Direct196Nongrowth.TwoEntryTenGrowingJoinCore.GrowingTenJoin
#print axioms Direct196Nongrowth.TwoEntryTenGrowingJoinCore.same_3097_growing_joint

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenGrowingHistory.TenGrowingHistoryAt t W P w d p g ↔
    (TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/) := by
  exact Iff.rfl

example :
    Agent124.Forward.Mem Agent124.FwdW3.fset [10,18,0] ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [10,18,9] := by
  exact Direct196Nongrowth.TwoEntryActualTenGrowingHistory.original_ten_source_words 

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ht : 110 ≤ t) (history : TenIncomingHistoryAt t W P w d p g) :
    TenGrowingHistoryAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenGrowingHistory.enrich_same_ten_incoming_history t W P w d p g ht history

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    (ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenGrowingHistory.retain_same_ten_growing_history t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenGrowingHistory.TenGrowingHistoryAt
#print axioms Direct196Nongrowth.TwoEntryActualTenGrowingHistory.original_ten_source_words
#print axioms Direct196Nongrowth.TwoEntryActualTenGrowingHistory.enrich_same_ten_incoming_history
#print axioms Direct196Nongrowth.TwoEntryActualTenGrowingHistory.retain_same_ten_growing_history

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumn.Certificate SevenColumnProjection
open Agent124.Forward Agent124.CodeCert Agent124.FwdW3
set_option autoImplicit false
set_option Elab.async false

example (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b := by
  exact @LychrelCertificates.orbit_add n a b

example (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i) := by
  exact @OverflowCarryNormalization.iterPairs_representation n d q L k hcan hrep

example {n : Nat} {d e : Nat → Nat} {L W : Nat}
    (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → d i = e i := by
  exact @SevenColumnKernel.PalindromeBridge.canonical_unique n d e L W hd he

example (q : Nat → Nat) (L : Nat) :
    ∀ s, L ≤ (iterPairs q L s).1 := by
  exact @Agent124.Forward.iterPairs_width_ge q L

example {t : CodeTree} {k : Nat} (hk0 : 0 < k) (hk : k ≤ 32)
    (closed : t.All (fun c _ => fwdOK t k c = true))
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hkL : k ≤ L)
    (h0 : Mem t (wordPrefix q k)) :
    ∀ s, Mem t (wordPrefix (iterPairs q L s).2 k) := by
  exact @Agent124.Forward.invariant t k hk0 hk closed q L ha hkL h0

example : orbit 196 100 = N100 := by
  exact @Agent124.Forward.orbit196_100 

example : Canonical N100 d100 47 := by
  exact @Agent124.Forward.canonical100 

example  :
    Agent124.Forward.N100  =
    (44757771534490515617290699271561508443627774644) := by
  exact rfl

example (i : Nat) :
    Agent124.Forward.d100 i =
    ((N100 / 10 ^ i) % 10) := by
  exact rfl

example  :
    Agent124.Forward.q100  =
    (columnSum d100 47) := by
  exact rfl

example (t : CodeTree) (w : List Nat) :
    Agent124.Forward.Mem t w ↔
    ((lookupC t (wordCode w)).isSome = true) := by
  exact Iff.rfl

example (t : CodeTree) (k c : Nat) :
    Agent124.Forward.fwdOK t k c =
    (!(Nat.beq (decode c).length k) ||
    ((lookupC t (wordCode (forwardPrefix (decode c) 0))).isSome &&
      (lookupC t (wordCode (forwardPrefix (decode c) 1))).isSome)) := by
  exact rfl

example : fset.All (fun c _ => fwdOK fset 3 c = true) := by
  exact @Agent124.FwdW3.closed 

example : Mem fset (wordPrefix q100 3) := by
  exact @Agent124.FwdW3.init 

example (a d : Nat) :
    Agent124.CodeCert.codeStep a d =
    (19 * a + d) := by
  exact rfl

example (w : List Nat) : wordCode w = w.foldl codeStep 1 := by
  exact @Agent124.CodeCert.wordCode_eq w

example  :
    Agent124.FwdW3.fset  =
    ((.node 10527 0 (.node 9080 0 (.node 8365 0 (.node 7754 0 leaf0000 leaf0001) (.node 8656 0 leaf0002 leaf0003)) (.node 9948 0 (.node 9488 0 leaf0004 leaf0005) (.node 10230 0 leaf0006 leaf0007))) (.node 12190 0 (.node 11399 0 (.node 10854 0 leaf0008 leaf0009) (.node 11739 0 leaf0010 leaf0011)) (.node 13121 0 (.node 12843 0 leaf0012 leaf0013) (.node 13416 0 leaf0014 leaf0015))))) := by
  exact rfl

example (q : Nat → Nat) (L : Nat) :
    OverflowCarryNormalization.iterPairs q L =
      (fun k => match k with
        | 0 => (L, q)
        | k + 1 =>
          let prev := OverflowCarryNormalization.iterPairs q L k;
          (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)) := by
  funext k
  cases k <;> rfl

example :
    Agent124.CodeCert.lookupC =
      (fun tree code => match tree with
        | .empty => none
        | .node key rank left right =>
          cond (Nat.blt code key) (Agent124.CodeCert.lookupC left code)
            (cond (Nat.blt key code) (Agent124.CodeCert.lookupC right code) (some rank))) := by
  funext tree code
  cases tree <;> rfl

#print axioms LychrelCertificates.orbit_add
#print axioms OverflowCarryNormalization.iterPairs_representation
#print axioms SevenColumnKernel.PalindromeBridge.canonical_unique
#print axioms Agent124.Forward.iterPairs_width_ge
#print axioms Agent124.Forward.invariant
#print axioms Agent124.Forward.orbit196_100
#print axioms Agent124.Forward.canonical100
#print axioms Agent124.Forward.N100
#print axioms Agent124.Forward.d100
#print axioms Agent124.Forward.q100
#print axioms Agent124.Forward.Mem
#print axioms Agent124.Forward.fwdOK
#print axioms Agent124.FwdW3.closed
#print axioms Agent124.FwdW3.init
#print axioms Agent124.CodeCert.codeStep
#print axioms Agent124.CodeCert.wordCode_eq
#print axioms Agent124.FwdW3.fset
#print axioms OverflowCarryNormalization.iterPairs
#print axioms Agent124.CodeCert.lookupC

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

example
    (L M U b : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (widthA : nextWidth a L = M)
    (mapA : ∀ i, i < M → nextColumns a L i = r i)
    (widthR : nextWidth r M = U)
    (mapR : ∀ i, i < U → nextColumns r M i = u i)
    (hU : 6 ≤ U)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9) (u3 : u 3 = 7)
    (branch :
      (b = 0 ∧ u 4 = 6 ∧ 15 ≤ u 5 ∧ u 5 ≤ 18) ∨
      (b = 1 ∧ u 4 = 9 ∧ u 5 ≤ 4)) :
    u 5 = 3 → u 6 = 0 ∧ carry u (U - 6) = 0 := by
  exact Direct196Nongrowth.TwoEntryTenThreeObstructionCore.same_3097_three_back_zero L M U b a r u ha hr widthA mapA widthR mapR hU u0 u1 u2 u3 branch

example
    (P : Nat) (h p g : Nat → Nat)
    (ctx : SameCoupledContext P h p g) (hP : 6 ≤ P)
    (h0 : h 0 = 3) (h1 : h 1 = 4) (h2 : h 2 = 9)
    (h3 : h 3 = 9) (h4 : h 4 = 9)
    (p3 : p 3 = 9) (p4 : p 4 = 9) (g4 : g 4 = 9) :
    carry h 5 = 0 ∧ carry h (P - 5) = 1 ∧
      carry p 5 = 0 ∧ carry p (P - 5) = 1 := by
  exact Direct196Nongrowth.TwoEntryTenThreeObstructionCore.same_nine_fifth_cuts P h p g ctx hP h0 h1 h2 h3 h4 p3 p4 g4

example
    (W P : Nat) (q h p g u v : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 6 ≤ W)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ i, i < W → nextColumns u W i = v i)
    (vq : ∀ i, i < W → nextColumns v W i = q i)
    (h0 : h 0 = 3) (h1 : h 1 = 4) (h2 : h 2 = 9)
    (h3 : h 3 = 9) (h4 : h 4 = 9)
    (p3 : p 3 = 9) (p4 : p 4 = 9) (g4 : g 4 = 9)
    (q4 : q 4 = 17) (ql5 : carry q 5 = 1) (qb4 : carry q (W - 4) = 1)
    (vl5 : carry v 5 = 1) (vb5 : carry v (W - 5) = 0)
    (ul5 : carry u 5 = 0) (ub5 : carry u (W - 5) = 0) :
    u 5 = 3 → carry u (W - 6) = 1 := by
  exact Direct196Nongrowth.TwoEntryTenThreeObstructionCore.same_three_downstream_back_one W P q h p g u v ctx hW hu hv cu cv uv vq h0 h1 h2 h3 h4 p3 p4 g4 q4 ql5 qb4 vl5 vb5 ul5 ub5

#print axioms Direct196Nongrowth.TwoEntryTenThreeObstructionCore.same_3097_three_back_zero
#print axioms Direct196Nongrowth.TwoEntryTenThreeObstructionCore.same_nine_fifth_cuts
#print axioms Direct196Nongrowth.TwoEntryTenThreeObstructionCore.same_three_downstream_back_one

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenThreeExclusion.TenThreeExcludedAt t W P w d p g ↔
    (TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2)) := by
  exact Iff.rfl

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenThreeExclusion.ActualTenThreeExcludedHistory t P d p g ↔
    (((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g)) := by
  exact Iff.rfl

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g)
    (digits : Output349Digits d P)
    (history : TenGrowingHistoryAt t W P w d p g) :
    TenThreeExcludedAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenThreeExclusion.enrich_same_ten_growing_three t W P w d p g ctx digits history

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenThreeExcludedHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenThreeExclusion.retain_same_ten_three_exclusion t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenThreeExclusion.TenThreeExcludedAt
#print axioms Direct196Nongrowth.TwoEntryActualTenThreeExclusion.ActualTenThreeExcludedHistory
#print axioms Direct196Nongrowth.TwoEntryActualTenThreeExclusion.enrich_same_ten_growing_three
#print axioms Direct196Nongrowth.TwoEntryActualTenThreeExclusion.retain_same_ten_three_exclusion

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenZeroObstructionCore.TenSmallFollowingPorts W P q h p g u v ↔
    (q 5 = 4 * u 5 + 2 * carry u (W - 6) + 1 + carry v (W - 6) ∧
  (u 5 = 0 → carry u (W - 6) = 0 ∧ carry v (W - 6) = 0) ∧
  (u 5 = 1 →
    (carry u (W - 6) = 0 ∧ carry v (W - 6) = 1 ∧
      v 5 = 2 ∧ q 5 = 6 ∧ h 5 = 14 ∧ p 5 = 9 ∧ g 5 = 9 ∧
      carry h (P - 6) = 1 ∧ carry p (P - 6) = 1) ∨
    (carry u (W - 6) = 1 ∧ carry v (W - 6) = 0 ∧
      v 5 = 3 ∧ q 5 = 7 ∧ h 5 = 15 ∧
      p 5 = 10 + carry h (P - 6) ∧
      g 5 = 2 * carry h (P - 6) + carry p (P - 6) ∧ g 5 ≤ 3) ∨
    (carry u (W - 6) = 1 ∧ carry v (W - 6) = 1 ∧
      v 5 = 3 ∧ q 5 = 8 ∧ h 5 = 16 ∧ p 5 = 12 ∧ g 5 = 4 ∧
      carry h (P - 6) = 0 ∧ carry p (P - 6) = 0)) ∧
  (u 5 = 2 →
    carry u (W - 6) = 0 ∧ carry v (W - 6) = 1 ∧
    v 5 = 4 ∧ q 5 = 10 ∧ h 5 = 9 ∧ p 5 = 9 ∧ g 5 = 9 ∧
    carry q 6 = 1 ∧ carry q (W - 5) = 1 ∧
    carry h (P - 6) = 1 ∧ carry p (P - 6) = 1) ∧
  (g 5 = 9 → GrowingCoupledNineAt W P q h p g 5) ∧
  (g 5 ≤ 4 → NineLowExit P g 5)) := by
  exact Iff.rfl

example
    (L M U b : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (widthA : nextWidth a L = M)
    (mapA : ∀ i, i < M → nextColumns a L i = r i)
    (widthR : nextWidth r M = U)
    (mapR : ∀ i, i < U → nextColumns r M i = u i)
    (hU : 6 ≤ U)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9) (u3 : u 3 = 7)
    (branch :
      (b = 0 ∧ u 4 = 6 ∧ 15 ≤ u 5 ∧ u 5 ≤ 18) ∨
      (b = 1 ∧ u 4 = 9 ∧ u 5 ≤ 4)) :
    u 5 = 0 → carry u (U - 6) = 0 →
      u 6 = 9 ∧ carry u (U - 7) = 0 := by
  exact Direct196Nongrowth.TwoEntryTenZeroObstructionCore.same_3097_zero_six_nine L M U b a r u ha hr widthA mapA widthR mapR hU u0 u1 u2 u3 branch

example
    (W P : Nat) (q h p g u v : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 6 ≤ W)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ i, i < W → nextColumns u W i = v i)
    (vq : ∀ i, i < W → nextColumns v W i = q i)
    (h0 : h 0 = 3) (h1 : h 1 = 4) (h2 : h 2 = 9)
    (h3 : h 3 = 9) (h4 : h 4 = 9)
    (p3 : p 3 = 9) (p4 : p 4 = 9) (band4 : NineBandAt P g 4)
    (q4 : q 4 = 17) (ql5 : carry q 5 = 1) (qb4 : carry q (W - 4) = 1)
    (vl5 : carry v 5 = 1) (vb5 : carry v (W - 5) = 0)
    (ul5 : carry u 5 = 0) (ub5 : carry u (W - 5) = 0)
    (u5upper : u 5 ≤ 2) :
    TenSmallFollowingPorts W P q h p g u v := by
  exact Direct196Nongrowth.TwoEntryTenZeroObstructionCore.same_small_downstream_ports W P q h p g u v ctx hW hu hv cu cv uv vq h0 h1 h2 h3 h4 p3 p4 band4 q4 ql5 qb4 vl5 vb5 ul5 ub5 u5upper

#print axioms Direct196Nongrowth.TwoEntryTenZeroObstructionCore.TenSmallFollowingPorts
#print axioms Direct196Nongrowth.TwoEntryTenZeroObstructionCore.same_3097_zero_six_nine
#print axioms Direct196Nongrowth.TwoEntryTenZeroObstructionCore.same_small_downstream_ports

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenZeroExclusion.TenZeroExcludedAt t W P w d p g ↔
    (TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V))) := by
  exact Iff.rfl

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenZeroExclusion.ActualTenZeroExcludedHistory t P d p g ↔
    (ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g)) := by
  exact Iff.rfl

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g)
    (digits : Output349Digits d P)
    (history : TenThreeExcludedAt t W P w d p g) :
    TenZeroExcludedAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenZeroExclusion.enrich_same_ten_three_zero t W P w d p g ctx digits history

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenZeroExcludedHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenZeroExclusion.retain_same_ten_zero_exclusion t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenZeroExclusion.TenZeroExcludedAt
#print axioms Direct196Nongrowth.TwoEntryActualTenZeroExclusion.ActualTenZeroExcludedHistory
#print axioms Direct196Nongrowth.TwoEntryActualTenZeroExclusion.enrich_same_ten_three_zero
#print axioms Direct196Nongrowth.TwoEntryActualTenZeroExclusion.retain_same_ten_zero_exclusion

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
set_option autoImplicit false
set_option Elab.async false

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (ha : Admissible P g) (hout : carry g P = 1)
    (hguard : Direct196History100.SourceGuard g P)
    (hi : i + 1 < P) (hband : NineBandAt P g i) :
    NineBandAt P g (i + 1) ∨ NineLowExit P g (i + 1) := by
  exact @Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step P g i ha hout hguard hi hband

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    Admissible (nextWidth q L) (nextColumns q L) := by
  exact @NormalizationBridge.admissible_next q L ha

example (L : Nat) (q r : Nat → Nat) (ha : Admissible L q)
    (he : ∀ i, i<L → q i=r i) : Admissible L r := by
  exact @NormalizationBridge.admissible_congr L q r ha he

#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step
#print axioms NormalizationBridge.admissible_next
#print axioms NormalizationBridge.admissible_congr

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore

#print axioms Direct196Nongrowth.TwoEntryTenContinuationTransportCore.FlatNineAt

example (P : Nat) (h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenContinuationTransportCore.FlatNineAt P h p g i ↔
    (h i = 9 ∧ p i = 9 ∧ NineBandAt P g i ∧
  carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 1 ∧
  carry p (i + 1) = 0 ∧ carry p (P - (i + 1)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenContinuationTransportCore.TwoTenAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenContinuationTransportCore.TwoTenAt W P q h p g u v i ↔
    (FlatNineAt P h p g i ∧ u i = 2 ∧ v i = 4 ∧ q i = 10 ∧
  carry u (i + 1) = 0 ∧ carry u (W - (i + 1)) = 0 ∧
  carry v (i + 1) = 0 ∧ carry v (W - (i + 1)) = 1 ∧
  carry q (i + 1) = 1 ∧ carry q (W - i) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenContinuationTransportCore.TwoTenSuccessorAt

example (W P : Nat) (q h p g u v : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryTenContinuationTransportCore.TwoTenSuccessorAt W P q h p g u v j ↔
    (FlatNineAt P h p g j ∧ GrowingCoupledNineAt W P q h p g j ∧
  carry u (j + 1) = 0 ∧ carry u (W - (j + 1)) = 0 ∧
  carry v (j + 1) = 1 ∧
  ((u j = 7 ∧ v j = 14 ∧ q j = 8 ∧
      carry q (j + 1) = 0 ∧ carry q (W - j) = 0 ∧
      carry v (W - (j + 1)) = 0) ∨
    (u j = 9 ∧ v j = 18 ∧ q j = 17 ∧
      carry q (j + 1) = 1 ∧ carry q (W - j) = 1 ∧
      carry v (W - (j + 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenContinuationTransportCore.two_ten_transport

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ j, j < W → nextColumns u W j = v j)
    (vq : ∀ j, j < W → nextColumns v W j = q j)
    (hi : i + 1 < W)
    (state : TwoTenAt W P q h p g u v i) :
    TwoTenAt W P q h p g u v i ∧
    TwoTenSuccessorAt W P q h p g u v (i + 1) ∧
    P ≠ 2 * (i + 1) + 1 ∧ P ≠ 2 * (i + 1) + 2 := by
  exact Direct196Nongrowth.TwoEntryTenContinuationTransportCore.two_ten_transport W P q h p g u v i ctx hu hv cu cv uv vq hi state

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation

#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.RetainedPostReturn

example (W P : Nat) (q h p g : Nat → Nat) (j r : Nat) :
    Direct196Nongrowth.TwoEntryActualTenContinuation.RetainedPostReturn W P q h p g j r ↔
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
            g (r + 1) = g 0 ∧ h (r + 1) + 10 * carry q 1 = q 0 + 1))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.TenContinuationData

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenContinuation.TenContinuationData W P q h p g u v ↔
    ((u 5 = 2 →
    TwoTenAt W P q h p g u v 5 ∧
    TwoTenSuccessorAt W P q h p g u v 6 ∧
    P ≠ 13 ∧ P ≠ 14) ∧
  ∀ k returnIndex, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    FirstGReturn P g (3 + k) returnIndex →
    (u 5 = 1 → (q 5 = 7 ∨ q 5 = 8) →
      k = 2 ∧ FirstGReturn P g 5 returnIndex) ∧
    (u 5 = 2 → 4 ≤ k) ∧
    RetainedPostReturn W P q h p g (3 + k) returnIndex) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.TenContinuationAt

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenContinuation.TenContinuationAt t W P w d p g ↔
    (TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.ActualTenContinuationHistory

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenContinuation.ActualTenContinuationHistory t P d p g ↔
    (ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.enrich_same_ten_continuation

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g)
    (digits : Output349Digits d P)
    (history : TenZeroExcludedAt t W P w d p g) :
    TenContinuationAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenContinuation.enrich_same_ten_continuation t W P w d p g ctx digits history

#print axioms Direct196Nongrowth.TwoEntryActualTenContinuation.retain_same_ten_continuation

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenContinuationHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenContinuation.retain_same_ten_continuation t P d p g ht old fourth start

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore

#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedAlphabet

example (x l b : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedAlphabet x l b ↔
    ((x ≤ 4 ∧ 2 * x + l + b ≤ 9) ∨
  (x = 9 ∧ 1 ≤ l + b) ∨
  (10 ≤ x ∧ x ≤ 14 ∧ 2 * (x - 10) + l + b ≤ 9)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstGReturn

example (P : Nat) (g : Nat → Nat) (j r : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstGReturn P g j r ↔
    (j < r ∧ r < P ∧ carry g r = 0 ∧ carry g (r + 1) = 1 ∧
  10 ≤ g r ∧ ∀ i, j ≤ i → i < r → carry g (i + 1) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.GuardedRColumn P g i ↔
    (let R := nextColumns g P;
  R i ≤ 18 ∧ carry R i ≤ 1 ∧ carry R (P - i) ≤ 1 ∧
  carry R (i + 1) ≤ 1 ∧ carry R (P + 1 - i) ≤ 1 ∧
  carry R (i + 1) = (R i + carry R i) / 10 ∧
  carry R (P + 1 - i) = (R i + carry R (P - i)) / 10 ∧
  LowGuard (R i) (carry R i) (carry R (P - i)) ∧
  GuardedAlphabet (R i) (carry R i) (carry R (P - i))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstReturnColumn

example (P : Nat) (g : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.FirstReturnColumn P g r ↔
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
          2 * (g r + g (r - 1) - 19) + carry R r + carry R (P - r) ≤ 9))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryFirstCarryReturnCore.AllIncomingBalance

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryFirstCarryReturnCore.AllIncomingBalance W P q h p g i ↔
    (CoupledPortTransition P h p g i ∧ GrowingAdjacentTransition W q h i ∧
  g i + 20 * (carry h (i + 1) + carry h (P - i)) +
      10 * (carry p (i + 1) + carry p (P - i)) +
      40 * (carry q (i + 1) + carry q (W - i + 1)) =
    4 * (q i + q (i - 1) + carry q i + carry q (W - i)) +
      2 * (carry h i + carry h (P - 1 - i)) +
      carry p i + carry p (P - 1 - i)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.NextReturnCell

example (P : Nat) (g : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.NextReturnCell P g r ↔
    (let i := r + 1;
  let R := nextColumns g P;
  FirstReturnColumn P g r ∧ g i ≤ 18 ∧
  carry g i = 1 ∧ carry g (P - r) = 1 ∧
  carry g (P - i) ≤ 1 ∧ carry g (P - 1 - i) ≤ 1 ∧
  carry g (i + 1) = (g i + 1) / 10 ∧
  carry g (P - i) = (g i + carry g (P - 1 - i)) / 10 ∧
  R i + 10 * (carry g (i + 1) + 1) =
    g i + g r + 1 + carry g (P - i) ∧
  carry R i = (R r + carry R r) / 10 ∧
  carry R (P - r) = (R i + carry R (P - i)) / 10 ∧
  GuardedRColumn P g i) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineAt

example (P : Nat) (g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.UpperNineAt P g i ↔
    (g i = 9 ∧ carry g i = 1 ∧ carry g (P - 1 - i) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.EighteenNinePFamily

example (P : Nat) (p : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.EighteenNinePFamily P p r ↔
    (let i := r + 1;
  (p r = 8 ∧ carry p r = 1 ∧ carry p (P - 1 - r) = 1 ∧
    carry p i = 0 ∧ carry p (P - 1 - i) = 1 ∧
    (p i = 9 ∨ p i = 14)) ∨
  (p r = 9 ∧ carry p r = 0 ∧ carry p (P - 1 - r) = 0 ∧
    carry p i = 0 ∧ carry p (P - 1 - i) = 1 ∧ p i = 4) ∨
  (p r = 18 ∧ carry p r = 1 ∧ carry p (P - 1 - r) = 1 ∧
    carry p i = 1 ∧ carry p (P - 1 - i) = 0 ∧ p i = 14)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.AdjacentQJoin

example (W P : Nat) (q h p g : Nat → Nat) (r : Nat) :
    Direct196Nongrowth.TwoEntryPostReturnCarryCore.AdjacentQJoin W P q h p g r ↔
    (let _scope := (P, p, g);
  GrowingAdjacentTransition W q h r ∧
  GrowingAdjacentTransition W q h (r + 1) ∧
  h r + 10 * (carry q (r + 1) + carry q (W - r + 1)) +
      q (r + 1) + carry q (r + 1) + carry q (W - 1 - r) =
    h (r + 1) + 10 * (carry q (r + 2) + carry q (W - r)) +
      q (r - 1) + carry q r + carry q (W - r)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryPostReturnCarryCore.same_post_return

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

#print axioms Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_state_not_at_center

example
    (P : Nat) (g : Nat → Nat) (i : Nat)
    (hcenter : P = 2 * i + 1 ∨ P = 2 * i + 2)
    (hstate : NineBandAt P g i) : False := by
  exact Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_state_not_at_center P g i hcenter hstate

/- SOURCE_ONLY_UNCOMPILED. Complete imported declarations: 11; explicit arguments: 119; full definition bodies: 4. -/
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
set_option autoImplicit false
set_option Elab.async false

example (L W : Nat) (a r u v q : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.GrowingAncestralHistory L W a r u v q ↔
    (W = L + 1 ∧ Admissible L a ∧ carry a L = 1 ∧
  (∀ i, i < W → nextColumns a L i = r i) ∧
  ThreeNongrowingHistory W r u v q) := by
  exact Iff.rfl

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.TenHighPhaseAt L W P a r u v q h p g i ↔
    (TwoTenSuccessorAt W P q h p g u v i ∧ q i = 17 ∧
  ((a i = 14 ∧ carry a (i + 1) = 1 ∧
      r i = 4 ∧ carry r (i + 1) = 0 ∧
      carry r (W - (i + 1)) = 0) ∨
    (a i = 9 ∧ carry a (i + 1) = 0 ∧
      carry a (L - (i + 1)) = 1 ∧
      r i = 9 ∧ carry r (i + 1) = 1 ∧
      carry r (W - (i + 1)) = 0))) := by
  exact Iff.rfl

example
    (L W : Nat) (a r u v q : Nat → Nat) (i : Nat)
    (history : GrowingAncestralHistory L W a r u v q)
    (room : i + 1 < L)
    (a13 : a i = 13) (ca : carry a (i + 1) = 1)
    (ba : carry a (L - i) = 1)
    (cr : carry r (i + 1) = 0)
    (br : carry r (W - (i + 1)) = 0)
    (cu : carry u (i + 1) = 0)
    (bu : carry u (W - (i + 1)) = 0)
    (bv : carry v (W - (i + 1)) = 0) : False := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.source_thirteen_cannot_enter_low_v L W a r u v q i history room a13 ca ba cr br cu bu bv

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (i : Nat)
    (history : GrowingAncestralHistory L W a r u v q)
    (positive : 0 < i) (room : i + 1 < L)
    (previousA : a (i - 1) = 9)
    (ca : carry a i = 0) (ba : carry a (L - i) = 1)
    (cr : carry r i = 1) (br : carry r (W - i) = 0)
    (state : TwoTenSuccessorAt W P q h p g u v i) :
    TenHighPhaseAt L W P a r u v q h p g i := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.two_ten_successor_high L W P a r u v q h p g i history positive room previousA ca ba cr br state

example (f : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.IntervalSum f s =
    (fun
      | 0 => 0
      | n + 1 => IntervalSum f s n + f (s + n)) := by
  funext n
  cases n <;> rfl

example
    (f : Nat → Nat) (s m n : Nat) :
    IntervalSum f s (m + n) =
      IntervalSum f s m + IntervalSum f (s + m) n := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.interval_sum_append f s m n

example
    (f : Nat → Nat) (s n value : Nat)
    (equal : ∀ j, j < n → f (s + j) = value) :
    IntervalSum f s n = value * n := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.interval_sum_constant f s n value equal

example (W P : Nat) (r u v q h p g : Nat → Nat) (s n : Nat) :
    Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.AncestralIntervalBalance W P r u v q h p g s n ↔
    ((∀ j, j ≤ n →
    AncestralColumnBalance W P r u v q h p g (s + j)) ∧
  IntervalSum g s (n + 1) +
      10 * IntervalSum (AncestralOut W P r u v q h p) s (n + 1) =
    32 * (r (s - 1) + r (s + n) + 2 * IntervalSum r s n) +
      IntervalSum (AncestralIn W P r u v q h p) s (n + 1)) := by
  exact Iff.rfl

example
    (W P : Nat) (r u v q h p g : Nat → Nat) (s n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W r u v q)
    (positive : 0 < s) (room : s + n < W) :
    AncestralIntervalBalance W P r u v q h p g s n := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.ancestral_interval_balance W P r u v q h p g s n ctx history positive room

example
    (P : Nat) (g : Nat → Nat) (s n : Nat)
    (positive : 0 < P)
    (left : s ≤ (P - 1) / 2)
    (before : ∀ j, j < n → NineBandAt P g (s + j)) :
    s + n ≤ (P - 1) / 2 := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.existing_nine_interval_before_center P g s n positive left before

example
    (W P : Nat) (r u v q h p g : Nat → Nat) (s n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W r u v q)
    (positive : 0 < s) (room : s + n < W)
    (exited : GrowingCoupledLowExit W P q h p g (s + n))
    (before : ∀ j, j < n →
      GrowingCoupledNineAt W P q h p g (s + j)) :
    GrowingCoupledLowExit W P q h p g (s + n) ∧
    AncestralIntervalBalance W P r u v q h p g s n ∧
    9 * n + g (s + n) +
        10 * IntervalSum (AncestralOut W P r u v q h p) s (n + 1) =
      32 * (r (s - 1) + r (s + n) + 2 * IntervalSum r s n) +
        IntervalSum (AncestralIn W P r u v q h p) s (n + 1) := by
  exact Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.ancestral_existing_exit_balance W P r u v q h p g s n ctx history positive room exited before

#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.GrowingAncestralHistory
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.TenHighPhaseAt
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.source_thirteen_cannot_enter_low_v
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.two_ten_successor_high
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.IntervalSum
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.interval_sum_append
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.interval_sum_constant
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.AncestralIntervalBalance
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.ancestral_interval_balance
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.existing_nine_interval_before_center
#print axioms Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.ancestral_existing_exit_balance

/- SOURCE_ONLY_UNCOMPILED. Complete imported declarations: 5; explicit arguments: 41; full definition bodies: 3. -/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenShiftedPhase.TenShiftedIntervalData L W P a r u v q h p g ↔
    (GrowingAncestralHistory L W a r u v q ∧
  (u 5 = 2 → TenHighPhaseAt L W P a r u v q h p g 6) ∧
  (∀ s n, 0 < s → s + n < W →
    AncestralIntervalBalance W P r u v q h p g s n) ∧
  ∀ k returnIndex, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    FirstGReturn P g (3 + k) returnIndex →
    3 + k ≤ (P - 1) / 2 ∧
    FirstGReturn P g (3 + k) returnIndex ∧
    RetainedPostReturn W P q h p g (3 + k) returnIndex ∧
    (u 5 = 2 →
      4 ≤ k ∧ AncestralIntervalBalance W P r u v q h p g 6 (k - 3) ∧
      9 * (k - 3) + g (3 + k) +
          10 * IntervalSum (AncestralOut W P r u v q h p) 6 (k - 2) =
        32 * (11 + r (3 + k) + 2 * IntervalSum r 6 (k - 3)) +
          IntervalSum (AncestralIn W P r u v q h p) 6 (k - 2))) := by
  exact Iff.rfl

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenShiftedPhase.TenShiftedPhaseAt t W P w d p g ↔
    (TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)) := by
  exact Iff.rfl

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenShiftedPhase.ActualTenShiftedPhaseHistory t P d p g ↔
    (ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)) := by
  exact Iff.rfl

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g)
    (history : TenContinuationAt t W P w d p g) :
    TenShiftedPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenShiftedPhase.enrich_same_ten_shifted_phase t W P w d p g ctx history

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenShiftedPhaseHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenShiftedPhase.retain_same_ten_shifted_phase t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenShiftedPhase.TenShiftedIntervalData
#print axioms Direct196Nongrowth.TwoEntryActualTenShiftedPhase.TenShiftedPhaseAt
#print axioms Direct196Nongrowth.TwoEntryActualTenShiftedPhase.ActualTenShiftedPhaseHistory
#print axioms Direct196Nongrowth.TwoEntryActualTenShiftedPhase.enrich_same_ten_shifted_phase
#print axioms Direct196Nongrowth.TwoEntryActualTenShiftedPhase.retain_same_ten_shifted_phase

/- SOURCE_ONLY_UNCOMPILED. Complete imported declarations: 13; explicit arguments: 122; full definition bodies: 8. -/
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
    (4 * carry a i + 2 * carry u i + carry v i) := by
  exact rfl

example (W : Nat) (a u v q : Nat → Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ThreeNongrowingHistory W a u v q ↔
    (Admissible W a ∧ Admissible W u ∧ Admissible W v ∧ Admissible W q ∧
  carry a W = 0 ∧ carry u W = 0 ∧ carry v W = 0 ∧
  (∀ i, i < W → nextColumns a W i = u i) ∧
  (∀ i, i < W → nextColumns u W i = v i) ∧
  (∀ i, i < W → nextColumns v W i = q i)) := by
  exact Iff.rfl

example (W : Nat) (a u v q : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.UpstreamColumnBalance W a u v q i ↔
    (q i + 10 * (WeightedCut a u v (i + 1) + WeightedCut a u v (W - i)) =
    8 * a i + WeightedCut a u v i + WeightedCut a u v (W - 1 - i)) := by
  exact Iff.rfl

example (W P : Nat) (a u v q h p : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralIn W P a u v q h p i =
    (4 * (WeightedCut a u v i + WeightedCut a u v (W - 1 - i) +
    WeightedCut a u v (i - 1) + WeightedCut a u v (W - i)) +
  4 * (carry q i + carry q (W - i)) +
  2 * (carry h i + carry h (P - 1 - i)) +
  carry p i + carry p (P - 1 - i)) := by
  exact rfl

example (W P : Nat) (a u v q h p : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralOut W P a u v q h p i =
    (4 * (WeightedCut a u v (i + 1) + WeightedCut a u v (W - i) +
    WeightedCut a u v i + WeightedCut a u v (W - i + 1)) +
  4 * (carry q (i + 1) + carry q (W - i + 1)) +
  2 * (carry h (i + 1) + carry h (P - i)) +
  carry p (i + 1) + carry p (P - i)) := by
  exact rfl

example (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralColumnBalance W P a u v q h p g i ↔
    (UpstreamColumnBalance W a u v q i ∧
  UpstreamColumnBalance W a u v q (i - 1) ∧
  AllIncomingBalance W P q h p g i ∧
  AncestralIn W P a u v q h p i ≤ 126 ∧
  AncestralOut W P a u v q h p i ≤ 126 ∧
  g i + 10 * AncestralOut W P a u v q h p i =
    32 * (a i + a (i - 1)) + AncestralIn W P a u v q h p i) := by
  exact Iff.rfl

example (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AdjacentAncestralBalance W P a u v q h p g i ↔
    (AncestralColumnBalance W P a u v q h p g i ∧
  AncestralColumnBalance W P a u v q h p g (i + 1) ∧
  32 * a (i + 1) + AncestralIn W P a u v q h p (i + 1) +
      10 * AncestralOut W P a u v q h p i + g i =
    32 * a (i - 1) + AncestralIn W P a u v q h p i +
      10 * AncestralOut W P a u v q h p (i + 1) + g (i + 1)) := by
  exact Iff.rfl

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
        10 * AncestralOut W P a u v q h p (r + 1))) := by
  exact Iff.rfl

example
    (W : Nat) (a u v q : Nat → Nat) (i : Nat)
    (history : ThreeNongrowingHistory W a u v q) (hi : i ≤ W) :
    WeightedCut a u v i ≤ 7 := by
  exact Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.weighted_cut_bound W a u v q i history hi

example
    (W : Nat) (a u v q : Nat → Nat) (i : Nat)
    (history : ThreeNongrowingHistory W a u v q) (hi : i < W) :
    UpstreamColumnBalance W a u v q i := by
  exact Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.upstream_column_balance W a u v q i history hi

example
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hi0 : 0 < i) (hi : i < W) :
    AncestralColumnBalance W P a u v q h p g i := by
  exact Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ancestral_column_balance W P a u v q h p g i ctx history hi0 hi

example
    (W P : Nat) (a u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hi0 : 0 < i) (hi : i + 1 < W) :
    AdjacentAncestralBalance W P a u v q h p g i := by
  exact Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.adjacent_ancestral_balance W P a u v q h p g i ctx history hi0 hi

example
    (W P : Nat) (a u v q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W a u v q)
    (hj : j < P) (exited : GrowingCoupledLowExit W P q h p g j) :
    GrowingCoupledLowExit W P q h p g j ∧
      ∃ r, AncestralReturnData W P a u v q h p g j r := by
  exact Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.same_ancestral_return W P a u v q h p g j ctx history hj exited

#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.WeightedCut
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ThreeNongrowingHistory
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.UpstreamColumnBalance
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralIn
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralOut
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralColumnBalance
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AdjacentAncestralBalance
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.AncestralReturnData
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.weighted_cut_bound
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.upstream_column_balance
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.ancestral_column_balance
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.adjacent_ancestral_balance
#print axioms Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore.same_ancestral_return

/- SOURCE_ONLY_UNCOMPILED. Complete public imports: 14; explicit arguments: 186; full bodies: 5. -/
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
set_option autoImplicit false
set_option Elab.async false

example (r u v q h p : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.LowAncestralCut r u v q h p i =
    (4 * (WeightedCut r u v i + WeightedCut r u v (i - 1)) +
    4 * carry q i + 2 * carry h i + carry p i) := by
  exact rfl

example (W P : Nat) (r u v q h p : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ReflectedAncestralCut W P r u v q h p i =
    (4 * (WeightedCut r u v (W - 1 - i) + WeightedCut r u v (W - i)) +
    4 * carry q (W - i) +
    2 * carry h (P - 1 - i) + carry p (P - 1 - i)) := by
  exact rfl

example
    (W P : Nat) (r u v q h p : Nat → Nat) (i : Nat) :
    AncestralIn W P r u v q h p i =
      LowAncestralCut r u v q h p i +
        ReflectedAncestralCut W P r u v q h p i := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_in_boundary W P r u v q h p i

example
    (W P : Nat) (r u v q h p : Nat → Nat) (i : Nat)
    (width : P = W + 1) (positive : 0 < i) (room : i < W) :
    AncestralOut W P r u v q h p i =
      LowAncestralCut r u v q h p (i + 1) +
        ReflectedAncestralCut W P r u v q h p (i - 1) := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_out_boundary W P r u v q h p i width positive room

example
    (W P : Nat) (r u v q h p : Nat → Nat) (s n : Nat)
    (width : P = W + 1) (positive : 0 < s) (room : s + n < W) :
    IntervalSum (AncestralIn W P r u v q h p) s (n + 1) +
        LowAncestralCut r u v q h p (s + n + 1) +
        ReflectedAncestralCut W P r u v q h p (s - 1) =
      IntervalSum (AncestralOut W P r u v q h p) s (n + 1) +
        LowAncestralCut r u v q h p s +
        ReflectedAncestralCut W P r u v q h p (s + n) := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_boundary_telescope W P r u v q h p s n width positive room

example (W P : Nat) (r u v q h p g : Nat → Nat) (s n : Nat) :
    Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.AncestralBoundaryInterval W P r u v q h p g s n ↔
    (AncestralIntervalBalance W P r u v q h p g s n ∧
  IntervalSum (AncestralIn W P r u v q h p) s (n + 1) +
      LowAncestralCut r u v q h p (s + n + 1) +
      ReflectedAncestralCut W P r u v q h p (s - 1) =
    IntervalSum (AncestralOut W P r u v q h p) s (n + 1) +
      LowAncestralCut r u v q h p s +
      ReflectedAncestralCut W P r u v q h p (s + n) ∧
  IntervalSum g s (n + 1) +
      9 * IntervalSum (AncestralOut W P r u v q h p) s (n + 1) +
      LowAncestralCut r u v q h p (s + n + 1) +
      ReflectedAncestralCut W P r u v q h p (s - 1) =
    32 * (r (s - 1) + r (s + n) + 2 * IntervalSum r s n) +
      LowAncestralCut r u v q h p s +
      ReflectedAncestralCut W P r u v q h p (s + n)) := by
  exact Iff.rfl

example
    (W P : Nat) (r u v q h p g : Nat → Nat) (s n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : ThreeNongrowingHistory W r u v q)
    (positive : 0 < s) (room : s + n < W) :
    AncestralBoundaryInterval W P r u v q h p g s n := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_boundary_interval W P r u v q h p g s n ctx history positive room

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.HighPhaseBoundary L W P a r u v q h p g i ↔
    (TenHighPhaseAt L W P a r u v q h p g i ∧
  carry r i = 1 ∧ carry r (W - i) = 0 ∧
  carry u i = 0 ∧ carry u (W - i) = 0 ∧
  carry v i = 0 ∧ carry v (W - i) = 1 ∧
  r i = 4 + 5 * carry r (i + 1) ∧
  LowAncestralCut r u v q h p (i + 1) =
    24 + 16 * carry r (i + 1) ∧
  ReflectedAncestralCut W P r u v q h p i = 15) := by
  exact Iff.rfl

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (i : Nat)
    (history : GrowingAncestralHistory L W a r u v q)
    (room : i < W)
    (state : TenHighPhaseAt L W P a r u v q h p g i) :
    HighPhaseBoundary L W P a r u v q h p g i := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_phase_boundary L W P a r u v q h p g i history room state

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (i n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : GrowingAncestralHistory L W a r u v q)
    (state : TenHighPhaseAt L W P a r u v q h p g i)
    (room : i + 1 + n < W)
    (exited : GrowingCoupledLowExit W P q h p g (i + 1 + n))
    (before : ∀ j, j < n →
      GrowingCoupledNineAt W P q h p g (i + 1 + j)) :
    HighPhaseBoundary L W P a r u v q h p g i ∧
    GrowingCoupledLowExit W P q h p g (i + 1 + n) ∧
    AncestralBoundaryInterval W P r u v q h p g (i + 1) n ∧
    9 * n + g (i + 1 + n) +
        9 * IntervalSum (AncestralOut W P r u v q h p) (i + 1) (n + 1) +
        LowAncestralCut r u v q h p (i + 1 + n + 1) =
      32 * (4 + r (i + 1 + n) + 2 * IntervalSum r (i + 1) n) +
        176 * carry r (i + 1) + 9 +
        ReflectedAncestralCut W P r u v q h p (i + 1 + n) := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_phase_existing_exit_boundary L W P a r u v q h p g i n ctx history state room exited before

example (L W P : Nat) (a r u v q h p : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.HighFourteenFollowing L W P a r u v q h p j ↔
    (a j = 9 ∧ carry a (j + 1) = 1 ∧
  carry a (L - j) = 0 ∧ carry a (L - (j + 1)) = 0 ∧
  r j = 4 ∧ carry r (j + 1) = 0 ∧ carry r (W - (j + 1)) = 1 ∧
  u j = 9 ∧ carry u (j + 1) = 0 ∧ carry u (W - (j + 1)) = 0 ∧
  v j = 18 ∧ carry v (j + 1) = 1 ∧ carry v (W - (j + 1)) = 1 ∧
  q j = 18 ∧ carry q (j + 1) = 1 ∧ carry q (W - j) = 1 ∧
  h j = 17 ∧ carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 0 ∧
  p j = 14 ∧ carry p (j + 1) = 1 ∧ carry p (P - (j + 1)) = 1) := by
  exact Iff.rfl

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : GrowingAncestralHistory L W a r u v q)
    (state : TenHighPhaseAt L W P a r u v q h p g i)
    (room : i + 2 < L)
    (zero : carry r (i + 1) = 0)
    (next : GrowingCoupledNineAt W P q h p g (i + 1)) :
    HighFourteenFollowing L W P a r u v q h p (i + 1) := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_fourteen_nine_following L W P a r u v q h p g i ctx history state room zero next

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (following : HighFourteenFollowing L W P a r u v q h p j)
    (room : j + 1 < W) :
    (GrowingCoupledNineAt W P q h p g (j + 1) → False) ∧
    (GrowingCoupledLowExit W P q h p g (j + 1) →
      h (j + 1) = 9 ∧ p (j + 1) = 9 ∧ g (j + 1) = 0) := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_fourteen_following_exit L W P a r u v q h p g j ctx following room

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (i n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (history : GrowingAncestralHistory L W a r u v q)
    (state : TenHighPhaseAt L W P a r u v q h p g i)
    (room : i + 2 < L)
    (zero : carry r (i + 1) = 0)
    (exited : GrowingCoupledLowExit W P q h p g (i + 1 + n))
    (before : ∀ j, j < n →
      GrowingCoupledNineAt W P q h p g (i + 1 + j)) :
    GrowingCoupledLowExit W P q h p g (i + 1 + n) ∧
    n ≤ 1 ∧
    (n = 1 → h (i + 2) = 9 ∧ p (i + 2) = 9 ∧ g (i + 2) = 0) := by
  exact Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_fourteen_existing_exit_bound L W P a r u v q h p g i n ctx history state room zero exited before

#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.LowAncestralCut
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ReflectedAncestralCut
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_in_boundary
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_out_boundary
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_boundary_telescope
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.AncestralBoundaryInterval
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.ancestral_boundary_interval
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.HighPhaseBoundary
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_phase_boundary
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_phase_existing_exit_boundary
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.HighFourteenFollowing
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_fourteen_nine_following
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_fourteen_following_exit
#print axioms Direct196Nongrowth.TwoEntryTenBoundaryTransportCore.high_fourteen_existing_exit_bound

/- SOURCE_ONLY_UNCOMPILED. Complete public imports: 5; explicit arguments: 41; full bodies: 3. -/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.TenBoundaryData L W P a r u v q h p g ↔
    (TenShiftedIntervalData L W P a r u v q h p g ∧
  (∀ s n, 0 < s → s + n < W →
    AncestralBoundaryInterval W P r u v q h p g s n) ∧
  (u 5 = 2 → HighPhaseBoundary L W P a r u v q h p g 6) ∧
  ∀ k returnIndex, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    FirstGReturn P g (3 + k) returnIndex →
    FirstGReturn P g (3 + k) returnIndex ∧
    RetainedPostReturn W P q h p g (3 + k) returnIndex ∧
    (u 5 = 2 →
      4 ≤ k ∧
      HighPhaseBoundary L W P a r u v q h p g 6 ∧
      AncestralBoundaryInterval W P r u v q h p g 7 (k - 4) ∧
      9 * (k - 4) + g (3 + k) +
          9 * IntervalSum (AncestralOut W P r u v q h p) 7 (k - 3) +
          LowAncestralCut r u v q h p (4 + k) =
        32 * (4 + r (3 + k) + 2 * IntervalSum r 7 (k - 4)) +
          176 * carry r 7 + 9 +
          ReflectedAncestralCut W P r u v q h p (3 + k) ∧
      (carry r 7 = 0 →
        k ≤ 5 ∧ (k = 5 → h 8 = 9 ∧ p 8 = 9 ∧ g 8 = 0)) ∧
      (6 ≤ k →
        a 6 = 9 ∧ r 6 = 9 ∧ carry r 7 = 1 ∧
        carry a 7 = 0 ∧ carry a (L - 7) = 1) ∧
      ((returnIndex < W ∧
          AncestralBoundaryInterval W P r u v q h p g 7 (returnIndex - 7)) ∨
        (returnIndex = W ∧
          AncestralBoundaryInterval W P r u v q h p g 7 (W - 8))))) := by
  exact Iff.rfl

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.TenBoundaryPhaseAt t W P w d p g ↔
    (TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)) := by
  exact Iff.rfl

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.ActualTenBoundaryHistory t P d p g ↔
    (ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)) := by
  exact Iff.rfl

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g)
    (history : TenShiftedPhaseAt t W P w d p g) :
    TenBoundaryPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.enrich_same_ten_boundary t W P w d p g ctx history

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenBoundaryHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.retain_same_ten_boundary t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.TenBoundaryData
#print axioms Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.TenBoundaryPhaseAt
#print axioms Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.ActualTenBoundaryHistory
#print axioms Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.enrich_same_ten_boundary
#print axioms Direct196Nongrowth.TwoEntryActualTenBoundaryTransport.retain_same_ten_boundary

/- Four additional exact imported declarations. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
set_option autoImplicit false
set_option Elab.async false

example (P : Nat) (h p g : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledLowExit P h p g j ↔
    (NineLowExit P g j ∧ CoupledPortTransition P h p g j ∧
  carry p (j + 1) = carry p (P - j) ∧
  (carry h (j + 1) = carry h (P - j) ∨
    (h j = 9 ∧ p j = 9 ∧ g j = 0 ∧
      carry h j + carry h (P - 1 - j) = 1 ∧
      carry p j = 1 ∧ carry p (P - 1 - j) = 1 ∧
      carry h (j + 1) ≠ carry h (P - j)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledLowExit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
set_option autoImplicit false
set_option Elab.async false

example
    (P : Nat) (h p g : Nat → Nat) (j : Nat)
    (ctx : SameCoupledContext P h p g) (hj : j < P)
    (exited : NineLowExit P g j) :
    CoupledLowExit P h p g j := by
  exact Direct196Nongrowth.TwoEntryCoupledNineBandCore.low_exit_coupled P h p g j ctx hj exited

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.low_exit_coupled

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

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
       q i + q (i - 1) + carry q i + carry q (W - i) = 29)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.GrowingCoupledLowExit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hi0 : 0 < i) (hi : i < W)
    (old : CoupledLowExit P h p g i) :
    GrowingCoupledLowExit W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_low_exit W P q h p g i ctx hi0 hi old

#print axioms Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.growing_low_exit


/- Selected new public declarations. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntryPorts L W P a r u v q h p g ↔
    (h 0 = 3 ∧ h 1 = 4 ∧ h 2 = 9 ∧ h 3 = 9 ∧ h 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 4 = 9 ∧
  q 4 = 8 ∧ carry q 5 = 0 ∧ carry q (W - 4) = 0 ∧
  carry r 6 = 0 ∧ carry r (W - 5) = 0 ∧
  7 ≤ r 5 ∧ r 5 ≤ 9 ∧
  u 5 = 2 * r 5 + carry r (W - 6) ∧ 15 ≤ u 5 ∧ u 5 ≤ 18 ∧
  carry u 5 = 0 ∧ carry u (W - 5) = 1 ∧
  carry v 5 = 1 ∧ carry v (W - 5) = 1 ∧
  ((a 5 = r 5 ∧ carry a 6 = 0 ∧ carry a (L - 5) = 0) ∨
    (a 5 = r 5 + 9 ∧ carry a 6 = 1 ∧ carry a (L - 5) = 1)) ∧
  NineBandAt P g 4) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntryPorts

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntrySystem L W P a r u v q h p g ↔
    (8 < L ∧ W = L + 1 ∧
  SameGrowingCoupledContext W P q h p g ∧
  Admissible L a ∧ Admissible W r ∧ Admissible W u ∧ Admissible W v ∧
  carry a L = 1 ∧ carry r W = 0 ∧ carry u W = 0 ∧ carry v W = 0 ∧
  (∀ i, i < W → nextColumns a L i = r i) ∧
  (∀ i, i < W → nextColumns r W i = u i) ∧
  (∀ i, i < W → nextColumns u W i = v i) ∧
  (∀ i, i < W → nextColumns v W i = q i) ∧
  EightEntryPorts L W P a r u v q h p g) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntrySystem

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightFifthCases W P u v q h p g ↔
    ((u 5 = 15 ∧ q 5 = 1 ∧ h 5 = 9 ∧ p 5 = 9 ∧ g 5 = 9 ∧
    carry q 6 = 0 ∧ carry q (W - 5) = 0 ∧
    carry u (W - 6) = 0 ∧ carry v (W - 6) = 0 ∧
    GrowingCoupledNineAt W P q h p g 5 ∧
    GrowingCoupledNineAt W P q h p g 6 ∧ h 6 = 9 ∧ p 6 = 9 ∧ g 6 = 9 ∧
    ((q 6 = 8 ∧ carry q 7 = 0 ∧ carry q (W - 6) = 0) ∨
      (q 6 = 17 ∧ carry q 7 = 1 ∧ carry q (W - 6) = 1))) ∨
  (u 5 = 16 ∧
    ((q 5 = 7 ∧ h 5 = 15 ∧ p 5 = 10 + carry h (P - 6) ∧
        g 5 = 2 * carry h (P - 6) + carry p (P - 6) ∧ g 5 ≤ 3) ∨
      (q 5 = 8 ∧ h 5 = 16 ∧ p 5 = 12 ∧ g 5 = 4 ∧
        carry h (P - 6) = 0 ∧ carry p (P - 6) = 0)) ∧
    GrowingCoupledLowExit W P q h p g 5) ∨
  (u 5 = 17 ∧ q 5 = 10 ∧ h 5 = 9 ∧ p 5 = 9 ∧ g 5 = 9 ∧
    carry q 6 = 1 ∧ carry q (W - 5) = 1 ∧
    GrowingCoupledNineAt W P q h p g 5 ∧
    GrowingCoupledNineAt W P q h p g 6 ∧ h 6 = 9 ∧ p 6 = 9 ∧ g 6 = 9 ∧
    ((q 6 = 8 ∧ carry q 7 = 0 ∧ carry q (W - 6) = 0) ∨
      (q 6 = 17 ∧ carry q 7 = 1 ∧ carry q (W - 6) = 1))) ∨
  (u 5 = 18 ∧ q 5 = 16 ∧ h 5 = 15 ∧
    p 5 = 10 + carry h (P - 6) ∧
    g 5 = 2 * carry h (P - 6) + carry p (P - 6) ∧ g 5 ≤ 3 ∧
    GrowingCoupledLowExit W P q h p g 5)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightFifthCases

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightFirstExitData W P u v q h p g ↔
    (15 ≤ u 5 ∧ EightFifthCases W P u v q h p g ∧
  ∀ k, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    (k = 2 ∧ (u 5 = 16 ∨ u 5 = 18)) ∨
      (4 ≤ k ∧ (u 5 = 15 ∨ u 5 = 17))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightFirstExitData

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (fifteen : u 5 = 15) :
    (u 5 = 15 ∧ q 5 = 1 ∧ h 5 = 9 ∧ p 5 = 9 ∧ g 5 = 9 ∧
    carry q 6 = 0 ∧ carry q (W - 5) = 0 ∧
    carry u (W - 6) = 0 ∧ carry v (W - 6) = 0 ∧
    GrowingCoupledNineAt W P q h p g 5 ∧
    GrowingCoupledNineAt W P q h p g 6 ∧ h 6 = 9 ∧ p 6 = 9 ∧ g 6 = 9 ∧
    ((q 6 = 8 ∧ carry q 7 = 0 ∧ carry q (W - 6) = 0) ∨
      (q 6 = 17 ∧ carry q 7 = 1 ∧ carry q (W - 6) = 1))) := by
  exact Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_fifteen_open L W P a r u v q h p g system fifteen

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_fifteen_open

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g) :
    15 ≤ u 5 ∧ EightFifthCases W P u v q h p g := by
  exact Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_fifth_cases L W P a r u v q h p g system

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_fifth_cases

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (k : Nat) (positive : 1 ≤ k)
    (exited : GrowingCoupledLowExit W P q h p g (3 + k))
    (before : ∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) :
    (k = 2 ∧ (u 5 = 16 ∨ u 5 = 18)) ∨ (4 ≤ k ∧ (u 5 = 15 ∨ u 5 = 17)) := by
  exact Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_existing_exit L W P a r u v q h p g system k positive exited before

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_existing_exit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g) :
    EightFirstExitData W P u v q h p g := by
  exact Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_first_exit_data L W P a r u v q h p g system

#print axioms Direct196Nongrowth.TwoEntryTenEightFirstExitCore.eight_entry_first_exit_data

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightFirstExit.TenEightPhaseAt t W P w d p g ↔
    (TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightFirstExit.TenEightPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightFirstExit.ActualTenEightHistory t P d p g ↔
    (ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightFirstExit.ActualTenEightHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g)
    (digits : Output349Digits d P)
    (history : TenBoundaryPhaseAt t W P w d p g) :
    TenEightPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightFirstExit.enrich_same_ten_eight t W P w d p g ctx digits history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightFirstExit.enrich_same_ten_eight

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightFirstExit.retain_same_ten_eight t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightFirstExit.retain_same_ten_eight



/- Additive current public type/body/axiom requests. -/
/- Full literal type/body requests. SOURCE_ONLY_UNCOMPILED. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.EightAcceptedIncoming L a b ↔
    (Admissible L b ∧ carry b L = 0 ∧
  (∀ i, i < L → nextColumns b L i = a i) ∧
  b 0 = 5 ∧ b 1 = 9 ∧ b 2 = 4 ∧ b 3 = 16 ∧ a 3 = 12

/- Literal private cell utilities from the corrected first-exit source. -/) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.EightAcceptedIncoming

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L : Nat) (a b : Nat → Nat)
    (room : 4 < L) (incoming : EightAcceptedIncoming L a b) :
    carry b 4 = 1 ∧ carry b (L - 4) = 0 ∧ a 4 ≠ 0 := by
  exact Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.accepted_incoming_fourth_nonzero L a b room incoming

#print axioms Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.accepted_incoming_fourth_nonzero

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (joined : GrowingTenJoin L 0 a r u)
    (incoming : EightAcceptedIncoming L a b) :
    EightEntrySystem L W P a r u v q h p g ∧
    GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧
    carry b 4 = 1 ∧ carry b (L - 4) = 0 ∧
    a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
    a 5 = r 5 + 9 ∧ carry a 6 = 1 ∧ carry a (L - 5) = 1 ∧
    16 ≤ a 5 ∧ a 5 ≤ 18 ∧
    (u 5 = 15 → r 5 = 7 ∧ a 5 = 16) := by
  exact Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.eight_entry_accepted_high_fifth L W P a r u v q h p g b system joined incoming

#print axioms Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts.eight_entry_accepted_high_fifth

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.TenEightAcceptedPhaseAt t W P w d p g ↔
    (TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.TenEightAcceptedPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.ActualTenEightAcceptedHistory t P d p g ↔
    (ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.ActualTenEightAcceptedHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightPhaseAt t W P w d p g) :
    TenEightAcceptedPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.enrich_same_ten_eight_accepted t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.enrich_same_ten_eight_accepted

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightAcceptedHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.retain_same_ten_eight_accepted t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors.retain_same_ten_eight_accepted



/- Exact additional imported definitions and theorem types. -/
/- Full literal type/body requests. SOURCE_ONLY_UNCOMPILED. -/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
set_option autoImplicit false
set_option Elab.async false

example
    (t M L : Nat) (r a : Nat → Nat)
    (hM : 7 ≤ M)
    (hr : Canonical (orbit 196 t) r M)
    (ha : Canonical (orbit 196 (t - 1)) a L)
    (rowPrefix : wordPrefix (columnSum r M) 4 = [1,10,9,3]) :
    8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] := by
  exact Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore.same_actual_one_ten_predecessor t M L r a hM hr ha rowPrefix

#print axioms Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore.same_actual_one_ten_predecessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false

example (t L z u v : Nat) (d : Nat → Nat) :
    Actual196FourteenSourceEighteenZeroReturn.TenEighteenToFourteenHistory t L z u v d ↔
    (u = 1 ∧ v = 1 ∧ 8 ≤ L ∧
  ∃ e K, SameNongrowingFourStep t L d e K
      [10,18,9*u,2+z+9*v] [5,9,4*u,10*u+(2+z+9*v)/2] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H
      [5,9,4*u,10*u+(2+z+9*v)/2] [2,14,11,17]) := by
  exact Iff.rfl

#print axioms Actual196FourteenSourceEighteenZeroReturn.TenEighteenToFourteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false

example
    (t L z u v : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hz : z < 2) (hu : u < 2) (hv : v < 2) (huv : u ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,18,9*u,2+z+9*v]) :
    TenEighteenToFourteenHistory t L z u v d := by
  exact Actual196FourteenSourceEighteenZeroReturn.actual_ten_eighteen_to_fourteen t L z u v d hL hz hu hv huv hd hp

#print axioms Actual196FourteenSourceEighteenZeroReturn.actual_ten_eighteen_to_fourteen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d e : Nat → Nat) (K : Nat) (p s : List Nat) :
    Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep t L d e K p s ↔
    (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum d L) 4 = p ∧
    wordPrefix (columnSum e K) 4 = s ∧
    NoOverflow p (wordPrefix (columnSum e K) 4) 0 0) := by
  exact Iff.rfl

#print axioms Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep



/- Additive SAME-record q6=17 port and first-exit consequences. -/
/- Full literal type/body requests. SOURCE_ONLY_UNCOMPILED. -/
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts.EightFifteenSeventeenPorts L W P a r u v q h p g ↔
    (a 5 = 16 ∧ a 6 = 4 ∧ a 7 = 9 ∧
  carry a 7 = 0 ∧ carry a (L - 6) = 0 ∧
  carry a 8 = 0 ∧ carry a (L - 7) = 1 ∧ carry a (L - 8) = 1 ∧
  r 6 = 11 ∧ r 7 = 14 ∧ carry r 7 = 1 ∧
  carry r (W - 7) = 1 ∧ carry r 8 = 1 ∧ carry r (W - 8) = 0 ∧
  u 6 = 3 ∧ u 7 = 9 ∧ carry u 7 = 0 ∧ carry u (W - 7) = 1 ∧
  v 6 = 8 ∧ v 7 = 9 ∧ carry v 7 = 0 ∧ carry v (W - 7) = 0 ∧
  q 7 = 18 ∧ h 7 = 17 ∧ p 7 = 14 ∧ g 7 = 9 ∧
  GrowingCoupledNineAt W P q h p g 7 ∧
  (∀ k, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    5 ≤ k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts.EightFifteenSeventeenPorts

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (joined : GrowingTenJoin L 0 a r u)
    (incoming : EightAcceptedIncoming L a b)
    (fifteen : u 5 = 15) (seventeen : q 6 = 17) :
    EightEntrySystem L W P a r u v q h p g ∧
    GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧
    EightFifteenSeventeenPorts L W P a r u v q h p g := by
  exact Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts.eight_fifteen_seventeen_ports L W P a r u v q h p g b system joined incoming fifteen seventeen

#print axioms Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts.eight_fifteen_seventeen_ports

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.TenEightSeventeenPhaseAt t W P w d p g ↔
    (TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.TenEightSeventeenPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.ActualTenEightSeventeenHistory t P d p g ↔
    (ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.ActualTenEightSeventeenHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightAcceptedPhaseAt t W P w d p g) :
    TenEightSeventeenPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.enrich_same_ten_eight_seventeen t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.enrich_same_ten_eight_seventeen

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightSeventeenHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.retain_same_ten_eight_seventeen t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts.retain_same_ten_eight_seventeen


open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts.EightFifteenEightPorts L W P a r u v q h p g ↔
    (u 5 = 15 ∧ q 6 = 8 ∧ a 5 = 16 ∧
  carry a 6 = 1 ∧ carry a (L - 5) = 1 ∧
  ((a 6 = 3 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0) ∨
    (a 6 = 12 ∧ carry a 7 = 1 ∧ carry a (L - 6) = 1)) ∧
  r 6 = 10 ∧ u 6 = 1 ∧ v 6 = 3 ∧
  carry r 7 = 1 ∧ carry r (W - 7) = 1 ∧ carry r 8 = 1 ∧
  carry u 7 = 0 ∧ carry u (W - 7) = 0 ∧ carry u 8 = 0 ∧
  carry v 7 = 0 ∧ carry v (W - 7) = 1 ∧
  carry q 7 = 0 ∧ carry q (W - 6) = 0 ∧
  carry h 7 = 0 ∧ carry h (P - 7) = 1 ∧
  carry p 7 = 0 ∧ carry p (P - 7) = 1 ∧
  11 ≤ r 7 ∧ r 7 ≤ 13 ∧ 4 ≤ u 7 ∧ u 7 ≤ 7 ∧
  9 ≤ v 7 ∧ v 7 ≤ 15 ∧ q 7 ≤ 11 ∧
  u 7 + 20 = 2 * r 7 + 1 + carry r (W - 8) ∧
  v 7 = 2 * u 7 + carry u (W - 8) ∧
  q 7 + 10 * (carry v 8 + 1) = 2 * v 7 + carry v (W - 8) ∧
  (r 7 = 13 →
    a 6 = 3 ∧ a 7 = 9 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0 ∧
    carry a 8 = 0 ∧ carry a (L - 7) = 1 ∧ carry a (L - 8) = 1 ∧
    carry r (W - 8) = 0 ∧ r 8 ≤ 9) ∧
  (((q 7 = 1 ∨ q 7 = 10) ∧ h 7 = 9 ∧ p 7 = 9 ∧ g 7 = 9 ∧
      q 7 = 1 + 9 * carry q 8 ∧ carry q (W - 7) = carry q 8 ∧
      carry h 8 = 0 ∧ carry h (P - 8) = 1 ∧
      carry p 8 = 0 ∧ carry p (P - 8) = 1 ∧
      GrowingCoupledNineAt W P q h p g 7) ∨
    (q 7 = 6 ∧ h 7 = 14 ∧ p 7 = 9 ∧ g 7 = 9 ∧
      carry q 8 = 0 ∧ carry q (W - 7) = 0 ∧
      carry h 8 = 1 ∧ carry h (P - 8) = 1 ∧
      carry p 8 = 0 ∧ carry p (P - 8) = 1 ∧
      GrowingCoupledNineAt W P q h p g 7) ∨
    (q 7 = 7 ∧ h 7 = 15 ∧ p 7 = 10 + carry h (P - 8) ∧
      g 7 = 2 * carry h (P - 8) + carry p (P - 8) ∧ g 7 ≤ 3 ∧
      carry q 8 = 0 ∧ carry q (W - 7) = 0 ∧
      carry h 8 = 1 ∧ carry p 8 = 1 ∧
      GrowingCoupledLowExit W P q h p g 7) ∨
    (q 7 = 8 ∧ h 7 = 16 ∧ p 7 = 12 ∧ g 7 = 4 ∧
      carry q 8 = 0 ∧ carry q (W - 7) = 0 ∧
      carry h 8 = 1 ∧ carry h (P - 8) = 0 ∧
      carry p 8 = 1 ∧ carry p (P - 8) = 0 ∧
      GrowingCoupledLowExit W P q h p g 7) ∨
    (q 7 = 9 ∧ h 7 = 17 ∧ p 7 = 14 ∧ g 7 = 9 ∧
      carry q 8 = 0 ∧ carry q (W - 7) = 0 ∧ carry q (W - 8) = 0 ∧
      carry h 8 = 1 ∧ carry h (P - 8) = 0 ∧
      carry p 8 = 1 ∧ carry p (P - 8) = 1 ∧
      GrowingCoupledNineAt W P q h p g 7)) ∧
  (∀ k, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    (k = 4 ∧ (q 7 = 7 ∨ q 7 = 8)) ∨
      (5 ≤ k ∧ (q 7 = 1 ∨ q 7 = 6 ∨ q 7 = 9 ∨ q 7 = 10)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts.EightFifteenEightPorts

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (joined : GrowingTenJoin L 0 a r u)
    (incoming : EightAcceptedIncoming L a b)
    (fifteen : u 5 = 15) (eight : q 6 = 8) :
    EightEntrySystem L W P a r u v q h p g ∧
    GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧
    EightFifteenEightPorts L W P a r u v q h p g := by
  exact Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts.eight_fifteen_eight_ports L W P a r u v q h p g b system joined incoming fifteen eight

#print axioms Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts.eight_fifteen_eight_ports

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.TenEightResidualPhaseAt t W P w d p g ↔
    (TenEightSeventeenPhaseAt t W P w d p g ∧
  TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightFifteenEightPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.TenEightResidualPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.ActualTenEightResidualHistory t P d p g ↔
    (ActualTenEightSeventeenHistory t P d p g ∧
  ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightResidualPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.ActualTenEightResidualHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightSeventeenPhaseAt t W P w d p g) :
    TenEightResidualPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.enrich_same_ten_eight_residual t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.enrich_same_ten_eight_residual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightResidualHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.retain_same_ten_eight_residual t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualPorts.retain_same_ten_eight_residual



open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenOneExitReturnCore.ZeroBackLowExit W P q h p g i ↔
    (NineLowExit P g i ∧ (q i = 7 ∨ q i = 8) ∧
  carry q (i + 1) = 0 ∧ carry q (W - i) = 0 ∧
  carry h (i + 1) = 1 ∧ carry h (P - (i + 1)) = 0 ∧
  carry p (i + 1) = 1 ∧ carry p (P - (i + 1)) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneExitReturnCore.ZeroBackLowExit

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenOneExitReturnCore.LowExitFollowingNine W P q h p g i ↔
    (let j := i + 1;
  h j = 9 ∧ p j = 9 ∧ g j = 9 ∧
  carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 0 ∧
  carry p (j + 1) = 1 ∧ carry p (P - (j + 1)) = 0 ∧
  carry g j = 0 ∧ carry g (j + 1) = 0 ∧
  carry g (P - j) = carry g (P - (j + 1)) ∧
  ((q i + q j = 9 ∧ carry q (j + 1) = 0 ∧ carry q (W - j) = 0) ∨
    (q i + q j = 18 ∧ carry q (j + 1) = 1 ∧ carry q (W - j) = 1)) ∧
  nextColumns g P j = g i + 9 + carry g (P - j) ∧
  carry (nextColumns g P) j = 1 ∧ GuardedRColumn P g j ∧
  (nextColumns g P j = 14 → carry (nextColumns g P) (P - j) = 0) ∧
  ∀ returnIndex, FirstGReturn P g i returnIndex → i + 2 ≤ returnIndex) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneExitReturnCore.LowExitFollowingNine

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
set_option autoImplicit false
set_option Elab.async false

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (room : i + 1 < W)
    (state : ZeroBackLowExit W P q h p g i) :
    ZeroBackLowExit W P q h p g i ∧
      LowExitFollowingNine W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryTenOneExitReturnCore.zero_back_low_exit_following_nine W P q h p g i ctx room state

#print axioms Direct196Nongrowth.TwoEntryTenOneExitReturnCore.zero_back_low_exit_following_nine

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.ThreeLowExitState W P q h p g i ↔
    (NineLowExit P g i ∧ q i = 7 ∧ g i = 3 ∧
  carry q (i + 1) = 0 ∧ carry q (W - i) = 0 ∧
  carry h (i + 1) = 1 ∧ carry h (P - (i + 1)) = 1 ∧
  carry p (i + 1) = 1 ∧ carry p (P - (i + 1)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.ThreeLowExitState

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.ThreeLowFollowingData W P q h p g i ↔
    (let j := i + 1;
  g j ≤ 10 ∧ GuardedRColumn P g j ∧
  (g j = 10 →
    h j = 16 ∧ p j = 14 ∧
    carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 1 ∧
    carry p (j + 1) = 1 ∧ carry p (P - (j + 1)) = 1 ∧
    carry g (j + 1) = 1 ∧ carry g (P - j) = 1 ∧
    nextColumns g P j = 4 ∧
    carry (nextColumns g P) j = 1 ∧
    carry (nextColumns g P) (j + 1) = 0 ∧
    carry (nextColumns g P) (P - j) = 0 ∧
    ((q j = 9 ∧ carry q (j + 1) = 0 ∧ carry q (W - j) = 0 ∧
        carry q (W - (j + 1)) = 0) ∨
     (q j = 18 ∧ carry q (j + 1) = 1 ∧ carry q (W - j) = 1))) ∧
  ∀ returnIndex, FirstGReturn P g i returnIndex →
    (returnIndex = j ↔ g j = 10) ∧
    (returnIndex ≠ j → i + 2 ≤ returnIndex)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.ThreeLowFollowingData

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
set_option autoImplicit false
set_option Elab.async false

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (room : i + 1 < W)
    (state : ThreeLowExitState W P q h p g i) :
    ThreeLowExitState W P q h p g i ∧
      ThreeLowFollowingData W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.three_low_following_return W P q h p g i ctx room state

#print axioms Direct196Nongrowth.TwoEntryTenOneThreeReturnCore.three_low_following_return


open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.EightLowReturnData W P q h p g ↔
    (((q 7 = 8 ∨ (q 7 = 7 ∧ g 7 = 0)) →
    ZeroBackLowExit W P q h p g 7 ∧
      LowExitFollowingNine W P q h p g 7) ∧
  ((q 7 = 7 ∧ g 7 = 3) →
    ThreeLowExitState W P q h p g 7 ∧
      ThreeLowFollowingData W P q h p g 7) ∧
  (∀ returnIndex, FirstGReturn P g 7 returnIndex →
    RetainedPostReturn W P q h p g 7 returnIndex ∧
    ((q 7 = 8 ∨ (q 7 = 7 ∧ g 7 = 0)) → 9 ≤ returnIndex) ∧
    ((q 7 = 7 ∧ g 7 = 3) →
      (returnIndex = 8 ↔ g 8 = 10) ∧
      (returnIndex ≠ 8 → 9 ≤ returnIndex))) ∧
  (∀ k returnIndex, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    FirstGReturn P g (3 + k) returnIndex →
    FirstGReturn P g (3 + k) returnIndex ∧
    RetainedPostReturn W P q h p g (3 + k) returnIndex ∧
    ((k = 4 ∧ (q 7 = 7 ∨ q 7 = 8)) ∨
      (5 ≤ k ∧ (q 7 = 1 ∨ q 7 = 6 ∨ q 7 = 9 ∨ q 7 = 10))) ∧
    (k = 4 →
      FirstGReturn P g 7 returnIndex ∧
      RetainedPostReturn W P q h p g 7 returnIndex ∧
      ((q 7 = 8 ∨ (q 7 = 7 ∧ g 7 = 0)) → 9 ≤ returnIndex) ∧
      ((q 7 = 7 ∧ g 7 = 3) →
        (returnIndex = 8 ↔ g 8 = 10) ∧
        (returnIndex ≠ 8 → 9 ≤ returnIndex))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.EightLowReturnData

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (ports : EightFifteenEightPorts L W P a r u v q h p g) :
    EightEntrySystem L W P a r u v q h p g ∧
    EightFifteenEightPorts L W P a r u v q h p g ∧
    EightLowReturnData W P q h p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.eight_low_return_from_ports L W P a r u v q h p g system ports

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.eight_low_return_from_ports

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.TenEightResidualReturnPhaseAt t W P w d p g ↔
    (TenEightResidualPhaseAt t W P w d p g ∧
  TenEightSeventeenPhaseAt t W P w d p g ∧
  TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightFifteenEightPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightLowReturnData W P (columnSum w W) (columnSum d P) p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.TenEightResidualReturnPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.ActualTenEightResidualReturnHistory t P d p g ↔
    (ActualTenEightResidualHistory t P d p g ∧
  ActualTenEightSeventeenHistory t P d p g ∧
  ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightResidualPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightResidualReturnPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.ActualTenEightResidualReturnHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightResidualPhaseAt t W P w d p g) :
    TenEightResidualReturnPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.enrich_same_ten_eight_residual_return t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.enrich_same_ten_eight_residual_return

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightResidualReturnHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.retain_same_ten_eight_residual_return t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.retain_same_ten_eight_residual_return



open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedLowExitState W P q h p g i ↔
    (NineLowExit P g i ∧ q i = 7 ∧ (g i = 1 ∨ g i = 2) ∧
  carry q (i + 1) = 0 ∧ carry q (W - i) = 0 ∧
  carry h (i + 1) = 1 ∧ carry p (i + 1) = 1 ∧
  g i = 2 * carry h (P - (i + 1)) + carry p (P - (i + 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedLowExitState

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W : Nat) (q : Nat → Nat) (j low high : Nat) :
    Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.FollowingQChoice W q j low high ↔
    ((q j = low ∧ carry q (j + 1) = 0 ∧ carry q (W - j) = 0) ∨
  (q j = high ∧ carry q (j + 1) = 1 ∧ carry q (W - j) = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.FollowingQChoice

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedOneHighColumns W P q h p g j ↔
    (carry h (j + 1) = 0 ∧ carry p (j + 1) = 1 ∧
  (((g j = 11 ∨ g j = 12) ∧ h j = 7 ∧ p j = 15 ∧
      carry h (P - (j + 1)) = 0 ∧
      carry p (P - (j + 1)) = g j - 11 ∧
      q j = 0 ∧ carry q (j + 1) = 0 ∧ carry q (W - j) = 0) ∨
   ((g j = 17 ∨ g j = 18) ∧ h j = 8 ∧ p j = 18 ∧
      carry h (P - (j + 1)) = 1 ∧
      carry p (P - (j + 1)) = g j - 17 ∧
      FollowingQChoice W q j 1 10))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedOneHighColumns

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedTwoHighColumns W P q h p g j ↔
    (carry h (j + 1) = 1 ∧ carry p (j + 1) = 0 ∧
  ((g j = 10 ∧ h j = 11 ∧ p j = 4 ∧
      carry h (P - (j + 1)) = 1 ∧ carry p (P - (j + 1)) = 1 ∧
      FollowingQChoice W q j 4 13) ∨
   (g j = 11 ∧ h j = 12 ∧ p j = 5 ∧
      carry h (P - (j + 1)) = 0 ∧ carry p (P - (j + 1)) = 0 ∧
      FollowingQChoice W q j 5 14) ∨
   (g j = 16 ∧ h j = 13 ∧ p j = 7 ∧
      carry h (P - (j + 1)) = 0 ∧ carry p (P - (j + 1)) = 1 ∧
      FollowingQChoice W q j 6 15) ∨
   ((g j = 17 ∨ g j = 18) ∧ h j = 13 ∧ p j = 8 ∧
      carry h (P - (j + 1)) = 1 ∧
      carry p (P - (j + 1)) = g j - 17 ∧
      FollowingQChoice W q j 6 15))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedTwoHighColumns

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedLowFollowingData W P q h p g i ↔
    (let j := i + 1;
  GuardedRColumn P g j ∧
  (g i = 1 → g j = 0 ∨ g j = 11 ∨ g j = 12 ∨ g j = 17 ∨ g j = 18) ∧
  (g i = 2 →
    g j = 1 ∨ g j = 2 ∨ g j = 7 ∨ g j = 8 ∨ g j = 9 ∨
      g j = 10 ∨ g j = 11 ∨ g j = 16 ∨ g j = 17 ∨ g j = 18) ∧
  (g i = 1 → g j = 0 →
    h j = 9 ∧ p j = 9 ∧ FollowingQChoice W q j 2 11) ∧
  (10 ≤ g j →
    carry g (j + 1) = 1 ∧ carry g (P - j) = 1 ∧
    nextColumns g P j + 10 = g j + g i + 1 ∧
    carry (nextColumns g P) j = 1 ∧
    (g i = 1 → MixedOneHighColumns W P q h p g j) ∧
    (g i = 2 → MixedTwoHighColumns W P q h p g j)) ∧
  ∀ returnIndex, FirstGReturn P g i returnIndex →
    (returnIndex = j ↔ 10 ≤ g j) ∧
    (returnIndex ≠ j → i + 2 ≤ returnIndex) ∧
    (g i = 1 → (returnIndex ≠ j ↔ g j = 0)) ∧
    (g i = 2 →
      (returnIndex ≠ j ↔
        g j = 1 ∨ g j = 2 ∨ g j = 7 ∨ g j = 8 ∨ g j = 9))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.MixedLowFollowingData

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
set_option autoImplicit false
set_option Elab.async false

example
    (W P : Nat) (q h p g : Nat → Nat) (i : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (room : i + 1 < W)
    (state : MixedLowExitState W P q h p g i) :
    MixedLowExitState W P q h p g i ∧
      MixedLowFollowingData W P q h p g i := by
  exact Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.mixed_low_following_return W P q h p g i ctx room state

#print axioms Direct196Nongrowth.TwoEntryTenOneMixedReturnCore.mixed_low_following_return


open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.EightAllLowReturnData W P q h p g ↔
    (EightLowReturnData W P q h p g ∧
  ((q 7 = 7 ∧ (g 7 = 1 ∨ g 7 = 2)) →
    MixedLowExitState W P q h p g 7 ∧
      MixedLowFollowingData W P q h p g 7) ∧
  (∀ returnIndex, FirstGReturn P g 7 returnIndex →
    ((q 7 = 7 ∧ (g 7 = 1 ∨ g 7 = 2)) →
      (returnIndex = 8 ↔ 10 ≤ g 8) ∧
      (returnIndex ≠ 8 → 9 ≤ returnIndex) ∧
      (g 7 = 1 → (returnIndex ≠ 8 ↔ g 8 = 0)) ∧
      (g 7 = 2 →
        (returnIndex ≠ 8 ↔
          g 8 = 1 ∨ g 8 = 2 ∨ g 8 = 7 ∨ g 8 = 8 ∨ g 8 = 9)))) ∧
  (∀ k returnIndex, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    FirstGReturn P g (3 + k) returnIndex →
    RetainedPostReturn W P q h p g (3 + k) returnIndex ∧
    (k = 4 →
      FirstGReturn P g 7 returnIndex ∧
      RetainedPostReturn W P q h p g 7 returnIndex ∧
      ((q 7 = 7 ∧ (g 7 = 1 ∨ g 7 = 2)) →
        (returnIndex = 8 ↔ 10 ≤ g 8) ∧
        (returnIndex ≠ 8 → 9 ≤ returnIndex) ∧
        (g 7 = 1 → (returnIndex ≠ 8 ↔ g 8 = 0)) ∧
        (g 7 = 2 →
          (returnIndex ≠ 8 ↔
            g 8 = 1 ∨ g 8 = 2 ∨ g 8 = 7 ∨ g 8 = 8 ∨ g 8 = 9)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.EightAllLowReturnData

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (ports : EightFifteenEightPorts L W P a r u v q h p g) :
    EightEntrySystem L W P a r u v q h p g ∧
    EightFifteenEightPorts L W P a r u v q h p g ∧
    EightAllLowReturnData W P q h p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.eight_all_low_return_from_ports L W P a r u v q h p g system ports

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.eight_all_low_return_from_ports

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.TenEightAllLowReturnPhaseAt t W P w d p g ↔
    (TenEightResidualReturnPhaseAt t W P w d p g ∧
  TenEightResidualPhaseAt t W P w d p g ∧
  TenEightSeventeenPhaseAt t W P w d p g ∧
  TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightFifteenEightPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightAllLowReturnData W P (columnSum w W) (columnSum d P) p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.TenEightAllLowReturnPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.ActualTenEightAllLowReturnHistory t P d p g ↔
    (ActualTenEightResidualReturnHistory t P d p g ∧
  ActualTenEightResidualHistory t P d p g ∧
  ActualTenEightSeventeenHistory t P d p g ∧
  ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightResidualPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightResidualReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightAllLowReturnPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.ActualTenEightAllLowReturnHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightResidualReturnPhaseAt t W P w d p g) :
    TenEightAllLowReturnPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.enrich_same_ten_eight_all_low_return t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.enrich_same_ten_eight_all_low_return

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightAllLowReturnHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.retain_same_ten_eight_all_low_return t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightResidualReturns.retain_same_ten_eight_all_low_return



open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (W : Nat) (r u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.SevenAncestorPorts W r u v ↔
    (r 7 = 12 ∧ u 7 = 6 ∧ v 7 = 13 ∧
  carry r 8 = 1 ∧ carry u 8 = 0 ∧ carry v 8 = 1 ∧
  carry r (W - 8) = 1 ∧ carry u (W - 8) = 1 ∧
  carry v (W - 8) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.SevenAncestorPorts

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (ports : EightFifteenEightPorts L W P a r u v q h p g)
    (seven : q 7 = 7) :
    SevenAncestorPorts W r u v := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.seven_ancestor_ports L W P a r u v q h p g system ports seven

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.seven_ancestor_ports

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.SevenGrowingPhase L a ↔
    ((a 6 = 3 ∧ a 7 = 9 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0 ∧
    carry a 8 = 0 ∧ carry a (L - 7) = 0 ∧ carry a (L - 8) = 0) ∨
  ((a 6 = 3 ∨ a 6 = 12) ∧ a 7 = 18 ∧
    carry a 8 = 1 ∧ carry a (L - 7) = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.SevenGrowingPhase

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (W : Nat) (r u v q : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.ImmediateAncestorTable W r u v q ↔
    (carry r 9 = 1 ∧ carry v 9 = 1 ∧ 14 ≤ r 8 ∧ r 8 ≤ 18 ∧ q 8 ≤ 16 ∧
  ((q 8 = 0 ∧ r 8 = 14 ∧ u 8 = 9 ∧ v 8 = 9 ∧ carry u 9 = 0 ∧ carry r (W - 9) = 0 ∧ carry u (W - 9) = 1 ∧ carry v (W - 9) = 1) ∨
    (q 8 = 0 ∧ r 8 = 16 ∧ u 8 = 14 ∧ v 8 = 9 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 1 ∧ carry u (W - 9) = 1 ∧ carry v (W - 9) = 1) ∨
    (q 8 = 1 ∧ r 8 = 17 ∧ u 8 = 15 ∧ v 8 = 10 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 0 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 0) ∨
    (q 8 = 4 ∧ r 8 = 17 ∧ u 8 = 15 ∧ v 8 = 11 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 0 ∧ carry u (W - 9) = 1 ∧ carry v (W - 9) = 1) ∨
    (q 8 = 5 ∧ r 8 = 17 ∧ u 8 = 16 ∧ v 8 = 12 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 1 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 0) ∨
    (q 8 = 6 ∧ r 8 = 17 ∧ u 8 = 16 ∧ v 8 = 12 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 1 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 1) ∨
    (q 8 = 9 ∧ r 8 = 18 ∧ u 8 = 17 ∧ v 8 = 14 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 0 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 0) ∨
    (q 8 = 10 ∧ r 8 = 18 ∧ u 8 = 17 ∧ v 8 = 14 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 0 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 1) ∨
    (q 8 = 13 ∧ r 8 = 18 ∧ u 8 = 18 ∧ v 8 = 16 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 1 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 0) ∨
    (q 8 = 14 ∧ r 8 = 18 ∧ u 8 = 18 ∧ v 8 = 16 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 1 ∧ carry u (W - 9) = 0 ∧ carry v (W - 9) = 1) ∨
    (q 8 = 15 ∧ r 8 = 18 ∧ u 8 = 18 ∧ v 8 = 17 ∧ carry u 9 = 1 ∧ carry r (W - 9) = 1 ∧ carry u (W - 9) = 1 ∧ carry v (W - 9) = 0))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.ImmediateAncestorTable

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a r : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.ImmediateGrowingPhase L a r ↔
    ((a 7 = 9 ∧ a 8 + 9 = r 8 ∧
    carry a 8 = 0 ∧ carry a (L - 7) = 0 ∧
    carry a 9 = 0 ∧ carry a (L - 8) = 0 ∧
    (r 8 = 18 → carry a (L - 9) = 0)) ∨
  (a 7 = 18 ∧ carry a 8 = 1 ∧ carry a (L - 7) = 1 ∧
    ((r 8 ≤ 17 ∧ a 8 + 9 = r 8 ∧
        carry a 9 = 0 ∧ carry a (L - 8) = 0) ∨
      (a 8 = r 8 ∧ carry a 9 = 1 ∧ carry a (L - 8) = 1)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.ImmediateGrowingPhase

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.EightSevenAncestorData L W P a r u v q h p g ↔
    (SevenAncestorPorts W r u v ∧ SevenGrowingPhase L a ∧
  ∀ returnIndex, FirstGReturn P g 7 returnIndex →
    RetainedPostReturn W P q h p g 7 returnIndex ∧
    (returnIndex = 8 →
      ImmediateAncestorTable W r u v q ∧ ImmediateGrowingPhase L a r ∧
      ((g 7 = 1 ∧ (q 8 = 0 ∨ q 8 = 1 ∨ q 8 = 10)) ∨
        (g 7 = 2 ∧ (q 8 = 4 ∨ q 8 = 5 ∨ q 8 = 6 ∨
          q 8 = 13 ∨ q 8 = 14 ∨ q 8 = 15)) ∨
        (g 7 = 3 ∧ q 8 = 9)) ∧
      (g 7 = 3 →
        q 8 = 9 ∧ carry q 9 = 0 ∧ carry q (W - 8) = 0 ∧
          carry q (W - 9) = 0))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.EightSevenAncestorData

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (ports : EightFifteenEightPorts L W P a r u v q h p g) :
    EightEntrySystem L W P a r u v q h p g ∧
    EightFifteenEightPorts L W P a r u v q h p g ∧
    EightAllLowReturnData W P q h p g ∧
    (q 7 = 7 → EightSevenAncestorData L W P a r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.eight_seven_ancestor_from_ports L W P a r u v q h p g system ports

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts.eight_seven_ancestor_from_ports



open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.TenEightSevenAncestorPhaseAt t W P w d p g ↔
    (TenEightAllLowReturnPhaseAt t W P w d p g ∧
  TenEightResidualReturnPhaseAt t W P w d p g ∧
  TenEightResidualPhaseAt t W P w d p g ∧
  TenEightSeventeenPhaseAt t W P w d p g ∧
  TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightFifteenEightPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightAllLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 → columnSum w W 7 = 7 →
              EightSevenAncestorData L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.TenEightSevenAncestorPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.ActualTenEightSevenAncestorHistory t P d p g ↔
    (ActualTenEightAllLowReturnHistory t P d p g ∧
  ActualTenEightResidualReturnHistory t P d p g ∧
  ActualTenEightResidualHistory t P d p g ∧
  ActualTenEightSeventeenHistory t P d p g ∧
  ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightResidualPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightResidualReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightAllLowReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightSevenAncestorPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.ActualTenEightSevenAncestorHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightAllLowReturnPhaseAt t W P w d p g) :
    TenEightSevenAncestorPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.enrich_same_ten_eight_seven_ancestor t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.enrich_same_ten_eight_seven_ancestor

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightSevenAncestorHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.retain_same_ten_eight_seven_ancestor t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts.retain_same_ten_eight_seven_ancestor


open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenBPrefix L a b ↔
    (carry b 5 ≤ 1 ∧ carry b 6 = 0 ∧ carry b (L - 5) = 0 ∧
  b 4 = 4 + 5 * carry b 5 ∧ b 5 + carry b 5 = 8 ∧
  carry b (L - 6) = carry b 5 ∧ carry b 7 = carry b 5 ∧
  ((a 6 = 3 ∧ b 6 = 1 + 10 * carry b 5 ∧ carry b (L - 7) = 1 ∧
      ((a 7 = 9 ∧ b 7 = 9 + 5 * carry b 8 ∧
          carry b (L - 8) + carry b 5 = 1 ∧ carry b 5 ≤ carry b 8) ∨
       (a 7 = 18 ∧ carry b 5 = 1 ∧ b 7 = 18 ∧
          carry b 8 = 1 ∧ carry b (L - 8) = 1))) ∨
   (a 6 = 12 ∧ b 6 = 6 + 10 * carry b 5 ∧ carry b (L - 7) = 0 ∧
      a 7 = 18 ∧ carry b 8 = 0 ∧ b 7 + carry b 5 = 9 ∧
      carry b (L - 8) = carry b 5))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenBPrefix

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenBCell L a b ↔
    (b 8 ≤ 18 ∧ carry b 8 ≤ 1 ∧ carry b (L - 8) ≤ 1 ∧
  carry b 9 ≤ 1 ∧ carry b (L - 9) ≤ 1 ∧
  carry b 9 = (b 8 + carry b 8) / 10 ∧
  carry b (L - 8) = (b 8 + carry b (L - 9)) / 10 ∧
  a 8 + 10 * (carry b 9 + carry b (L - 8)) =
    2 * b 8 + carry b 8 + carry b (L - 9)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenBCell

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a r b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenBImmediate L a r b ↔
    (9 < L ∧ 2 ≤ b 8 ∧ b 8 ≤ 18 ∧
  b 8 ≠ 5 ∧ b 8 ≠ 6 ∧ b 8 ≠ 10 ∧ b 8 ≠ 11 ∧ b 8 ≠ 15 ∧
  (r 8 = 14 ∨ r 8 = 16 ∨ r 8 = 17 ∨ r 8 = 18) ∧
  r 8 + 9 * carry a 9 + 10 * (carry b 9 + carry b (L - 8)) =
    2 * b 8 + 9 + carry b 8 + carry b (L - 9) ∧
  ((a 7 = 18 ∧ a 8 = 18) →
    ((a 6 = 3 ∧ b 4 = 9 ∧ b 5 = 7 ∧ b 6 = 11 ∧
        b 7 = 18 ∧ b 8 = 18 ∧ carry b 8 = 1 ∧ carry b (L - 8) = 1 ∧
        carry b 9 = 1 ∧ carry b (L - 9) = 1) ∨
     (a 6 = 12 ∧ b 4 = 4 ∧ b 5 = 8 ∧ b 6 = 6 ∧
        b 7 = 9 ∧ b 8 = 9 ∧ carry b 8 = 0 ∧ carry b (L - 8) = 0 ∧
        carry b 9 = 0 ∧ carry b (L - 9) = 0)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenBImmediate

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenAcceptedData L W P a r u v q h p g b ↔
    (EightSevenAncestorData L W P a r u v q h p g ∧
  EightAcceptedIncoming L a b ∧ EightSevenBPrefix L a b ∧
  EightSevenBCell L a b ∧
  ∀ returnIndex, FirstGReturn P g 7 returnIndex →
    RetainedPostReturn W P q h p g 7 returnIndex ∧
    (returnIndex = 8 → EightSevenBImmediate L a r b)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.EightSevenAcceptedData

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (old :
      (EightEntrySystem L W P a r u v q h p g ∧
       EightFifteenEightPorts L W P a r u v q h p g ∧
       EightAllLowReturnData W P q h p g ∧
       (q 7 = 7 → EightSevenAncestorData L W P a r u v q h p g)) ∧
      GrowingTenJoin L (carry q 5) a r u ∧
      EightAcceptedIncoming L a b) :
    ((EightEntrySystem L W P a r u v q h p g ∧
      EightFifteenEightPorts L W P a r u v q h p g ∧
      EightAllLowReturnData W P q h p g ∧
      (q 7 = 7 → EightSevenAncestorData L W P a r u v q h p g)) ∧
     GrowingTenJoin L (carry q 5) a r u ∧
     EightAcceptedIncoming L a b) ∧
    (q 7 = 7 → EightSevenAcceptedData L W P a r u v q h p g b) := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.eight_seven_accepted_predecessor L W P a r u v q h p g b old

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor.eight_seven_accepted_predecessor


open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (b c : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.EightSevenSecondIncoming L b c ↔
    (Admissible L c ∧ carry c L = 0 ∧
  (∀ i, i < L → nextColumns c L i = b i) ∧
  c 0 = 2 ∧ c 1 = 14 ∧ c 2 = 11 ∧ c 3 = 17) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.EightSevenSecondIncoming

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (b c : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.EightSevenCChain L b c ↔
    (c 4 = 14 ∧ c 5 = 3 ∧ c 6 = 5 ∧
  carry c 4 = 1 ∧ carry c (L - 4) = 1 ∧
  carry c 5 = 1 ∧ carry c (L - 5) = 0 ∧
  carry c 6 = 0 ∧ carry c (L - 6) = 0 ∧
  carry c 7 = 0 ∧ carry c (L - 7) = 1 ∧ b 7 ≠ 18) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.EightSevenCChain

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (L : Nat) (b c : Nat → Nat)
    (room : 7 < L) (earlier : EightSevenSecondIncoming L b c)
    (b3 : b 3 = 16) (b4 : b 4 = 9) (b5 : b 5 = 7) (b6 : b 6 = 11) :
    EightSevenCChain L b c := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.same_earlier_four_cell_restriction L b c room earlier b3 b4 b5 b6

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.same_earlier_four_cell_restriction

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g b c : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.EightSevenSecondAncestorData L W P a r u v q h p g b c ↔
    (EightSevenAcceptedData L W P a r u v q h p g b ∧
  EightSevenSecondIncoming L b c ∧
  ¬ (a 6 = 3 ∧ a 7 = 18) ∧
  (a 6 = 3 → a 7 = 9) ∧
  (a 7 = 18 → a 6 = 12)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.EightSevenSecondAncestorData

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b c : Nat → Nat)
    (old : (((EightEntrySystem L W P a r u v q h p g ∧
      EightFifteenEightPorts L W P a r u v q h p g ∧
      EightAllLowReturnData W P q h p g ∧
      (q 7 = 7 → EightSevenAncestorData L W P a r u v q h p g)) ∧
     GrowingTenJoin L (carry q 5) a r u ∧
     EightAcceptedIncoming L a b) ∧
    (q 7 = 7 → EightSevenAcceptedData L W P a r u v q h p g b)) ∧
      EightSevenSecondIncoming L b c) :
    ((((EightEntrySystem L W P a r u v q h p g ∧
      EightFifteenEightPorts L W P a r u v q h p g ∧
      EightAllLowReturnData W P q h p g ∧
      (q 7 = 7 → EightSevenAncestorData L W P a r u v q h p g)) ∧
     GrowingTenJoin L (carry q 5) a r u ∧
     EightAcceptedIncoming L a b) ∧
    (q 7 = 7 → EightSevenAcceptedData L W P a r u v q h p g b)) ∧
      EightSevenSecondIncoming L b c) ∧
    (q 7 = 7 → EightSevenSecondAncestorData L W P a r u v q h p g b c) := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.eight_seven_second_predecessor L W P a r u v q h p g b c old

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor.eight_seven_second_predecessor


open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.TenEightSevenSecondPhaseAt t W P w d p g ↔
    (TenEightSevenAncestorPhaseAt t W P w d p g ∧
TenEightAllLowReturnPhaseAt t W P w d p g ∧
  TenEightResidualReturnPhaseAt t W P w d p g ∧
  TenEightResidualPhaseAt t W P w d p g ∧
  TenEightSeventeenPhaseAt t W P w d p g ∧
  TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightFifteenEightPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightAllLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 → columnSum w W 7 = 7 →
              EightSevenAncestorData L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g) ∧
            (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 → columnSum w W 7 = 7 →
              EightSevenSecondAncestorData L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g
                (columnSum b K) (columnSum c H))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.TenEightSevenSecondPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.ActualTenEightSevenSecondHistory t P d p g ↔
    (ActualTenEightSevenAncestorHistory t P d p g ∧
ActualTenEightAllLowReturnHistory t P d p g ∧
  ActualTenEightResidualReturnHistory t P d p g ∧
  ActualTenEightResidualHistory t P d p g ∧
  ActualTenEightSeventeenHistory t P d p g ∧
  ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightResidualPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightResidualReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightAllLowReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightSevenAncestorPhaseAt t W P w d p g) ∧
    (columnSum w W 3 = 10 →
      TenEightSevenSecondPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.ActualTenEightSevenSecondHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightSevenAncestorPhaseAt t W P w d p g) :
    TenEightSevenSecondPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.enrich_same_ten_eight_seven_second t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.enrich_same_ten_eight_seven_second

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightSevenSecondHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.retain_same_ten_eight_seven_second t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor.retain_same_ten_eight_seven_second


open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example (L J : Nat) (c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.EightSevenOuterIncoming L J c e f ↔
    (J + 1 = L ∧
  Admissible L e ∧ carry e L = 0 ∧
  (∀ i, i < L → nextColumns e L i = c i) ∧
  e 0 = 1 ∧ e 1 = 7 ∧ e 2 = 5 ∧ e 3 = 18 ∧
  Admissible J f ∧ carry f J = 1 ∧
  (∀ i, i < L → nextColumns f J i = e i) ∧
  f 0 = 10 ∧ f 1 = 15 ∧ f 2 = 9 ∧ f 3 = 8) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.EightSevenOuterIncoming

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (L J : Nat) (c e f : Nat → Nat) (room : 8 < L)
    (outer : EightSevenOuterIncoming L J c e f) (c3 : c 3 = 17)
    (pattern :
      (c 4 = 11 ∧ c 5 = 13 ∧ c 6 = 12) ∨
      (c 4 = 14 ∧ c 5 = 3 ∧ c 6 = 8 ∧ c 7 = 4)) : False := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.same_outer_low_pattern_impossible L J c e f room outer c3 pattern

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.same_outer_low_pattern_impossible

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (L J : Nat) (a b c e f : Nat → Nat) (room : 8 < L)
    (incoming : EightSevenSecondIncoming L b c)
    (outer : EightSevenOuterIncoming L J c e f)
    (bPrefix : EightSevenBPrefix L a b) (b3 : b 3 = 16)
    (a6 : a 6 = 12) : False := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.same_outer_high_phase_impossible L J a b c e f room incoming outer bPrefix b3 a6

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.same_outer_high_phase_impossible

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.EightSevenOuterAncestorData L W P J a r u v q h p g b c e f ↔
    (EightSevenSecondAncestorData L W P a r u v q h p g b c ∧
  EightSevenOuterIncoming L J c e f ∧ a 6 = 3 ∧ a 7 = 9) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.EightSevenOuterAncestorData

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (room : 8 < L)
    (old : EightSevenSecondAncestorData L W P a r u v q h p g b c)
    (outer : EightSevenOuterIncoming L J c e f) :
    EightSevenOuterAncestorData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.eight_seven_outer_predecessor L W P J a r u v q h p g b c e f room old outer

#print axioms Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor.eight_seven_outer_predecessor


open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (K : Nat) :
    Actual196TwoFourteenOuterAncestry.TwoFourteenNongrowingPorts q K ↔
    (DecimalDigits.carry q (K-1) = 0 ∧ DecimalDigits.carry q (K-2) = 0 ∧
    DecimalDigits.carry q (K-3) = 1 ∧ DecimalDigits.carry q (K-4) = 1 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 0 ∧ DecimalDigits.carry q 4 = 1 ∧
    SevenColumn.carry (q 3) 1 = 1) := by
  exact Iff.rfl

#print axioms Actual196TwoFourteenOuterAncestry.TwoFourteenNongrowingPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (K n : Nat) :
    Actual196TwoFourteenOuterAncestry.OneSevenFiveGrowingPorts q K n ↔
    (n < 2 ∧ DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = 0 ∧ DecimalDigits.carry q (K-3) = 0 ∧
    n = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = 0 ∧
    SevenColumn.carry (q 2) 0 = 0 ∧ SevenColumn.carry (q 3) n = 0) := by
  exact Iff.rfl

#print axioms Actual196TwoFourteenOuterAncestry.OneSevenFiveGrowingPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) :
    Actual196TwoFourteenOuterAncestry.OneSevenFiveEighteenGrowingHistory t L d ↔
    (wordPrefix (columnSum d L) 4 = [1,7,5,18] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ n, OneSevenFiveGrowingPorts (columnSum e K) K n ∧
        wordPrefix (columnSum e K) 4 = [10,15,9,8] ∧ (K = 7 → n = 1)) := by
  exact Iff.rfl

#print axioms Actual196TwoFourteenOuterAncestry.OneSevenFiveEighteenGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) :
    Actual196TwoFourteenOuterAncestry.TwoFourteenIncomingHistory t L d ↔
    (wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,7,5,18] ∧
      TwoFourteenNongrowingPorts (columnSum e K) K ∧
      OneSevenFiveEighteenGrowingHistory (t-1) K e) := by
  exact Iff.rfl

#print axioms Actual196TwoFourteenOuterAncestry.TwoFourteenIncomingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    TwoFourteenIncomingHistory t L d := by
  exact Actual196TwoFourteenOuterAncestry.actual_two_fourteen_incoming_history t L d hL hd hp

#print axioms Actual196TwoFourteenOuterAncestry.actual_two_fourteen_incoming_history


open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example (t L H I J n : Nat) (c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.EightSevenOuterActualSupply t L H I J n c e f ↔
    (TwoFourteenIncomingHistory (t - 11) H c ∧ H = L ∧
  Canonical (orbit 196 (t - 12)) e I ∧ I = H ∧
  nextWidth (columnSum e I) I = H ∧
  (∀ i, i < H → nextColumns (columnSum e I) I i = columnSum c H i) ∧
  carry (columnSum e I) I = 0 ∧
  wordPrefix (columnSum e I) 4 = [1,7,5,18] ∧
  TwoFourteenNongrowingPorts (columnSum e I) I ∧
  Canonical (orbit 196 (t - 13)) f J ∧ J + 1 = I ∧ 7 ≤ J ∧
  nextWidth (columnSum f J) J = I ∧
  (∀ i, i < I → nextColumns (columnSum f J) J i = columnSum e I i) ∧
  carry (columnSum f J) J = 1 ∧
  OneSevenFiveGrowingPorts (columnSum f J) J n ∧
  wordPrefix (columnSum f J) 4 = [10,15,9,8] ∧
  (J = 7 → n = 1) ∧
  EightSevenOuterIncoming L J
    (columnSum c H) (columnSum e I) (columnSum f J)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.EightSevenOuterActualSupply

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example (t W P : Nat) (w d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.TenEightSevenOuterPhaseAt t W P w d p g ↔
    (TenEightSevenSecondPhaseAt t W P w d p g ∧
  TenEightSevenAncestorPhaseAt t W P w d p g ∧
TenEightAllLowReturnPhaseAt t W P w d p g ∧
  TenEightResidualReturnPhaseAt t W P w d p g ∧
  TenEightResidualPhaseAt t W P w d p g ∧
  TenEightSeventeenPhaseAt t W P w d p g ∧
  TenEightAcceptedPhaseAt t W P w d p g ∧
  TenEightPhaseAt t W P w d p g ∧
  TenBoundaryPhaseAt t W P w d p g ∧
  TenShiftedPhaseAt t W P w d p g ∧
  TenContinuationAt t W P w d p g ∧
  TenZeroExcludedAt t W P w d p g ∧
  TenThreeExcludedAt t W P w d p g ∧
  TenGrowingHistoryAt t W P w d p g ∧
  TenIncomingHistoryAt t W P w d p g ∧
  TenHistoryAt t W P w d p g ∧
  columnSum w W 3 = 10 ∧ 5 ≤ W ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
  GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
  columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
  p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9 ∧
  carry (columnSum w W) 4 = 1 ∧ carry (columnSum w W) (W - 3) = 1 ∧
  ((columnSum w W 4 = 8 ∧ carry (columnSum w W) 5 = 0 ∧
      carry (columnSum w W) (W - 4) = 0) ∨
   (columnSum w W 4 = 17 ∧ carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 4) = 1)) ∧
  Actual12117Ancestry (t - 5) W w ∧
  ∃ v V, Canonical (orbit 196 (t - 6)) v V ∧
    step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
    SameIncomingDigits v w V W ∧
    SixZeroEighteenPorts (columnSum v V) V W ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits w W ∧
    ∃ u U, Canonical (orbit 196 (t - 7)) u U ∧
      step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      W = V ∧ V = U ∧ 5 ≤ U ∧
      columnSum v V 3 = 14 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 1 ∧
      columnSum u U 3 = 7 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      ((columnSum w W 4 = 8 ∧
        columnSum v V 4 = 13 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 1 ∧
        columnSum u U 4 = 6 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 1) ∨
       (columnSum w W 4 = 17 ∧
        columnSum v V 4 = 18 ∧ carry (columnSum v V) 5 = 1 ∧
        carry (columnSum v V) (V - 5) = 0 ∧
        columnSum u U 4 = 9 ∧ carry (columnSum u U) 5 = 0 ∧
        carry (columnSum u U) (U - 5) = 0)) ∧
      ((columnSum w W 4 = 8 ∧ 15 ≤ columnSum u U 5 ∧ columnSum u U 5 ≤ 18) ∨
       (columnSum w W 4 = 17 ∧ columnSum u U 5 ≤ 4)) ∧
      ∃ r M, Canonical (orbit 196 (t - 8)) r M ∧
        step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
        nextWidth (columnSum r M) M = U ∧
        (∀ i, i < U → nextColumns (columnSum r M) M i = columnSum u U i) ∧
        ∃ a L, Canonical (orbit 196 (t - 9)) a L ∧
          step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
          nextWidth (columnSum a L) L = M ∧
          (∀ i, i < M → nextColumns (columnSum a L) L i = columnSum r M i) ∧
          EarlierTenPorts L M U (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          101 ≤ t - 9 ∧
          (wordPrefix (columnSum a L) 3 = [10,18,0] ∨
            wordPrefix (columnSum a L) 3 = [10,18,9]) ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          GrowingTenJoin L (carry (columnSum w W) 5)
            (columnSum a L) (columnSum r M) (columnSum u U) ∧
          (columnSum w W 4 = 17 →
            columnSum r M 5 ≤ 11 ∧ columnSum u U 5 ≤ 3)

/- Literal private transport from selected b5e4; no alternate actual witness. -/ ∧
          (columnSum w W 4 = 17 → columnSum u U 5 ≤ 2) ∧
          (columnSum w W 4 = 17 →
            ((columnSum u U 5 = 1 ∧ columnSum r M 5 = 10 ∧
                carry (columnSum r M) (M - 6) = 1) ∨
              (columnSum u U 5 = 2 ∧ columnSum r M 5 = 11 ∧
                carry (columnSum r M) (M - 6) = 0)) ∧
            TenSmallFollowingPorts W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenContinuationData W P (columnSum w W) (columnSum d P) p g
              (columnSum u U) (columnSum v V)) ∧
          (columnSum w W 4 = 17 →
            TenShiftedIntervalData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 17 →
            TenBoundaryData L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ (columnSum w W 4 = 8 →
            EightEntrySystem L W P (columnSum a L) (columnSum r M)
              (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g ∧
            15 ≤ columnSum u U 5 ∧
            EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W)
              (columnSum d P) p g)
          ∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12] ∧
          ∃ b K, SameNongrowingFourStep (t - 9) L a b K
            [10,18,9,12] [5,9,4,16] ∧
          ∃ c H, SameNongrowingFourStep ((t - 9) - 1) K b c H
            [5,9,4,16] [2,14,11,17] ∧
            (columnSum w W 4 = 8 →
              EightAcceptedIncoming L (columnSum a L) (columnSum b K) ∧
              carry (columnSum b K) 4 = 1 ∧
              carry (columnSum b K) (L - 4) = 0 ∧
              columnSum a L 4 = 9 ∧ carry (columnSum a L) 5 = 1 ∧
              carry (columnSum a L) (L - 4) = 1 ∧
              columnSum a L 5 = columnSum r M 5 + 9 ∧
              carry (columnSum a L) 6 = 1 ∧
              carry (columnSum a L) (L - 5) = 1 ∧
              16 ≤ columnSum a L 5 ∧ columnSum a L 5 ≤ 18 ∧
              (columnSum u U 5 = 15 →
                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16))
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 17 →
              EightFifteenSeventeenPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightFifteenEightPorts L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 →
              EightAllLowReturnData W P (columnSum w W) (columnSum d P) p g)
            ∧ (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 → columnSum w W 7 = 7 →
              EightSevenAncestorData L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g) ∧
            (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
              columnSum w W 6 = 8 → columnSum w W 7 = 7 →
              EightSevenSecondAncestorData L W P
                (columnSum a L) (columnSum r M) (columnSum u U)
                (columnSum v V) (columnSum w W) (columnSum d P) p g
                (columnSum b K) (columnSum c H)) ∧
  (columnSum w W 4 = 8 → columnSum u U 5 = 15 →
                columnSum w W 6 = 8 → columnSum w W 7 = 7 →
                ∃ e I f J n,
                  EightSevenOuterActualSupply t L H I J n c e f ∧
                  EightSevenOuterAncestorData L W P J
                    (columnSum a L) (columnSum r M) (columnSum u U)
                    (columnSum v V) (columnSum w W) (columnSum d P) p g
                    (columnSum b K) (columnSum c H)
                    (columnSum e I) (columnSum f J))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.TenEightSevenOuterPhaseAt

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.ActualTenEightSevenOuterHistory t P d p g ↔
    (ActualTenEightSevenSecondHistory t P d p g ∧
  ActualTenEightSevenAncestorHistory t P d p g ∧
ActualTenEightAllLowReturnHistory t P d p g ∧
  ActualTenEightResidualReturnHistory t P d p g ∧
  ActualTenEightResidualHistory t P d p g ∧
  ActualTenEightSeventeenHistory t P d p g ∧
  ActualTenEightAcceptedHistory t P d p g ∧
  ActualTenEightHistory t P d p g ∧
  ActualTenBoundaryHistory t P d p g ∧
  ActualTenShiftedPhaseHistory t P d p g ∧
  ActualTenContinuationHistory t P d p g ∧
  ActualTenZeroExcludedHistory t P d p g ∧
  ActualTenThreeExcludedHistory t P d p g ∧
  ((ActualTenNextHistory t P d p g ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenHistoryAt t W P w d p g → TenIncomingHistoryAt t W P w d p g) ∧
      ∀ (w : Nat → Nat) (W : Nat),
        TenIncomingHistoryAt t W P w d p g →
          TenGrowingHistoryAt t W P w d p g) ∧
  ActualThirdBranchHistory t P d p g ∧
  ActualGrowingCoupledPredecessor t P d p g ∧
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
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)) ∧
    (columnSum w W 3 = 10 → TenHistoryAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenThreeExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenZeroExcludedAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenContinuationAt t W P w d p g) ∧
    (columnSum w W 3 = 10 → TenShiftedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenBoundaryPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightAcceptedPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightSeventeenPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 → TenEightResidualPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightResidualReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightAllLowReturnPhaseAt t W P w d p g)
    ∧ (columnSum w W 3 = 10 →
      TenEightSevenAncestorPhaseAt t W P w d p g) ∧
    (columnSum w W 3 = 10 →
      TenEightSevenSecondPhaseAt t W P w d p g) ∧
  (columnSum w W 3 = 10 →
      TenEightSevenOuterPhaseAt t W P w d p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.ActualTenEightSevenOuterHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (t W P : Nat) (w d p g : Nat → Nat)
    (history : TenEightSevenSecondPhaseAt t W P w d p g) :
    TenEightSevenOuterPhaseAt t W P w d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.enrich_same_ten_eight_seven_outer t W P w d p g history

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.enrich_same_ten_eight_seven_outer

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
set_option autoImplicit false
set_option Elab.async false

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualTenEightSevenOuterHistory t P d p g := by
  exact Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.retain_same_ten_eight_seven_outer t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor.retain_same_ten_eight_seven_outer


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.EightSeventeenCarryData L W P a r u v q h p g b ↔
    (EightEntrySystem L W P a r u v q h p g ∧
  GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧
  EightFirstExitData W P u v q h p g ∧ u 5 = 17 ∧
  r 5 = 8 ∧ a 5 = 17 ∧ carry r 6 = 0 ∧ carry r (W - 6) = 1 ∧
  v 5 = 14 ∧ carry u 6 = 1 ∧ carry u (W - 6) = 0 ∧
  carry v 6 = 1 ∧ carry v (W - 6) = 1 ∧
  carry b 4 = 1 ∧ carry b (L - 4) = 0 ∧ a 4 = 9 ∧
  carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
  carry a 6 = 1 ∧ carry a (L - 5) = 1 ∧
  q 5 = 10 ∧ h 5 = 9 ∧ p 5 = 9 ∧ g 5 = 9 ∧
  carry q 6 = 1 ∧ carry q (W - 5) = 1 ∧
  GrowingCoupledNineAt W P q h p g 5 ∧
  GrowingCoupledNineAt W P q h p g 6 ∧ h 6 = 9 ∧ p 6 = 9 ∧ g 6 = 9 ∧
  carry a 7 = (a 6 + carry a 6) / 10 ∧
  carry a (L - 6) = (a 6 + carry a (L - 7)) / 10 ∧
  carry a (L - 7) ≤ 1 ∧
  r 6 + 10 * (carry a 7 + carry a (L - 5)) =
    a 6 + a 5 + carry a 6 + carry a (L - 6) ∧
  ((q 6 = 8 ∧ r 6 = 13 ∧ u 6 = 6 ∧ v 6 = 13 ∧
      carry r 7 = 1 ∧ carry r (W - 7) = 0 ∧
      carry u 7 = 0 ∧ carry u (W - 7) = 0 ∧
      carry v 7 = 1 ∧ carry v (W - 7) = 1 ∧
      carry q 7 = 0 ∧ carry q (W - 6) = 0 ∧
      ((a 6 = 5 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0) ∨
        (a 6 = 14 ∧ carry a 7 = 1 ∧ carry a (L - 6) = 1))) ∨
    (q 6 = 17 ∧ r 6 = 14 ∧ u 6 = 8 ∧ v 6 = 18 ∧
      carry r 7 = 1 ∧ carry r (W - 7) = 0 ∧
      carry u 7 = 0 ∧ carry u (W - 7) = 1 ∧
      carry v 7 = 1 ∧ carry v (W - 7) = 0 ∧
      carry q 7 = 1 ∧ carry q (W - 6) = 1 ∧
      ((a 6 = 6 ∧ carry a 7 = 0 ∧ carry a (L - 6) = 0) ∨
        (a 6 = 15 ∧ carry a 7 = 1 ∧ carry a (L - 6) = 1))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.EightSeventeenCarryData

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (joined : GrowingTenJoin L 0 a r u)
    (incoming : EightAcceptedIncoming L a b)
    (old : EightFirstExitData W P u v q h p g)
    (seventeen : u 5 = 17) :
    EightSeventeenCarryData L W P a r u v q h p g b := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.seventeen_carry_from_supplied L W P a r u v q h p g b system joined incoming old seventeen

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.seventeen_carry_from_supplied

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (a b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.EightSeventeenBPorts L a b ↔
    (carry b 5 ≤ 1 ∧
  b 4 = 4 + 5 * carry b 5 ∧ carry b (L - 5) = 0 ∧
  b 5 = 8 ∧ carry b 6 = 0 ∧
  carry b (L - 6) + carry b 5 = 1 ∧
  carry b 7 = carry b (L - 6) ∧
  ((a 6 = 5 ∧ b 6 = 2 + 10 * carry b (L - 6) ∧
      carry b (L - 7) = 1) ∨
    (a 6 = 14 ∧ b 6 = 7 + 10 * carry b (L - 6) ∧
      carry b (L - 7) = 0) ∨
    (a 6 = 6 ∧ b 6 = 3 + 10 * carry b (L - 6) ∧
      carry b (L - 7) = 0) ∨
    (a 6 = 15 ∧ b 6 = 7 + 10 * carry b (L - 6) ∧
      carry b (L - 7) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.EightSeventeenBPorts

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (data : EightSeventeenCarryData L W P a r u v q h p g b) :
    EightSeventeenCarryData L W P a r u v q h p g b ∧
      EightSeventeenBPorts L a b := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.seventeen_b_ports_from_carry L W P a r u v q h p g b data

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.seventeen_b_ports_from_carry

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (joined : GrowingTenJoin L 0 a r u)
    (incoming : EightAcceptedIncoming L a b)
    (old : EightFirstExitData W P u v q h p g)
    (seventeen : u 5 = 17) :
    EightSeventeenCarryData L W P a r u v q h p g b ∧
      EightSeventeenBPorts L a b := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.seventeen_accepted_from_supplied L W P a r u v q h p g b system joined incoming old seventeen

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts.seventeen_accepted_from_supplied

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
set_option autoImplicit false
set_option Elab.async false

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts.EightSeventeenOlderData L W P J a r u v q h p g b c e f ↔
    ((EightSeventeenCarryData L W P a r u v q h p g b ∧
    EightSeventeenBPorts L a b) ∧
  EightSevenSecondIncoming L b c ∧ EightSevenOuterIncoming L J c e f ∧
  carry b 5 = 1 ∧ b 4 = 9 ∧ b 5 = 8 ∧ carry b 6 = 0 ∧
  carry b (L - 5) = 0 ∧ carry b (L - 6) = 0 ∧ carry b 7 = 0 ∧
  c 4 = 14 ∧ c 5 = 3 ∧ carry c 5 = 1 ∧ carry c (L - 5) = 0 ∧
  carry c 6 = 0 ∧ carry c (L - 6) = 1 ∧
  e 4 = 16 ∧ e 5 = 11 ∧ carry e 5 = 1 ∧ carry e (L - 5) = 1 ∧
  carry e 6 = 1 ∧ carry e (L - 6) = 0 ∧
  carry c 7 = 1 ∧ carry e 7 = 0 ∧ carry e (L - 7) = 0 ∧
  ((a 6 = 5 ∧ b 6 = 2 ∧ carry b (L - 7) = 1 ∧
      c 6 = 11 ∧ carry c (L - 7) = 0 ∧ e 6 = 5) ∨
    (a 6 = 14 ∧ b 6 = 7 ∧ carry b (L - 7) = 0 ∧
      c 6 = 13 ∧ carry c (L - 7) = 1 ∧ e 6 = 6) ∨
    (a 6 = 6 ∧ b 6 = 3 ∧ carry b (L - 7) = 0 ∧
      c 6 = 11 ∧ carry c (L - 7) = 1 ∧ e 6 = 5) ∨
    (a 6 = 15 ∧ b 6 = 7 ∧ carry b (L - 7) = 1 ∧
      c 6 = 13 ∧ carry c (L - 7) = 1 ∧ e 6 = 6)) ∧
  ((f 4 = 8 ∧ carry f 5 = 0 ∧ carry f (J - 4) = 0) ∨
    (f 4 = 17 ∧ carry f 5 = 1 ∧ carry f (J - 4) = 1)) ∧
  ((f 5 = 3 ∧ carry f 6 = 0 ∧ carry f (J - 5) = 0) ∨
    (f 5 = 12 ∧ carry f 6 = 1 ∧ carry f (J - 5) = 1)) ∧
  ((f 6 + 3 = e 6 ∧ carry f 7 = 0 ∧ carry f (J - 6) = 0) ∨
    (f 6 = e 6 + 6 ∧ carry f 7 = 1 ∧ carry f (J - 6) = 1)) ∧
  carry f (J - 7) ≤ 1 ∧
  carry f 7 = (f 6 + carry f 6) / 10 ∧
  carry f (J - 6) = (f 6 + carry f (J - 7)) / 10 ∧
  e 6 + 10 * (carry f 7 + carry f (J - 5)) =
    f 6 + f 5 + carry f 6 + carry f (J - 6)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts.EightSeventeenOlderData

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenCarryData L W P a r u v q h p g b ∧
      EightSeventeenBPorts L a b)
    (second : EightSevenSecondIncoming L b c)
    (outer : EightSevenOuterIncoming L J c e f) :
    EightSeventeenOlderData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts.seventeen_older_from_supplied L W P J a r u v q h p g b c e f old second outer

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts.seventeen_older_from_supplied

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
set_option autoImplicit false
set_option Elab.async false

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (joined : GrowingTenJoin L 0 a r u)
    (incoming : EightAcceptedIncoming L a b)
    (old : EightFirstExitData W P u v q h p g)
    (seventeen : u 5 = 17)
    (second : EightSevenSecondIncoming L b c)
    (outer : EightSevenOuterIncoming L J c e f) :
    EightSeventeenOlderData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts.seventeen_older_from_original_supplied L W P J a r u v q h p g b c e f system joined incoming old seventeen second outer

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts.seventeen_older_from_original_supplied


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
set_option autoImplicit false
set_option Elab.async false

example
    (P : Nat) (h p g : Nat → Nat) (i : Nat)
    (ctx : SameCoupledContext P h p g) (hi : i + 1 < P)
    (band : CoupledNineAt P h p g i) :
    CoupledNineAt P h p g (i + 1) ∨ CoupledLowExit P h p g (i + 1) := by
  exact Direct196Nongrowth.TwoEntryCoupledNineBandCore.coupled_nine_step P h p g i ctx hi band

#print axioms Direct196Nongrowth.TwoEntryCoupledNineBandCore.coupled_nine_step

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenShortExit.SeventeenEightExitData W P u v q h p g ↔
    (u 7 = 9 ∧ v 7 = 18 ∧
  carry u 8 = 0 ∧ carry u (W - 8) = 0 ∧ carry v 8 = 1 ∧
  carry q 8 = 1 ∧ carry q (W - 7) = 1 ∧
  carry h 7 = 0 ∧ carry h (P - 7) = 1 ∧
  carry p 7 = 0 ∧ carry p (P - 7) = 1 ∧
  carry h 8 = 1 ∧ carry p 8 = 1 ∧
  ((q 7 = 17 ∧ h 7 = 16 ∧ p 7 = 12 ∧ g 7 = 4 ∧
      carry v (W - 8) = 0 ∧ carry h (P - 8) = 0 ∧
      carry p (P - 8) = 0 ∧ GrowingCoupledLowExit W P q h p g 7) ∨
    (q 7 = 18 ∧ h 7 = 17 ∧ p 7 = 14 ∧ g 7 = 9 ∧
      carry v (W - 8) = 1 ∧ carry h (P - 8) = 0 ∧
      carry p (P - 8) = 1 ∧ GrowingCoupledNineAt W P q h p g 7 ∧
      h 8 = 9 ∧ p 8 = 9 ∧ g 8 = 0 ∧
      carry h 9 = 1 ∧ carry h (P - 9) = 0 ∧
      carry p 9 = 1 ∧ carry p (P - 9) = 1 ∧
      GrowingCoupledLowExit W P q h p g 8)) ∧
  ∀ k, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    (q 7 = 17 ∧ k = 4) ∨ (q 7 = 18 ∧ k = 5)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenShortExit.SeventeenEightExitData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenShortExit.seventeen_older_short_exit L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenShortExit.seventeen_older_short_exit

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
set_option autoImplicit false
set_option Elab.async false

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit.SeventeenSixExitData L W P J a r u v q h p g b c e f ↔
    (9 < L ∧ 8 < J ∧ a 7 = 0 ∧ r 7 = 6 ∧
  carry a 8 = 0 ∧ carry a (L - 7) = 0 ∧
  carry r 8 = 0 ∧ carry u 8 = 1 ∧ carry v 8 = 0 ∧
  carry q 8 = 1 ∧ carry q (W - 7) = 1 ∧
  b 7 = 0 ∧ carry b 8 = 0 ∧ carry b (L - 8) = 0 ∧
  c 7 = 9 ∧ carry c 8 = 1 ∧ carry c (L - 8) = 1 ∧
  e 7 = 4 ∧ carry e 8 = 0 ∧ carry e (L - 8) = 1 ∧
  ((f 7 = 2 ∧ carry f 8 = 0 ∧ carry f (J - 7) = 0) ∨
    (f 7 = 11 ∧ carry f 8 = 1 ∧ carry f (J - 7) = 1)) ∧ e 8 ≤ 12 ∧
  carry h 7 = 0 ∧ carry h (P - 7) = 1 ∧
  carry p 7 = 0 ∧ carry p (P - 7) = 1 ∧
  ((q 7 = 15 ∧ u 7 = 13 ∧ v 7 = 7 ∧
      carry r (W - 8) = 0 ∧ carry u (W - 8) = 1 ∧ carry v (W - 8) = 0 ∧
      h 7 = 14 ∧ p 7 = 9 ∧ g 7 = 9 ∧
      carry h 8 = 1 ∧ carry h (P - 8) = 1 ∧
      carry p 8 = 0 ∧ carry p (P - 8) = 1 ∧
      GrowingCoupledNineAt W P q h p g 7 ∧ GrowingCoupledLowExit W P q h p g 8) ∨
    (q 7 = 16 ∧ u 7 = 13 ∧ v 7 = 7 ∧
      carry r (W - 8) = 0 ∧ carry u (W - 8) = 1 ∧ carry v (W - 8) = 1 ∧
      h 7 = 15 ∧ p 7 = 10 + carry h (P - 8) ∧
      g 7 = 2 * carry h (P - 8) + carry p (P - 8) ∧ g 7 ≤ 3 ∧
      carry h 8 = 1 ∧ carry p 8 = 1 ∧ GrowingCoupledLowExit W P q h p g 7) ∨
    (q 7 = 17 ∧ u 7 = 14 ∧ v 7 = 8 ∧
      carry r (W - 8) = 1 ∧ carry u (W - 8) = 0 ∧ carry v (W - 8) = 0 ∧
      h 7 = 16 ∧ p 7 = 12 ∧ g 7 = 4 ∧
      carry h 8 = 1 ∧ carry h (P - 8) = 0 ∧
      carry p 8 = 1 ∧ carry p (P - 8) = 0 ∧
      GrowingCoupledLowExit W P q h p g 7) ∨
    (q 7 = 18 ∧ u 7 = 14 ∧ v 7 = 8 ∧
      carry r (W - 8) = 1 ∧ carry u (W - 8) = 0 ∧ carry v (W - 8) = 1 ∧
      h 7 = 17 ∧ p 7 = 14 ∧ g 7 = 9 ∧
      carry h 8 = 1 ∧ carry h (P - 8) = 0 ∧
      carry p 8 = 1 ∧ carry p (P - 8) = 1 ∧
      GrowingCoupledNineAt W P q h p g 7 ∧
      h 8 = 9 ∧ p 8 = 9 ∧ g 8 = 0 ∧
      carry h 9 = 1 ∧ carry h (P - 9) = 0 ∧
      carry p 9 = 1 ∧ carry p (P - 9) = 1 ∧
      GrowingCoupledLowExit W P q h p g 8)) ∧
  ∀ k, 1 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ((q 7 = 16 ∨ q 7 = 17) ∧ k = 4) ∨
      ((q 7 = 15 ∨ q 7 = 18) ∧ k = 5)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit.SeventeenSixExitData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f) := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit.seventeen_six_short_exit L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit.seventeen_six_short_exit


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase

set_option autoImplicit false
set_option Elab.async false

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase.FifteenNineContinuationData L W P a r u v q h p g ↔
    (q 8 = 8 ∧ a 8 = 14 ∧ r 8 = 5 ∧ u 8 = 11 ∧ v 8 = 4 ∧
  carry a 9 = 1 ∧ carry a (L - 8) = 1 ∧
  carry r 9 = 0 ∧ carry r (W - 9) = 1 ∧
  carry u 9 = 1 ∧ carry u (W - 9) = 1 ∧
  carry v 9 = 0 ∧ carry v (W - 9) = 0 ∧
  carry q 9 = 0 ∧ carry q (W - 8) = 0 ∧
  h 8 = 14 ∧ p 8 = 9 ∧
  carry h 9 = 1 ∧ carry h (P - 9) = 0 ∧
  carry p 9 = 0 ∧ carry p (P - 9) = 1 ∧
  (GrowingCoupledNineAt W P q h p g 9 →
    (r 9 = 9 ∨ r 9 = 14) ∧ carry r (W - 10) = 1 ∧
    u 9 = 9 ∧ carry u 10 = 1 ∧ carry u (W - 10) = 1 ∧
    v 9 = 0 ∧ carry v 10 = 0 ∧ carry v (W - 10) = 1 ∧
    q 9 = 1 ∧ carry q 10 = 0 ∧ carry q (W - 9) = 0 ∧
    h 9 = 9 ∧ carry h 10 = 1 ∧ carry h (P - 10) = 0 ∧
    p 9 = 9 ∧ carry p 10 = 0 ∧ carry p (P - 10) = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase.FifteenNineContinuationData

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase.SeventeenFifteenLongData L W P a r u v q h p g ↔
    (9 < L ∧
  ∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ((q 7 = 10 ∧ a 7 = 9 ∧ r 7 = 5 ∧ u 7 = 12 ∧ v 7 = 4 ∧
        carry a 8 = 1 ∧ carry a (L - 7) = 0 ∧ carry a (L - 8) = 0 ∧
        carry r 8 = 0 ∧ carry r (W - 8) = 1 ∧
        carry u 8 = 1 ∧ carry u (W - 8) = 0 ∧
        carry v 8 = 0 ∧ carry v (W - 8) = 1 ∧
        carry q 8 = 1 ∧ carry q (W - 7) = 1 ∧
        h 7 = 9 ∧ p 7 = 9 ∧
        carry h 8 = 0 ∧ carry h (P - 8) = 1 ∧
        carry p 8 = 0 ∧ carry p (P - 8) = 1 ∧
        h 8 = 9 ∧ p 8 = 9 ∧ (q 8 = 8 ∨ q 8 = 17) ∧
        GrowingCoupledNineAt W P q h p g 7 ∧
        GrowingCoupledNineAt W P q h p g 8) ∨
      (q 7 = 15 ∧ r 7 = 6 ∧ u 7 = 13 ∧ v 7 = 7 ∧
        carry r 8 = 0 ∧ carry r (W - 8) = 0 ∧
        carry u 8 = 1 ∧ carry u (W - 8) = 1 ∧
        carry v 8 = 0 ∧ carry v (W - 8) = 0 ∧
        carry q 8 = 1 ∧ carry q (W - 7) = 1 ∧
        h 7 = 14 ∧ p 7 = 9 ∧
        carry h 8 = 1 ∧ carry h (P - 8) = 1 ∧
        carry p 8 = 0 ∧ carry p (P - 8) = 1 ∧
        GrowingCoupledNineAt W P q h p g 7 ∧
        GrowingCoupledNineAt W P q h p g 8 ∧
        ((a 7 = 0 ∧ carry a 8 = 0 ∧ carry a (L - 7) = 0) ∨
          (a 7 = 9 ∧ carry a 8 = 1 ∧ carry a (L - 7) = 1 ∧
            carry a (L - 8) = 1 ∧
            FifteenNineContinuationData L W P a r u v q h p g))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase.SeventeenFifteenLongData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase.seventeen_fifteen_long_phase L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase.seventeen_fifteen_long_phase


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport

set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g u v : Nat → Nat) (i m n : Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenCarryPhaseAt W P q h p g u v i m n ↔
    (m ≤ 1 ∧ n ≤ 1 ∧ FlatNineAt P h p g i ∧
  u i = 2 + 10 * m + 5 * n ∧ v i = 4 + 10 * n ∧ q i = 10 ∧
  carry u (i + 1) = m ∧ carry u (W - (i + 1)) = 0 ∧
  carry v (i + 1) = n ∧ carry v (W - (i + 1)) = 1 ∧
  carry q (i + 1) = 1 ∧ carry q (W - i) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenCarryPhaseAt

example (W P : Nat) (q h p g u v : Nat → Nat) (j m n : Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseMiddleAt W P q h p g u v j m n ↔
    (m ≤ 1 ∧ n ≤ 1 ∧ FlatNineAt P h p g j ∧
  GrowingCoupledNineAt W P q h p g j ∧
  carry u (j + 1) = 0 ∧ carry v (j + 1) = 1 ∧
  ((q j = 8 ∧ v j + n = 14 ∧ u j + (m + n + 1) / 2 = 7 ∧
      carry u (W - (j + 1)) = (m + n) % 2 ∧
      carry v (W - (j + 1)) = n ∧
      carry q (j + 1) = 0 ∧ carry q (W - j) = 0) ∨
    (q j = 17 ∧ v j = 18 ∧ u j + m = 9 ∧
      carry u (W - (j + 1)) = m ∧
      carry v (W - (j + 1)) + n = 1 ∧
      carry q (j + 1) = 1 ∧ carry q (W - j) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseMiddleAt

example (W P : Nat) (q h p g u v : Nat → Nat) (j m n : Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseReturnAt W P q h p g u v j m n ↔
    ((q (j - 1) = 8 ∧
      TenCarryPhaseAt W P q h p g u v j ((m + n) % 2) n) ∨
    (q (j - 1) = 17 ∧
      TenCarryPhaseAt W P q h p g u v j m (1 - n))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseReturnAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i count : Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseWalk W P q h p g u v i count ↔
    (∀ t, t < count → ∃ m n,
    TenCarryPhaseAt W P q h p g u v (i + 2 * t) m n ∧
    TenPhaseMiddleAt W P q h p g u v (i + 2 * t + 1) m n ∧
    (t + 1 < count →
      TenPhaseReturnAt W P q h p g u v (i + 2 * (t + 1)) m n)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseWalk

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseExitData W P q h p g u v i j ↔
    (GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  ∃ count, 0 < count ∧ i + 2 * count ≤ j ∧
    q (i + 2 * count) ≠ 10 ∧
    TenPhaseWalk W P q h p g u v i count ∧
    ((i + 2 * count = j ∧ GrowingCoupledLowExit W P q h p g j) ∨
      (i + 2 * count < j ∧
        GrowingCoupledNineAt W P q h p g (i + 2 * count) ∧
        (q (i + 2 * count) = 1 ∨ q (i + 2 * count) = 6 ∨
          q (i + 2 * count) = 9 ∨ q (i + 2 * count) = 15 ∨
          q (i + 2 * count) = 18)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.TenPhaseExitData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ j, j < W → nextColumns u W j = v j)
    (vq : ∀ j, j < W → nextColumns v W j = q j)
    (hi : i + 1 < W)
    (state : TenCarryPhaseAt W P q h p g u v i m n) :
    TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseMiddleAt W P q h p g u v (i + 1) m n ∧
    P ≠ 2 * (i + 1) + 1 ∧ P ≠ 2 * (i + 1) + 2 := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.ten_phase_transport W P q h p g u v i m n ctx hu hv cu cv uv vq hi state

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.ten_phase_transport

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ j, j < W → nextColumns u W j = v j)
    (vq : ∀ j, j < W → nextColumns v W j = q j)
    (hi : i + 2 < W)
    (middle : TenPhaseMiddleAt W P q h p g u v (i + 1) m n) :
    TenPhaseMiddleAt W P q h p g u v (i + 1) m n ∧
    (q (i + 2) = 10 →
      TenPhaseReturnAt W P q h p g u v (i + 2) m n) ∧
    (NineBandAt P g (i + 2) →
      q (i + 2) = 1 ∨ q (i + 2) = 6 ∨ q (i + 2) = 9 ∨
        q (i + 2) = 10 ∨ q (i + 2) = 15 ∨ q (i + 2) = 18) := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.ten_phase_return W P q h p g u v i m n ctx hu hv cu cv uv vq hi middle

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.ten_phase_return

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.ten_phase_to_existing_exit W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.ten_phase_to_existing_exit

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.SeventeenFifteenPhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.SeventeenFifteenPhaseData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.seventeen_fifteen_variable_transport L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport.seventeen_fifteen_variable_transport


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition

set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g u v : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixDepartureAt W P q h p g u v s ↔
    (q s = 6 ∧ h s = 14 ∧ p s = 9 ∧ GrowingCoupledNineAt W P q h p g s ∧
  carry u s = 0 ∧ carry v s = 1 ∧
  u s = 1 + 10 * carry u (W - s) + 5 * carry v (W - s) ∧
  v s = 2 + 10 * carry v (W - s) ∧
  carry u (s + 1) = carry u (W - s) ∧ carry u (W - (s + 1)) = 0 ∧
  carry v (s + 1) = carry v (W - s) ∧ carry v (W - (s + 1)) = 1 ∧
  carry q (s + 1) = 0 ∧ carry q (W - s) = 0 ∧
  carry h (s + 1) = 1 ∧ carry h (P - (s + 1)) = 1 ∧
  carry p (s + 1) = 0 ∧ carry p (P - (s + 1)) = 1 ∧
  carry u (W - s) ≤ 1 ∧ carry v (W - s) ≤ 1 ∧
  ((q (s - 1) = 8 ∧ carry q s = 0 ∧ carry q (W - (s - 1)) = 0) ∨
    (q (s - 1) = 17 ∧ carry q s = 1 ∧ carry q (W - (s - 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixDepartureAt

example (W P : Nat) (q h p g u v : Nat → Nat) (j m n : Nat) :
    Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixMiddleAt W P q h p g u v j m n ↔
    (m ≤ 1 ∧ n ≤ 1 ∧ h j = 14 ∧ p j = 9 ∧
  GrowingCoupledNineAt W P q h p g j ∧
  carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 0 ∧
  carry p (j + 1) = 0 ∧ carry p (P - (j + 1)) = 1 ∧
  carry u j = m ∧ carry u (W - j) = 0 ∧
  carry v j = n ∧ carry v (W - j) = 1 ∧
  carry u (j + 1) = 0 ∧ carry v (j + 1) = 1 ∧
  ((q j = 8 ∧ v j + n = 14 ∧ u j + (m + n + 1) / 2 = 7 ∧
      carry u (W - (j + 1)) = (m + n) % 2 ∧
      carry v (W - (j + 1)) = n ∧
      carry q (j + 1) = 0 ∧ carry q (W - j) = 0) ∨
    (q j = 17 ∧ v j = 18 ∧ u j + m = 9 ∧
      carry u (W - (j + 1)) = m ∧
      carry v (W - (j + 1)) + n = 1 ∧
      carry q (j + 1) = 1 ∧ carry q (W - j) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixMiddleAt

example (W P : Nat) (q h p g u v : Nat → Nat) (j : Nat) :
    Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixReturnAt W P q h p g u v j ↔
    (h j = 9 ∧ p j = 9 ∧ GrowingCoupledNineAt W P q h p g j ∧
  carry h (j + 1) = 1 ∧ carry h (P - (j + 1)) = 0 ∧
  carry p (j + 1) = 0 ∧ carry p (P - (j + 1)) = 1 ∧
  carry u j = 0 ∧ carry v j = 1 ∧
  carry u (W - j) ≤ 1 ∧ carry v (W - j) ≤ 1 ∧
  ((q j = 1 ∧
      u j = 10 * carry u (W - j) + 5 * carry v (W - j) ∧
      v j = 10 * carry v (W - j) ∧
      carry u (j + 1) = carry u (W - j) ∧ carry u (W - (j + 1)) = 0 ∧
      carry v (j + 1) = carry v (W - j) ∧ carry v (W - (j + 1)) = 0 ∧
      carry q (j + 1) = 0 ∧ carry q (W - j) = 0) ∨
    (q j = 10 ∧
      u j = 2 + 10 * carry u (W - j) + 5 * carry v (W - j) ∧
      v j = 4 + 10 * carry v (W - j) ∧
      carry u (j + 1) = carry u (W - j) ∧ carry u (W - (j + 1)) = 0 ∧
      carry v (j + 1) = carry v (W - j) ∧ carry v (W - (j + 1)) = 1 ∧
      carry q (j + 1) = 1 ∧ carry q (W - j) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixReturnAt

example (W P : Nat) (q h p g u v : Nat → Nat) (s j : Nat) :
    Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixDepartureData W P q h p g u v s j ↔
    (SixDepartureAt W P q h p g u v s ∧
  ((j = s + 1 ∧ GrowingCoupledLowExit W P q h p g j ∧
      (q j = 8 ∨ q j = 9 ∨ q j = 17 ∨ q j = 18) ∧
      14 ≤ h j ∧ h j ≤ 15 ∧ 10 ≤ p j ∧ p j ≤ 12 ∧
      carry q (j + 1) = q j / 10 ∧ carry q (W - j) = q j / 10 ∧
      carry h (j + 1) = 1 ∧ carry p (j + 1) = 1 ∧
      p j + 20 = 2 * h j + 1 + carry h (P - (j + 1)) ∧
      g j + 20 = 2 * p j + carry p (P - (j + 1))) ∨
    (s + 3 ≤ j ∧
      SixMiddleAt W P q h p g u v (s + 1)
        (carry u (W - s)) (carry v (W - s)) ∧
      SixReturnAt W P q h p g u v (s + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixDepartureData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixDepartureRestriction W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 6 →
    SixDepartureData W P q h p g u v (i + 2 * count) j) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SixDepartureRestriction

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (data : TenPhaseExitData W P q h p g u v i j) :
    TenPhaseExitData W P q h p g u v i j ∧
    SixDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenSixDepartureTransition.ten_phase_six_departure W P q h p g u v i j ctx hu hv cu cv uv vq room data

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.ten_phase_six_departure

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    (TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
    SixDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenSixDepartureTransition.ten_phase_with_six_departures W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.ten_phase_with_six_departures

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SeventeenFifteenSixPhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    (3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
    SixDepartureRestriction W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.SeventeenFifteenSixPhaseData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenSixDepartureTransition.seventeen_fifteen_six_departure L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenSixDepartureTransition.seventeen_fifteen_six_departure


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryReversedHNineTransport

set_option autoImplicit false
set_option Elab.async false

example (W : Nat) (u v q : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.TrueUVAt W u v q i ↔
    (((u i) ≤ 18 ∧ (carry u i) ≤ 1 ∧ (carry u (W - i)) ≤ 1 ∧ (carry u (i + 1)) ≤ 1 ∧ (carry u (W - (i + 1))) ≤ 1 ∧
  (carry u (i + 1)) = ((u i) + (carry u i)) / 10 ∧ (carry u (W - i)) = ((u i) + (carry u (W - (i + 1)))) / 10 ∧
  (v i) + 10 * ((carry u (i + 1)) + (carry u (W - i))) = 2 * (u i) + (carry u i) + (carry u (W - (i + 1)))) ∧
  ((v i) ≤ 18 ∧ (carry v i) ≤ 1 ∧ (carry v (W - i)) ≤ 1 ∧ (carry v (i + 1)) ≤ 1 ∧ (carry v (W - (i + 1))) ≤ 1 ∧
  (carry v (i + 1)) = ((v i) + (carry v i)) / 10 ∧ (carry v (W - i)) = ((v i) + (carry v (W - (i + 1)))) / 10 ∧
  (q i) + 10 * ((carry v (i + 1)) + (carry v (W - i))) = 2 * (v i) + (carry v i) + (carry v (W - (i + 1)))) ∧
  q i + 20 * (carry u (i + 1) + carry u (W - i)) +
      10 * (carry v (i + 1) + carry v (W - i)) =
    4 * u i + 2 * carry u i + 2 * carry u (W - (i + 1)) +
      carry v i + carry v (W - (i + 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.TrueUVAt

example
    (W : Nat) (u v q : Nat → Nat) (i : Nat)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ j, j < W → nextColumns u W j = v j)
    (vq : ∀ j, j < W → nextColumns v W j = q j)
    (room : i < W) :
    TrueUVAt W u v q i := by
  exact Direct196Nongrowth.TwoEntryReversedHNineTransport.true_uv_at W u v q i hu hv cu cv uv vq room

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.true_uv_at

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHNineAt W P q h p g u v i ↔
    ((h i = 9 ∨ h i = 14) ∧ p i = 9 ∧ GrowingCoupledNineAt W P q h p g i ∧
  carry h (i + 1) = 1 ∧ carry h (P - (i + 1)) = 0 ∧
  carry p (i + 1) = 0 ∧ carry p (P - (i + 1)) = 1 ∧
  TrueUVAt W u v q i ∧
  (((q i = 1 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0) ∨
    (q i = 10 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1)) ∨
   ((q i = 8 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0) ∨
    (q i = 17 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHNineAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ TrueUVAt W u v q i ∧
  (q i = 3 ∨ q i = 4 ∨ q i = 12 ∨ q i = 13) ∧
  4 ≤ h i ∧ h i ≤ 5 ∧ 10 ≤ p i ∧ p i ≤ 12 ∧
  carry h i = 1 ∧ carry h (P - i) = 0 ∧
  carry p i = 0 ∧ carry p (P - i) = 1 ∧
  carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10 ∧
  carry h (i + 1) = 0 ∧ carry p (i + 1) = 1 ∧
  p i = 2 * h i + 1 + carry h (P - (i + 1)) ∧
  g i + 20 = 2 * p i + carry p (P - (i + 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHDepartureAt W P q h p g u v i ↔
    (GrowingCoupledNineAt W P q h p g i ∧ TrueUVAt W u v q i ∧
  carry h i = 1 ∧ carry h (P - i) = 0 ∧
  carry p i = 0 ∧ carry p (P - i) = 1 ∧
  carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10 ∧
  ((h i = 4 ∧ p i = 9 ∧ (q i = 3 ∨ q i = 12) ∧
      carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 0 ∧
      carry p (i + 1) = 0 ∧ carry p (P - (i + 1)) = 1) ∨
   (h i = 6 ∧ p i = 14 ∧ (q i = 5 ∨ q i = 14) ∧
      carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 1 ∧
      carry p (i + 1) = 1 ∧ carry p (P - (i + 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHDepartureAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHStepData W P q h p g u v i j ↔
    (ReversedHNineAt W P q h p g u v i ∧
  (((q i = 1 ∨ q i = 10) ∧ j = i + 1 ∧
      ReversedHLowAt W P q h p g u v j) ∨
   ((q i = 1 ∨ q i = 10) ∧ i + 1 < j ∧
      ReversedHDepartureAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ h (i + 1) = 9 ∧
      ReversedHNineAt W P q h p g u v (i + 1) ∧
      (((q i = 1 ∨ q i = 10) ∧ (q (i + 1) = 8 ∨ q (i + 1) = 17)) ∨
       ((q i = 8 ∨ q i = 17) ∧ (q (i + 1) = 1 ∨ q (i + 1) = 10)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHStepData

example (W P : Nat) (q h p g u v : Nat → Nat) (i count : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHWalk W P q h p g u v i count ↔
    (∀ t, t < count → ReversedHNineAt W P q h p g u v (i + t)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHWalk

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHExitData W P q h p g u v i j ↔
    (GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  ∃ count, 0 < count ∧ i + count ≤ j ∧
    ReversedHWalk W P q h p g u v i count ∧
    ReversedHStepData W P q h p g u v (i + count - 1) j ∧
    ((i + count = j ∧ ReversedHLowAt W P q h p g u v (i + count)) ∨
      (i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.ReversedHExitData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedHNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ReversedHStepData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHNineTransport.reversed_h_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.reversed_h_step

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedHNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ReversedHNineAt W P q h p g u v i ∧
    ReversedHExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHNineTransport.reversed_h_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.reversed_h_to_existing_exit

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : i < W) (old : SixReturnAt W P q h p g u v i) :
    SixReturnAt W P q h p g u v i ∧ ReversedHNineAt W P q h p g u v i := by
  exact Direct196Nongrowth.TwoEntryReversedHNineTransport.six_return_reversed_h W P q h p g u v i hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.six_return_reversed_h

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (old : FifteenNineContinuationData L W P a r u v q h p g)
    (band : GrowingCoupledNineAt W P q h p g 8) :
    EightEntrySystem L W P a r u v q h p g ∧
    FifteenNineContinuationData L W P a r u v q h p g ∧
    ReversedHNineAt W P q h p g u v 8 := by
  exact Direct196Nongrowth.TwoEntryReversedHNineTransport.existing_fifteen_nine_reversed_h L W P a r u v q h p g system old band

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.existing_fifteen_nine_reversed_h

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryReversedHNineTransport.SeventeenReversedHData L W P a r u v q h p g ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ((q 7 = 15 → a 7 = 9 →
        FifteenNineContinuationData L W P a r u v q h p g ∧
        ReversedHExitData W P q h p g u v 8 (3 + k)) ∧
      (q 7 = 10 →
        ∀ count, 0 < count → 7 + 2 * count ≤ 3 + k →
          TenPhaseWalk W P q h p g u v 7 count →
          q (7 + 2 * count) = 6 →
          SixDepartureData W P q h p g u v (7 + 2 * count) (3 + k) ∧
          ((3 + k = 7 + 2 * count + 1) ∨
            ReversedHExitData W P q h p g u v (7 + 2 * count + 2) (3 + k))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.SeventeenReversedHData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryReversedHNineTransport.seventeen_fifteen_reversed_h_transport L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryReversedHNineTransport.seventeen_fifteen_reversed_h_transport



set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedHFourTransport.H4CellsAt W P q h p g u v i ↔
    (0 < i ∧ i < W ∧ TrueUVAt W u v q i ∧
  ((q i) ≤ 18 ∧ (carry q i) ≤ 1 ∧ (carry q (W - (i - 1))) ≤ 1 ∧ (carry q (i + 1)) ≤ 1 ∧ (carry q (W - i)) ≤ 1 ∧ (carry q (W - (i + 1))) ≤ 1 ∧
    (carry q (i + 1)) = ((q i) + (carry q i)) / 10 ∧ (carry q (W - i)) = ((q i) + (carry q (W - (i + 1)))) / 10 ∧
    (h i) + 10 * ((carry q (i + 1)) + (carry q (W - (i - 1)))) = (q i) + (q (i - 1)) + (carry q i) + (carry q (W - i))) ∧
  ((h i) ≤ 18 ∧ (carry h i) ≤ 1 ∧ (carry h (P - i)) ≤ 1 ∧ (carry h (i + 1)) ≤ 1 ∧ (carry h (P - (i + 1))) ≤ 1 ∧
    (carry h (i + 1)) = ((h i) + (carry h i)) / 10 ∧ (carry h (P - i)) = ((h i) + (carry h (P - (i + 1)))) / 10 ∧
    (p i) + 10 * ((carry h (i + 1)) + (carry h (P - i))) = 2 * (h i) + (carry h i) + (carry h (P - (i + 1)))) ∧
  ((p i) ≤ 18 ∧ (carry p i) ≤ 1 ∧ (carry p (P - i)) ≤ 1 ∧ (carry p (i + 1)) ≤ 1 ∧ (carry p (P - (i + 1))) ≤ 1 ∧
    (carry p (i + 1)) = ((p i) + (carry p i)) / 10 ∧ (carry p (P - i)) = ((p i) + (carry p (P - (i + 1)))) / 10 ∧
    (g i) + 10 * ((carry p (i + 1)) + (carry p (P - i))) = 2 * (p i) + (carry p i) + (carry p (P - (i + 1))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.H4CellsAt

example (W P : Nat) (q h p g u v : Nat → Nat)
    (i base hValue pValue hl hb pl pb : Nat) :
    Direct196Nongrowth.TwoEntryReversedHFourTransport.H4NineAt W P q h p g u v i base hValue pValue hl hb pl pb ↔
    (GrowingCoupledNineAt W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  h i = hValue ∧ p i = pValue ∧ (q i = base ∨ q i = base + 9) ∧
  carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10 ∧
  carry h (i + 1) = hl ∧ carry h (P - (i + 1)) = hb ∧
  carry p (i + 1) = pl ∧ carry p (P - (i + 1)) = pb) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.H4NineAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i kind : Nat) :
    Direct196Nongrowth.TwoEntryReversedHFourTransport.H4LowAt W P q h p g u v i kind ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  ((kind = 1 ∧ carry h i = 0 ∧ carry h (P - i) = 0 ∧
      carry p i = 0 ∧ carry p (P - i) = 1 ∧
      5 ≤ h i ∧ h i ≤ 6 ∧ 10 ≤ p i ∧ p i ≤ 12 ∧
      carry h (i + 1) = 0 ∧ carry p (i + 1) = 1 ∧
      (q i = 2 ∨ q i = 3 ∨ q i = 11 ∨ q i = 12) ∧
      carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10) ∨
   (kind = 2 ∧ carry h i = 0 ∧ carry h (P - i) = 0 ∧
      carry p i = 1 ∧ carry p (P - i) = 1 ∧
      4 ≤ h i ∧ h i ≤ 5 ∧ 9 ≤ p i ∧ p i ≤ 11 ∧
      carry h (i + 1) = 0 ∧ carry p (i + 1) = 1 ∧
      (q i = 0 ∨ q i = 1 ∨ q i = 9 ∨ q i = 10) ∧
      (q i = 9 → q (i - 1) = 13 ∧ carry q i = 1 ∧
        carry q (W - (i - 1)) = 1 ∧ carry q (i + 1) = 1 ∧
        carry q (W - i) = 1 ∧ carry q (W - (i + 1)) = 1)) ∨
   (kind = 4 ∧ carry h i = 0 ∧ carry h (P - i) = 1 ∧
      carry p i = 1 ∧ carry p (P - i) = 0 ∧
      h i = 10 ∧ p i ≤ 1 ∧ 1 ≤ g i ∧ g i ≤ 4 ∧
      carry h (i + 1) = 1 ∧ carry h (P - (i + 1)) = p i ∧
      carry p (i + 1) = 0 ∧
      g i = 1 + 2 * p i + carry p (P - (i + 1)) ∧
      ((q i = 9 ∧ q (i - 1) = 1 ∧ carry q i = 0 ∧
        carry q (W - (i - 1)) = 0 ∧ carry q (i + 1) = 0 ∧
        carry q (W - i) = 0 ∧ carry q (W - (i + 1)) = 0) ∨
       (q i = 18 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.H4LowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (s j : Nat) :
    Direct196Nongrowth.TwoEntryReversedHFourTransport.H4TransportData W P q h p g u v s j ↔
    (ReversedHDepartureAt W P q h p g u v s ∧ h s = 4 ∧
  ((j = s + 1 ∧ H4LowAt W P q h p g u v (s + 1) 1) ∨
   (s + 1 < j ∧ H4NineAt W P q h p g u v (s + 1) 1 4 9 0 1 0 1 ∧
      s + 2 < j ∧ H4NineAt W P q h p g u v (s + 2) 8 9 9 0 1 0 1 ∧
      FlatNineAt P h p g (s + 2)) ∨
   (s + 1 < j ∧ H4NineAt W P q h p g u v (s + 1) 4 7 14 0 0 1 1 ∧
      ((j = s + 2 ∧ H4LowAt W P q h p g u v (s + 2) 2) ∨
       (s + 2 < j ∧ H4NineAt W P q h p g u v (s + 2) 3 7 14 0 0 1 0 ∧
        s + 3 < j ∧ H4NineAt W P q h p g u v (s + 3) 1 4 9 0 1 1 0 ∧
        ((j = s + 4 ∧ H4LowAt W P q h p g u v (s + 4) 4) ∨
         (s + 4 < j ∧ H4NineAt W P q h p g u v (s + 4) 8 9 9 0 1 1 0 ∧
          ¬ FlatNineAt P h p g (s + 4)))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.H4TransportData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (s j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : s ≤ j) (room : j < W)
    (departure : ReversedHDepartureAt W P q h p g u v s)
    (four : h s = 4)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, s ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    ReversedHDepartureAt W P q h p g u v s ∧
      H4TransportData W P q h p g u v s j := by
  exact Direct196Nongrowth.TwoEntryReversedHFourTransport.h_four_departure_transport W P q h p g u v s j ctx hu hv cu cv uv vq limit room departure four exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.h_four_departure_transport

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedHFourTransport.ReversedHFourResolvedData W P q h p g u v i j ↔
    (∃ count, 0 < count ∧ i + count ≤ j ∧
    ReversedHWalk W P q h p g u v i count ∧
    ReversedHStepData W P q h p g u v (i + count - 1) j ∧
    ((i + count = j ∧ ReversedHLowAt W P q h p g u v (i + count)) ∨
      (i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧
        h (i + count) = 6) ∨
      (i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧
        h (i + count) = 4 ∧ H4TransportData W P q h p g u v (i + count) j))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.ReversedHFourResolvedData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (old : ReversedHExitData W P q h p g u v i j) :
    ReversedHExitData W P q h p g u v i j ∧
      ReversedHFourResolvedData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHFourTransport.reversed_h_exit_resolve_four W P q h p g u v i j ctx hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.reversed_h_exit_resolve_four

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedHNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    (ReversedHNineAt W P q h p g u v i ∧
    ReversedHExitData W P q h p g u v i j) ∧ ReversedHFourResolvedData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHFourTransport.reversed_h_to_existing_exit_resolve_four W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHFourTransport.reversed_h_to_existing_exit_resolve_four



set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPEightLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 0 ∧ carry h (P - i) = 1 ∧
  carry p i = 1 ∧ carry p (P - i) = 0 ∧
  h i = 10 ∧ p i ≤ 1 ∧ 1 ≤ g i ∧ g i ≤ 4 ∧
  carry h (i + 1) = 1 ∧ carry h (P - (i + 1)) = p i ∧
  carry p (i + 1) = 0 ∧
  g i = 1 + 2 * p i + carry p (P - (i + 1)) ∧
  (q i = 2 ∨ q i = 11) ∧
  carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10 ∧
  ((q (i - 1) = 8 ∧ carry q i = 0 ∧ carry q (W - (i - 1)) = 0) ∨
   (q (i - 1) = 17 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPEightLowAt

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 8 9 9 0 1 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H4NineAt W P q h p g u v i 8 9 9 0 1 1 0 ∧
    ((j = i + 1 ∧ ReversedPEightLowAt W P q h p g u v (i + 1)) ∨
     (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 1 9 9 0 1 1 0) ∨
     (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 6 14 9 1 1 1 0)) := by
  exact Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_eight_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_eight_step

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPNineAt W P q h p g u v i ↔
    (H4NineAt W P q h p g u v i 1 9 9 0 1 1 0 ∨
  H4NineAt W P q h p g u v i 8 9 9 0 1 1 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPNineAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPLowAt W P q h p g u v i ↔
    (H4LowAt W P q h p g u v i 4 ∨ ReversedPEightLowAt W P q h p g u v i) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPDepartureAt W P q h p g u v i ↔
    (H4NineAt W P q h p g u v i 6 14 9 1 1 1 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPDepartureAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPStepData W P q h p g u v i j ↔
    (ReversedPNineAt W P q h p g u v i ∧
  ((j = i + 1 ∧ ReversedPLowAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ ReversedPDepartureAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ ReversedPNineAt W P q h p g u v (i + 1) ∧
     ((H4NineAt W P q h p g u v i 1 9 9 0 1 1 0 ∧
       H4NineAt W P q h p g u v (i + 1) 8 9 9 0 1 1 0) ∨
      (H4NineAt W P q h p g u v i 8 9 9 0 1 1 0 ∧
       H4NineAt W P q h p g u v (i + 1) 1 9 9 0 1 1 0))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPStepData

example (W P : Nat) (q h p g u v : Nat → Nat) (i count : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPWalk W P q h p g u v i count ↔
    (∀ t, t < count → ReversedPNineAt W P q h p g u v (i + t)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPWalk

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPExitData W P q h p g u v i j ↔
    (GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  ∃ count, 0 < count ∧ i + count ≤ j ∧
    ReversedPWalk W P q h p g u v i count ∧
    ReversedPStepData W P q h p g u v (i + count - 1) j ∧
    ((i + count = j ∧ ReversedPLowAt W P q h p g u v (i + count)) ∨
      (i + count < j ∧ ReversedPDepartureAt W P q h p g u v (i + count)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.ReversedPExitData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedPNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    ReversedPStepData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_step

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedPNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ReversedPNineAt W P q h p g u v i ∧
      ReversedPExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_to_existing_exit

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 8 9 9 0 1 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    H4NineAt W P q h p g u v i 8 9 9 0 1 1 0 ∧
      ReversedPExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_eight_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedPNineTransport.reversed_p_eight_to_existing_exit



set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedPDepartureTransport.ReversedPHighLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 1 ∧ carry h (P - i) = 1 ∧
  carry p i = 1 ∧ carry p (P - i) = 0 ∧
  carry h (i + 1) = 1 ∧ carry p (i + 1) = 0 ∧
  g i = 2 * p i + 1 + carry p (P - (i + 1)) ∧
  carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10 ∧
  ((q (i - 1) = 6 ∧ carry q i = 0 ∧ carry q (W - (i - 1)) = 0) ∨
   (q (i - 1) = 15 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1)) ∧
  ((h i = 9 ∧ p i = 0 ∧ 1 ≤ g i ∧ g i ≤ 2 ∧
      carry h (P - (i + 1)) = 1 ∧ (q i = 3 ∨ q i = 12)) ∨
   (h i = 10 ∧ p i = 1 ∧ 3 ≤ g i ∧ g i ≤ 4 ∧
      carry h (P - (i + 1)) = 0 ∧ (q i = 4 ∨ q i = 13)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPDepartureTransport.ReversedPHighLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedPDepartureTransport.ReversedPHighStepData W P q h p g u v i j ↔
    (ReversedPDepartureAt W P q h p g u v i ∧
  ((j = i + 1 ∧ ReversedPHighLowAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 5 11 4 1 1 0 0) ∨
   (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 8 14 9 1 0 1 0))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedPDepartureTransport.ReversedPHighStepData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedPDepartureAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    ReversedPHighStepData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedPDepartureTransport.reversed_p_departure_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedPDepartureTransport.reversed_p_departure_step



set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryReversedPHighNineReduction

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 8 14 9 1 0 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H4NineAt W P q h p g u v i 8 14 9 1 0 1 0 ∧
    i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 1 9 9 1 0 1 0 := by
  exact Direct196Nongrowth.TwoEntryReversedPHighNineReduction.reversed_p_high_nine_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedPHighNineReduction.reversed_p_high_nine_step


set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryReversedPHighNineReduction
open Direct196Nongrowth.TwoEntryBothReversedNineTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 1 ∧ carry h (P - i) = 0 ∧
  carry p i = 1 ∧ carry p (P - i) = 0 ∧
  h i = 0 ∧ p i = 1 ∧ 3 ≤ g i ∧ g i ≤ 4 ∧
  carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 0 ∧
  carry p (i + 1) = 0 ∧ g i = 3 + carry p (P - (i + 1)) ∧
  q i = 9 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 0 ∧
  carry q (W - (i + 1)) = 0 ∧ q (i - 1) = 10 ∧
  carry q i = 1 ∧ carry q (W - (i - 1)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedOneFourAt W P q h p g u v i ↔
    (GrowingCoupledNineAt W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 1 ∧ carry h (P - i) = 0 ∧
  carry p i = 1 ∧ carry p (P - i) = 0 ∧
  h i = 1 ∧ p i = 4 ∧
  carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 1 ∧
  carry p (i + 1) = 0 ∧ carry p (P - (i + 1)) = 0 ∧
  ((q (i - 1) = 1 ∧ carry q i = 0 ∧ carry q (W - (i - 1)) = 0) ∨
   (q (i - 1) = 10 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1)) ∧
  ((q i = 0 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0) ∨
   (q i = 9 ∧ q (i - 1) = 10 ∧ carry q i = 1 ∧
     carry q (W - (i - 1)) = 1 ∧ carry q (i + 1) = 1 ∧
     carry q (W - i) = 1 ∧ carry q (W - (i + 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedOneFourAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedNineAt W P q h p g u v i ↔
    (H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∨
  H4NineAt W P q h p g u v i 8 9 9 1 0 1 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedNineAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedDepartureAt W P q h p g u v i ↔
    (BothReversedOneFourAt W P q h p g u v i ∨
  H4NineAt W P q h p g u v i 3 4 9 0 0 1 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedDepartureAt

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 1 9 9 1 0 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∧
    ((j = i + 1 ∧ BothReversedLowAt W P q h p g u v (i + 1)) ∨
     (i + 1 < j ∧ BothReversedDepartureAt W P q h p g u v (i + 1)) ∨
     (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 8 9 9 1 0 1 0)) := by
  exact Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_one_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_one_step

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 8 9 9 1 0 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H4NineAt W P q h p g u v i 8 9 9 1 0 1 0 ∧
    i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 1 9 9 1 0 1 0 := by
  exact Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_eight_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_eight_step

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedStepData W P q h p g u v i j ↔
    (BothReversedNineAt W P q h p g u v i ∧
  ((j = i + 1 ∧ BothReversedLowAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ BothReversedDepartureAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ BothReversedNineAt W P q h p g u v (i + 1) ∧
     ((H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∧
       H4NineAt W P q h p g u v (i + 1) 8 9 9 1 0 1 0) ∨
      (H4NineAt W P q h p g u v i 8 9 9 1 0 1 0 ∧
       H4NineAt W P q h p g u v (i + 1) 1 9 9 1 0 1 0))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedStepData

example (W P : Nat) (q h p g u v : Nat → Nat) (i count : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedWalk W P q h p g u v i count ↔
    (∀ t, t < count → BothReversedNineAt W P q h p g u v (i + t)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedWalk

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedExitData W P q h p g u v i j ↔
    (GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  ∃ count, 0 < count ∧ i + count ≤ j ∧
    BothReversedWalk W P q h p g u v i count ∧
    BothReversedStepData W P q h p g u v (i + count - 1) j ∧
    ((i + count = j ∧ BothReversedLowAt W P q h p g u v (i + count)) ∨
      (i + count < j ∧ BothReversedDepartureAt W P q h p g u v (i + count)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.BothReversedExitData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : BothReversedNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    BothReversedStepData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_step

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : BothReversedNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    BothReversedNineAt W P q h p g u v i ∧
      BothReversedExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_to_existing_exit

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 1 9 9 1 0 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    H4NineAt W P q h p g u v i 1 9 9 1 0 1 0 ∧
      BothReversedExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_one_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedNineTransport.both_reversed_one_to_existing_exit

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryReversedPHighNineReduction
open Direct196Nongrowth.TwoEntryBothReversedNineTransport
open Direct196Nongrowth.TwoEntryBothReversedOneFourExit

set_option autoImplicit false
set_option Elab.async false

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedOneFourExit.OneFourLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 0 ∧ carry h (P - i) = 1 ∧
  carry p i = 0 ∧ carry p (P - i) = 0 ∧
  h i = 10 ∧ p i ≤ 1 ∧
  carry h (i + 1) = 1 ∧ carry p (i + 1) = 0 ∧
  p i = carry h (P - (i + 1)) ∧
  g i = 2 * p i + carry p (P - (i + 1)) ∧ g i ≤ 3 ∧
  q i = 9 ∧ q (i - 1) = 0 ∧
  carry q i = 0 ∧ carry q (W - (i - 1)) = 0 ∧
  carry q (i + 1) = 0 ∧ carry q (W - i) = 1 ∧
  carry q (W - (i + 1)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedOneFourExit.OneFourLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedOneFourExit.OneFourExitData W P q h p g u v i j ↔
    (BothReversedOneFourAt W P q h p g u v i ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧
  i < j ∧ j = i + 1 ∧
  q i = 0 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0 ∧
  carry q (W - (i + 1)) = 1 ∧
  OneFourLowAt W P q h p g u v (i + 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedOneFourExit.OneFourExitData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : BothReversedOneFourAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    OneFourExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryBothReversedOneFourExit.one_four_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedOneFourExit.one_four_to_existing_exit

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryH11RejoinTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryH11RejoinTransport.H11FirstLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 1 ∧ carry h (P - i) = 1 ∧
  carry p i = 0 ∧ carry p (P - i) = 0 ∧
  carry h (i + 1) = 1 ∧ carry p (i + 1) = 0 ∧
  carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10 ∧
  ((q (i - 1) = 5 ∧ carry q i = 0 ∧ carry q (W - (i - 1)) = 0) ∨
   (q (i - 1) = 14 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1)) ∧
  ((h i = 9 ∧ p i = 0 ∧ g i ≤ 1 ∧ carry h (P - (i + 1)) = 1 ∧
      g i = carry p (P - (i + 1)) ∧ (q i = 4 ∨ q i = 13)) ∨
   (h i = 10 ∧ p i = 1 ∧ 2 ≤ g i ∧ g i ≤ 3 ∧
      carry h (P - (i + 1)) = 0 ∧
      g i = 2 + carry p (P - (i + 1)) ∧ (q i = 5 ∨ q i = 14)) ∨
   (h i = 10 ∧ p i = 2 ∧ g i = 4 ∧ carry h (P - (i + 1)) = 1 ∧
      carry p (P - (i + 1)) = 0 ∧ (q i = 5 ∨ q i = 14)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryH11RejoinTransport.H11FirstLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryH11RejoinTransport.H11SecondLowAt W P q h p g u v i ↔
    (GrowingCoupledLowExit W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧
  carry h i = 1 ∧ carry h (P - i) = 1 ∧
  carry p i = 0 ∧ carry p (P - i) = 1 ∧
  carry h (i + 1) = 1 ∧ carry p (i + 1) = 1 ∧
  ((q (i - 1) = 6 ∧ carry q i = 0 ∧ carry q (W - (i - 1)) = 0) ∨
   (q (i - 1) = 15 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1)) ∧
  ((h i = 14 ∧ p i = 10 ∧ g i ≤ 1 ∧ carry h (P - (i + 1)) = 1 ∧
      g i = carry p (P - (i + 1)) ∧ (q i = 8 ∨ q i = 17) ∧
      carry q (i + 1) = q i / 10 ∧ carry q (W - i) = q i / 10) ∨
   (h i = 15 ∧
     ((p i = 11 ∧ 2 ≤ g i ∧ g i ≤ 3 ∧ carry h (P - (i + 1)) = 0 ∧
         g i = 2 + carry p (P - (i + 1))) ∨
      (p i = 12 ∧ g i = 4 ∧ carry h (P - (i + 1)) = 1 ∧
         carry p (P - (i + 1)) = 0)) ∧
     ((q i = 18 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1) ∨
      (q i = 9 ∧ q (i - 1) = 6 ∧ carry q i = 0 ∧
        carry q (W - (i - 1)) = 0 ∧ carry q (i + 1) = 0 ∧
        carry q (W - i) = 0 ∧ carry q (W - (i + 1)) = 0))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryH11RejoinTransport.H11SecondLowAt

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 5 11 4 1 1 0 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H4NineAt W P q h p g u v i 5 11 4 1 1 0 0 ∧
    ((j = i + 1 ∧ H11FirstLowAt W P q h p g u v (i + 1)) ∨
     (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 6 11 4 1 1 0 1)) := by
  exact Direct196Nongrowth.TwoEntryH11RejoinTransport.h11_first_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryH11RejoinTransport.h11_first_step

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 6 11 4 1 1 0 1)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H4NineAt W P q h p g u v i 6 11 4 1 1 0 1 ∧
    ((j = i + 1 ∧ H11SecondLowAt W P q h p g u v (i + 1)) ∨
     (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 8 14 9 1 0 0 1 ∧
       ReversedHNineAt W P q h p g u v (i + 1))) := by
  exact Direct196Nongrowth.TwoEntryH11RejoinTransport.h11_second_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryH11RejoinTransport.h11_second_step

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryH11RejoinTransport.H11RejoinData W P q h p g u v i j ↔
    (H4NineAt W P q h p g u v i 5 11 4 1 1 0 0 ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧
  ((j = i + 1 ∧ H11FirstLowAt W P q h p g u v (i + 1)) ∨
   (i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 6 11 4 1 1 0 1 ∧
     ((j = i + 2 ∧ H11SecondLowAt W P q h p g u v (i + 2)) ∨
      (i + 2 < j ∧ H4NineAt W P q h p g u v (i + 2) 8 14 9 1 0 0 1 ∧
        ReversedHNineAt W P q h p g u v (i + 2) ∧
        ReversedHExitData W P q h p g u v (i + 2) j))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryH11RejoinTransport.H11RejoinData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 5 11 4 1 1 0 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    H11RejoinData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryH11RejoinTransport.h11_rejoin_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryH11RejoinTransport.h11_rejoin_to_existing_exit

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHSixExit

example (x previous h p g l outer qo qb qi hl hb pl pb : Nat) :
    Direct196Nongrowth.TwoEntryReversedHSixExit.H6FollowingPorts x previous h p g l outer qo qb qi hl hb pl pb ↔
    (((previous = 5 ∧ l = 0 ∧ outer = 0) ∨
    (previous = 14 ∧ l = 1 ∧ outer = 1)) ∧
  ((x) ≤ 18 ∧ (l) ≤ 1 ∧ (outer) ≤ 1 ∧ (qo) ≤ 1 ∧ (qb) ≤ 1 ∧ (qi) ≤ 1 ∧
  (qo) = ((x) + (l)) / 10 ∧ (qb) = ((x) + (qi)) / 10 ∧
  (h) + 10 * ((qo) + (outer)) = (x) + (previous) + (l) + (qb)) ∧
  ((h) ≤ 18 ∧ (0) ≤ 1 ∧ (1) ≤ 1 ∧ (hl) ≤ 1 ∧ (hb) ≤ 1 ∧
  (hl) = ((h) + (0)) / 10 ∧ (1) = ((h) + (hb)) / 10 ∧
  (p) + 10 * ((hl) + (1)) = 2 * (h) + (0) + (hb)) ∧
  ((p) ≤ 18 ∧ (1) ≤ 1 ∧ (1) ≤ 1 ∧ (pl) ≤ 1 ∧ (pb) ≤ 1 ∧
  (pl) = ((p) + (1)) / 10 ∧ (1) = ((p) + (pb)) / 10 ∧
  (g) + 10 * ((pl) + (1)) = 2 * (p) + (1) + (pb)) ∧
  g ≤ 4 ∧
  ((h = 9 ∧ p = 9 ∧ g = 0 ∧ hl = 0 ∧ hb = 1 ∧ pl = 1 ∧ pb = 1 ∧
      ((x = 4 ∧ qo = 0 ∧ qb = 0) ∨ (x = 13 ∧ qo = 1 ∧ qb = 1))) ∨
    (h = 14 ∧ p = 9 ∧ g = 0 ∧ hl = 1 ∧ hb = 1 ∧ pl = 1 ∧ pb = 1 ∧
      ((x = 9 ∧ previous = 5 ∧ l = 0 ∧ outer = 0 ∧ qo = 0 ∧ qb = 0 ∧ qi = 0) ∨
        (x = 18 ∧ qo = 1 ∧ qb = 1))) ∨
    (h = 15 ∧ x = 9 ∧ previous = 5 ∧ l = 0 ∧ outer = 0 ∧
      qo = 0 ∧ qb = 1 ∧ qi = 1 ∧ hl = 1 ∧ pl = 1 ∧
      p = 10 + hb ∧ g = 1 + 2 * hb + pb))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHSixExit.H6FollowingPorts

example (W P : Nat) (q h p g u v : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryReversedHSixExit.H6FollowingAt W P q h p g u v s ↔
    (GrowingCoupledLowExit W P q h p g (s + 1) ∧
  TrueUVAt W u v q (s + 1) ∧
  carry h (s + 1) = 0 ∧ carry h (P - (s + 1)) = 1 ∧
  carry p (s + 1) = 1 ∧ carry p (P - (s + 1)) = 1 ∧
  H6FollowingPorts (q (s + 1)) (q s) (h (s + 1)) (p (s + 1)) (g (s + 1))
    (carry q (s + 1)) (carry q (W - s)) (carry q (s + 2))
    (carry q (W - (s + 1))) (carry q (W - (s + 2)))
    (carry h (s + 2)) (carry h (P - (s + 2)))
    (carry p (s + 2)) (carry p (P - (s + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHSixExit.H6FollowingAt

example
    (W P : Nat) (q h p g u v : Nat → Nat) (s j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ i, i < W → nextColumns u W i = v i)
    (vq : ∀ i, i < W → nextColumns v W i = q i)
    (limit : s ≤ j) (room : j < W)
    (departure : ReversedHDepartureAt W P q h p g u v s)
    (six : h s = 6)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ i, s ≤ i → i < j → GrowingCoupledNineAt W P q h p g i) :
    ReversedHDepartureAt W P q h p g u v s ∧
      j = s + 1 ∧ H6FollowingAt W P q h p g u v s := by
  exact Direct196Nongrowth.TwoEntryReversedHSixExit.h_six_departure_to_same_exit W P q h p g u v s j ctx hu hv cu cv uv vq limit room departure six exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHSixExit.h_six_departure_to_same_exit

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedHSixExit.ReversedHSixResolvedData W P q h p g u v i j ↔
    (∃ count, 0 < count ∧ i + count ≤ j ∧
    ReversedHWalk W P q h p g u v i count ∧
    ReversedHStepData W P q h p g u v (i + count - 1) j ∧
    ((i + count = j ∧ ReversedHLowAt W P q h p g u v (i + count)) ∨
      (i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧
        h (i + count) = 4) ∨
      (i + count < j ∧ i + count + 1 = j ∧
        ReversedHDepartureAt W P q h p g u v (i + count) ∧
        h (i + count) = 6 ∧ H6FollowingAt W P q h p g u v (i + count)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHSixExit.ReversedHSixResolvedData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (old : ReversedHExitData W P q h p g u v i j) :
    ReversedHExitData W P q h p g u v i j ∧
      ReversedHSixResolvedData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHSixExit.reversed_h_exit_resolve_six W P q h p g u v i j ctx hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryReversedHSixExit.reversed_h_exit_resolve_six

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedHNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    (ReversedHNineAt W P q h p g u v i ∧
    ReversedHExitData W P q h p g u v i j) ∧ ReversedHSixResolvedData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHSixExit.reversed_h_to_existing_exit_resolve_six W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHSixExit.reversed_h_to_existing_exit_resolve_six

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryReversedPHighNineReduction
open Direct196Nongrowth.TwoEntryBothReversedFourRejoin

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryBothReversedFourRejoin.BothReversedFourRejoinData W P q h p g u v i j ↔
    (H4NineAt W P q h p g u v i 3 4 9 0 0 1 0 ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧
  i + 1 < j ∧
  H4NineAt W P q h p g u v (i + 1) 1 4 9 0 1 1 0 ∧
  ((j = i + 2 ∧ H4LowAt W P q h p g u v (i + 2) 4) ∨
   (i + 2 < j ∧
    H4NineAt W P q h p g u v (i + 2) 8 9 9 0 1 1 0 ∧
    ¬ FlatNineAt P h p g (i + 2) ∧
    ReversedPNineAt W P q h p g u v (i + 2) ∧
    ReversedPExitData W P q h p g u v (i + 2) j))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryBothReversedFourRejoin.BothReversedFourRejoinData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (state : H4NineAt W P q h p g u v i 3 4 9 0 0 1 0)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    BothReversedFourRejoinData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryBothReversedFourRejoin.h4_rejoin_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryBothReversedFourRejoin.h4_rejoin_to_existing_exit

set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryReversedPHighNineReduction
open Direct196Nongrowth.TwoEntryBothReversedNineTransport
open Direct196Nongrowth.TwoEntryBothReversedOneFourExit
open Direct196Nongrowth.TwoEntryH11RejoinTransport
open Direct196Nongrowth.TwoEntryBothReversedFourRejoin

example (walk step : Nat → Nat → Prop) (low departure : Nat → Prop)
    (i j t : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.UniformEndpointAt walk step low departure i j t ↔
    (∃ count, 0 < count ∧ i + count ≤ j ∧
    walk i count ∧ step (i + count - 1) j ∧
    ((i + count = j ∧ low (i + count)) ∨
      (i + count < j ∧ departure (i + count))) ∧
    t = i + count) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.UniformEndpointAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterStateAt W P q h p g u v i ↔
    (ReversedHNineAt W P q h p g u v i ∨
  ReversedHDepartureAt W P q h p g u v i ∨
  ReversedPNineAt W P q h p g u v i ∨
  ReversedPDepartureAt W P q h p g u v i ∨
  H4NineAt W P q h p g u v i 5 11 4 1 1 0 0 ∨
  H4NineAt W P q h p g u v i 8 14 9 1 0 1 0 ∨
  BothReversedNineAt W P q h p g u v i ∨
  BothReversedOneFourAt W P q h p g u v i ∨
  H4NineAt W P q h p g u v i 3 4 9 0 0 1 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterStateAt

example (W P : Nat) (q h p g u v : Nat → Nat) (t : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterLowAt W P q h p g u v t ↔
    (ReversedHLowAt W P q h p g u v t ∨
  (∃ kind, H4LowAt W P q h p g u v t kind) ∨
  (∃ s, t = s + 1 ∧ H6FollowingAt W P q h p g u v s) ∨
  ReversedPLowAt W P q h p g u v t ∨
  ReversedPHighLowAt W P q h p g u v t ∨
  H11FirstLowAt W P q h p g u v t ∨
  H11SecondLowAt W P q h p g u v t ∨
  BothReversedLowAt W P q h p g u v t ∨
  OneFourLowAt W P q h p g u v t) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterLowAt

example (W P : Nat) (q h p g u v : Nat → Nat) (t : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterDirectFlatAt W P q h p g u v t ↔
    (H4NineAt W P q h p g u v t 8 9 9 0 1 0 1 ∧
  FlatNineAt P h p g t) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterDirectFlatAt

example (W P : Nat) (q h p g u v : Nat → Nat) (t j : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterTerminalAt W P q h p g u v t j ↔
    ((t = j ∧ GrowingCoupledLowExit W P q h p g t ∧
    ClusterLowAt W P q h p g u v t) ∨
  (t < j ∧ ClusterDirectFlatAt W P q h p g u v t)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterTerminalAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i t j : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterEdgeAt W P q h p g u v i t j ↔
    (i < t ∧ t ≤ j ∧
  ((ReversedHNineAt W P q h p g u v i ∧
      ReversedHExitData W P q h p g u v i j ∧
      UniformEndpointAt
        (ReversedHWalk W P q h p g u v)
        (ReversedHStepData W P q h p g u v)
        (ReversedHLowAt W P q h p g u v)
        (ReversedHDepartureAt W P q h p g u v) i j t) ∨
   (H4TransportData W P q h p g u v i j ∧
     ((t = i + 1 ∧ H4LowAt W P q h p g u v t 1) ∨
      (t = i + 2 ∧ ClusterDirectFlatAt W P q h p g u v t) ∨
      (t = i + 2 ∧ H4LowAt W P q h p g u v t 2) ∨
      (t = i + 4 ∧ H4LowAt W P q h p g u v t 4) ∨
      (t = i + 4 ∧ H4NineAt W P q h p g u v t 8 9 9 0 1 1 0 ∧
        ¬ FlatNineAt P h p g t))) ∨
   (ReversedHDepartureAt W P q h p g u v i ∧ h i = 6 ∧
      j = i + 1 ∧ H6FollowingAt W P q h p g u v i ∧ t = j) ∨
   (ReversedPNineAt W P q h p g u v i ∧
      ReversedPExitData W P q h p g u v i j ∧
      UniformEndpointAt
        (ReversedPWalk W P q h p g u v)
        (ReversedPStepData W P q h p g u v)
        (ReversedPLowAt W P q h p g u v)
        (ReversedPDepartureAt W P q h p g u v) i j t) ∨
   (ReversedPHighStepData W P q h p g u v i j ∧ t = i + 1) ∨
   (H11RejoinData W P q h p g u v i j ∧
     ((t = i + 1 ∧ H11FirstLowAt W P q h p g u v t) ∨
      (t = i + 2 ∧ H11SecondLowAt W P q h p g u v t) ∨
      (ReversedHExitData W P q h p g u v (i + 2) j ∧
        UniformEndpointAt
          (ReversedHWalk W P q h p g u v)
          (ReversedHStepData W P q h p g u v)
          (ReversedHLowAt W P q h p g u v)
          (ReversedHDepartureAt W P q h p g u v) (i + 2) j t))) ∨
   ((H4NineAt W P q h p g u v i 8 14 9 1 0 1 0 ∧
      i + 1 < j ∧ H4NineAt W P q h p g u v (i + 1) 1 9 9 1 0 1 0) ∧
      t = i + 1) ∨
   (BothReversedNineAt W P q h p g u v i ∧
      BothReversedExitData W P q h p g u v i j ∧
      UniformEndpointAt
        (BothReversedWalk W P q h p g u v)
        (BothReversedStepData W P q h p g u v)
        (BothReversedLowAt W P q h p g u v)
        (BothReversedDepartureAt W P q h p g u v) i j t) ∨
   (OneFourExitData W P q h p g u v i j ∧ t = i + 1) ∨
   (BothReversedFourRejoinData W P q h p g u v i j ∧
     ((t = i + 2 ∧ H4LowAt W P q h p g u v t 4) ∨
      (ReversedPExitData W P q h p g u v (i + 2) j ∧
        UniformEndpointAt
          (ReversedPWalk W P q h p g u v)
          (ReversedPStepData W P q h p g u v)
          (ReversedPLowAt W P q h p g u v)
          (ReversedPDepartureAt W P q h p g u v) (i + 2) j t))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterEdgeAt

example (W P : Nat) (q h p g u v : Nat → Nat)
    (i j count : Nat) (path : Nat → Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterTrace W P q h p g u v i j count path ↔
    (path 0 = i ∧
  ∀ n, n < count →
    ClusterStateAt W P q h p g u v (path n) ∧
    ClusterEdgeAt W P q h p g u v (path n) (path (n + 1)) j) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterTrace

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterResolutionData W P q h p g u v i j ↔
    (ClusterStateAt W P q h p g u v i ∧
  SameGrowingCoupledContext W P q h p g ∧
  Admissible W u ∧ Admissible W v ∧ carry u W = 0 ∧ carry v W = 0 ∧
  (∀ s, s < W → nextColumns u W s = v s) ∧
  (∀ s, s < W → nextColumns v W s = q s) ∧
  i ≤ j ∧ j < W ∧ GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  ∃ count path, 0 < count ∧ count ≤ j - i ∧
    ClusterTrace W P q h p g u v i j count path ∧
    ClusterTerminalAt W P q h p g u v (path count) j) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.ClusterResolutionData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ClusterStateAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ∃ t, ClusterEdgeAt W P q h p g u v i t j ∧
      (ClusterTerminalAt W P q h p g u v t j ∨
        (t < j ∧ ClusterStateAt W P q h p g u v t)) := by
  exact Direct196Nongrowth.TwoEntryReversedClusterCertificate.cluster_macro_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.cluster_macro_step

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ClusterStateAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ClusterResolutionData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedClusterCertificate.cluster_to_classified_terminal W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryReversedClusterCertificate.cluster_to_classified_terminal


open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryTenNextCore
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open DecimalDigits
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth
open SevenColumnKernel.PalindromeBridge
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.TwoEntryGrowingThirdCover
open Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
open Direct196Nongrowth.TwoEntryActualOneNextContraction
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge SevenColumnProjection Agent124.PrefixK
open SevenColumn Agent124.FastPred
open DecimalDigits FoldedDecimal DecimalMass
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumn.Certificate SevenColumnProjection
open Agent124.Forward Agent124.CodeCert Agent124.FwdW3
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures

example (W P : Nat) (q h p g u v : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.FifteenFollowingAt W P q h p g u v s ↔
    (GrowingCoupledNineAt W P q h p g (s + 1) ∧
  h (s + 1) = 14 ∧ p (s + 1) = 9 ∧ g (s + 1) = 9 ∧
  carry h (s + 2) = 1 ∧ carry h (P - (s + 2)) = 0 ∧
  carry p (s + 2) = 0 ∧ carry p (P - (s + 2)) = 1 ∧
  carry u (s + 2) = 1 ∧ carry v (s + 2) = 0 ∧
  ((q (s + 1) = 8 ∧
      v (s + 1) + carry v (W - s) = 4 ∧
      u (s + 1) + (carry u (W - s) + carry v (W - s) + 1) / 2 = 12 ∧
      carry u (W - (s + 2)) =
        (carry u (W - s) + carry v (W - s)) % 2 ∧
      carry v (W - (s + 2)) = carry v (W - s) ∧
      carry q (s + 2) = 0 ∧ carry q (W - (s + 1)) = 0) ∨
    (q (s + 1) = 17 ∧ v (s + 1) = 8 ∧
      u (s + 1) + carry u (W - s) = 14 ∧
      carry u (W - (s + 2)) = carry u (W - s) ∧
      carry v (W - (s + 2)) + carry v (W - s) = 1 ∧
      carry q (s + 2) = 1 ∧ carry q (W - (s + 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.FifteenFollowingAt

example (W P : Nat) (q h p g u v : Nat → Nat) (s j m n : Nat) :
    Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.FifteenDepartureData W P q h p g u v s j m n ↔
    (TenPhaseMiddleAt W P q h p g u v (s - 1) m n ∧
  ((q (s - 1) = 8 ∧
      carry u (W - s) = (m + n) % 2 ∧ carry v (W - s) = n) ∨
    (q (s - 1) = 17 ∧
      carry u (W - s) = m ∧ carry v (W - s) + n = 1)) ∧
  s < W ∧ s + 1 < W ∧ q s = 15 ∧
  h s = 14 ∧ p s = 9 ∧ g s = 9 ∧
  GrowingCoupledNineAt W P q h p g s ∧
  u s = 3 + 10 * carry u (W - s) + 5 * carry v (W - s) ∧
  v s = 7 + 10 * carry v (W - s) ∧
  carry u (s + 1) = carry u (W - s) ∧ carry u (W - (s + 1)) = 1 ∧
  carry v (s + 1) = carry v (W - s) ∧ carry v (W - (s + 1)) = 0 ∧
  carry q (s + 1) = 1 ∧ carry q (W - s) = 1 ∧
  carry h (s + 1) = 1 ∧ carry h (P - (s + 1)) = 1 ∧
  carry p (s + 1) = 0 ∧ carry p (P - (s + 1)) = 1 ∧
  s < j ∧
  ((j = s + 1 ∧ GrowingCoupledLowExit W P q h p g (s + 1)) ∨
    (s + 1 < j ∧ FifteenFollowingAt W P q h p g u v s))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.FifteenDepartureData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.FifteenDepartureRefinement W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 15 →
    ∃ m n, FifteenDepartureData W P q h p g u v (i + 2 * count) j m n) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.FifteenDepartureRefinement

example (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    (TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
      FifteenDepartureRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.ten_phase_fifteen_departure W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.ten_phase_fifteen_departure

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.SeventeenFifteenDeparturePhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    (3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      FifteenDepartureRefinement W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.SeventeenFifteenDeparturePhaseData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.seventeen_fifteen_departure_transport L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture.seventeen_fifteen_departure_transport

example
    (W P : Nat) (q h p g u v : Nat → Nat) (s : Nat)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ i, i < W → nextColumns u W i = v i)
    (vq : ∀ i, i < W → nextColumns v W i = q i)
    (room : s + 1 < W) (old : FifteenFollowingAt W P q h p g u v s) :
    FifteenFollowingAt W P q h p g u v s ∧
      ReversedHNineAt W P q h p g u v (s + 1) := by
  exact Direct196Nongrowth.TwoEntryReversedHFifteenComposition.fifteen_following_reversed_h W P q h p g u v s hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryReversedHFifteenComposition.fifteen_following_reversed_h

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryReversedHFifteenComposition.FifteenReversedHRefinement W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 15 →
    ∃ m n, FifteenDepartureData W P q h p g u v (i + 2 * count) j m n ∧
      ((j = i + 2 * count + 1 ∧
          GrowingCoupledLowExit W P q h p g (i + 2 * count + 1)) ∨
        (i + 2 * count + 1 < j ∧
          FifteenFollowingAt W P q h p g u v (i + 2 * count) ∧
          ReversedHNineAt W P q h p g u v (i + 2 * count + 1) ∧
          ReversedHExitData W P q h p g u v (i + 2 * count + 1) j))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFifteenComposition.FifteenReversedHRefinement

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s)
    (old : FifteenDepartureRefinement W P q h p g u v i j) :
    FifteenDepartureRefinement W P q h p g u v i j ∧
      FifteenReversedHRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHFifteenComposition.fifteen_refinement_reversed_h W P q h p g u v i j ctx hu hv cu cv uv vq room exited before old

#print axioms Direct196Nongrowth.TwoEntryReversedHFifteenComposition.fifteen_refinement_reversed_h

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ((TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
      FifteenDepartureRefinement W P q h p g u v i j) ∧
      FifteenReversedHRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryReversedHFifteenComposition.ten_phase_fifteen_reversed_h W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryReversedHFifteenComposition.ten_phase_fifteen_reversed_h

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryReversedHFifteenComposition.SeventeenFifteenReversedHPhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    FifteenReversedHRefinement W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryReversedHFifteenComposition.SeventeenFifteenReversedHPhaseData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryReversedHFifteenComposition.seventeen_fifteen_reversed_h_departures L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryReversedHFifteenComposition.seventeen_fifteen_reversed_h_departures

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryResolvedHDepartures.ResolvedHCountData W P q h p g u v i j ↔
    (∃ count, 0 < count ∧ i + count ≤ j ∧
    ReversedHWalk W P q h p g u v i count ∧
    ReversedHStepData W P q h p g u v (i + count - 1) j ∧
    ((i + count = j ∧ ReversedHLowAt W P q h p g u v (i + count)) ∨
      (i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧
        h (i + count) = 4 ∧ H4TransportData W P q h p g u v (i + count) j) ∨
      (i + count < j ∧ i + count + 1 = j ∧
        ReversedHDepartureAt W P q h p g u v (i + count) ∧
        h (i + count) = 6 ∧ H6FollowingAt W P q h p g u v (i + count)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.ResolvedHCountData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryResolvedHDepartures.ResolvedHExitData W P q h p g u v i j ↔
    ((ReversedHExitData W P q h p g u v i j ∧
    ReversedHSixResolvedData W P q h p g u v i j) ∧
    ResolvedHCountData W P q h p g u v i j) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.ResolvedHExitData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryResolvedHDepartures.FifteenResolvedHRefinement W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 15 →
    ∃ m n, FifteenDepartureData W P q h p g u v (i + 2 * count) j m n ∧
      ((j = i + 2 * count + 1 ∧
          GrowingCoupledLowExit W P q h p g (i + 2 * count + 1)) ∨
        (i + 2 * count + 1 < j ∧
          FifteenFollowingAt W P q h p g u v (i + 2 * count) ∧
          ReversedHNineAt W P q h p g u v (i + 2 * count + 1) ∧
          ResolvedHExitData W P q h p g u v (i + 2 * count + 1) j))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.FifteenResolvedHRefinement

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryResolvedHDepartures.SeventeenResolvedHData L W P a r u v q h p g ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ((q 7 = 15 → a 7 = 9 →
        FifteenNineContinuationData L W P a r u v q h p g ∧
        ResolvedHExitData W P q h p g u v 8 (3 + k)) ∧
      (q 7 = 10 →
        ∀ count, 0 < count → 7 + 2 * count ≤ 3 + k →
          TenPhaseWalk W P q h p g u v 7 count →
          q (7 + 2 * count) = 6 →
          SixDepartureData W P q h p g u v (7 + 2 * count) (3 + k) ∧
          ((3 + k = 7 + 2 * count + 1) ∨
            ResolvedHExitData W P q h p g u v (7 + 2 * count + 2) (3 + k))) ∧
      (q 7 = 10 → FifteenResolvedHRefinement W P q h p g u v 7 (3 + k)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.SeventeenResolvedHData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (old : ReversedHExitData W P q h p g u v i j) :
    ResolvedHExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryResolvedHDepartures.reversed_h_exit_resolve_all W P q h p g u v i j ctx hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.reversed_h_exit_resolve_all

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (limit : i ≤ j) (room : j < W)
    (state : ReversedHNineAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ((ReversedHNineAt W P q h p g u v i ∧
    ReversedHExitData W P q h p g u v i j) ∧ ReversedHSixResolvedData W P q h p g u v i j) ∧
      ResolvedHCountData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryResolvedHDepartures.reversed_h_to_existing_exit_resolve_all W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.reversed_h_to_existing_exit_resolve_all

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (old : FifteenReversedHRefinement W P q h p g u v i j) :
    FifteenReversedHRefinement W P q h p g u v i j ∧
      FifteenResolvedHRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryResolvedHDepartures.fifteen_refinement_resolve_h W P q h p g u v i j ctx hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.fifteen_refinement_resolve_h

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryResolvedHDepartures.seventeen_fifteen_resolved_h_departures L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryResolvedHDepartures.seventeen_fifteen_resolved_h_departures


open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.ResolvedHClusterData W P q h p g u v i j ↔
    (ResolvedHExitData W P q h p g u v i j ∧
  ClusterResolutionData W P q h p g u v i j ∧
  ∃ selected, (0 < selected ∧ i + selected ≤ j ∧
    ReversedHWalk W P q h p g u v i selected ∧
    ReversedHStepData W P q h p g u v (i + selected - 1) j ∧
    ((i + selected = j ∧ ReversedHLowAt W P q h p g u v (i + selected)) ∨
      (i + selected < j ∧ ReversedHDepartureAt W P q h p g u v (i + selected) ∧
        h (i + selected) = 4 ∧ H4TransportData W P q h p g u v (i + selected) j) ∨
      (i + selected < j ∧ i + selected + 1 = j ∧
        ReversedHDepartureAt W P q h p g u v (i + selected) ∧
        h (i + selected) = 6 ∧ H6FollowingAt W P q h p g u v (i + selected)))) ∧
    ∃ count path, 0 < count ∧ count ≤ j - i ∧
      ClusterTrace W P q h p g u v i j count path ∧
      path 1 = i + selected ∧
      ClusterTerminalAt W P q h p g u v (path count) j) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.ResolvedHClusterData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (old : ResolvedHExitData W P q h p g u v i j) :
    ResolvedHClusterData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.resolved_h_cluster_same_count W P q h p g u v i j ctx hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.resolved_h_cluster_same_count

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.FifteenClusterRefinement W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 15 →
    ∃ m n, FifteenDepartureData W P q h p g u v (i + 2 * count) j m n ∧
      ((j = i + 2 * count + 1 ∧
          GrowingCoupledLowExit W P q h p g (i + 2 * count + 1)) ∨
        (i + 2 * count + 1 < j ∧
          FifteenFollowingAt W P q h p g u v (i + 2 * count) ∧
          ReversedHNineAt W P q h p g u v (i + 2 * count + 1) ∧
          ResolvedHClusterData W P q h p g u v (i + 2 * count + 1) j))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.FifteenClusterRefinement

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (room : j < W) (old : FifteenResolvedHRefinement W P q h p g u v i j) :
    FifteenResolvedHRefinement W P q h p g u v i j ∧
      FifteenClusterRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.fifteen_cluster_attachment W P q h p g u v i j ctx hu hv cu cv uv vq room old

#print axioms Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.fifteen_cluster_attachment

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.SeventeenClusterAttachmentData L W P a r u v q h p g ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ((q 7 = 15 → a 7 = 9 →
        FifteenNineContinuationData L W P a r u v q h p g ∧
        ResolvedHClusterData W P q h p g u v 8 (3 + k)) ∧
      (q 7 = 10 →
        ∀ count, 0 < count → 7 + 2 * count ≤ 3 + k →
          TenPhaseWalk W P q h p g u v 7 count →
          q (7 + 2 * count) = 6 →
          SixDepartureData W P q h p g u v (7 + 2 * count) (3 + k) ∧
          ((3 + k = 7 + 2 * count + 1) ∨
            ResolvedHClusterData W P q h p g u v (7 + 2 * count + 2) (3 + k))) ∧
      (q 7 = 10 → FifteenClusterRefinement W P q h p g u v 7 (3 + k)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.SeventeenClusterAttachmentData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
  ((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.seventeen_cluster_attachment L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryResolvedHClusterAttachment.seventeen_cluster_attachment

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate

example (W : Nat) (u v q : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatUVInverse.EightSeventeenUVAt W u v q i ↔
    (TrueUVAt W u v q i ∧
  carry u i ≤ 1 ∧ carry v i ≤ 1 ∧
  carry u (W - i) ≤ 1 ∧ carry v (W - i) ≤ 1 ∧
  carry u (i + 1) ≤ 1 ∧ carry v (i + 1) ≤ 1 ∧
  carry u (W - (i + 1)) ≤ 1 ∧ carry v (W - (i + 1)) ≤ 1 ∧
  carry u (i + 1) = carry u (W - i) ∧
  carry v (i + 1) = carry v (W - i) ∧
  ((q i = 8 ∧ carry v i = 0 ∧
      v i = 4 + 10 * carry v (W - i) ∧
      u i + carry u i = 2 + 5 * carry v (W - i) + 10 * carry u (W - i) ∧
      carry u (W - (i + 1)) = carry u i ∧
      carry v (W - (i + 1)) = 0) ∨
   (q i = 8 ∧ carry v i = 1 ∧
      v i = 3 + 10 * carry v (W - i) ∧
      u i = 1 + 5 * carry v (W - i) + 10 * carry u (W - i) ∧
      carry u (W - (i + 1)) + carry u i = 1 ∧
      carry v (W - (i + 1)) = 1) ∨
   (q i = 17 ∧ v i = 8 + 10 * carry v (W - i) ∧
      u i + carry u i = 4 + 5 * carry v (W - i) + 10 * carry u (W - i) ∧
      carry u (W - (i + 1)) = carry u i ∧
      carry v (W - (i + 1)) + carry v i = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVInverse.EightSeventeenUVAt

example (W : Nat) (u v q : Nat → Nat) (i : Nat)
    (supplied : TrueUVAt W u v q i)
    (qModes : q i = 8 ∨ q i = 17) :
    EightSeventeenUVAt W u v q i := by
  exact Direct196Nongrowth.TwoEntryDirectFlatUVInverse.true_uv_eight_seventeen_inverse W u v q i supplied qModes

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVInverse.true_uv_eight_seventeen_inverse

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat)
    (supplied : H4NineAt W P q h p g u v i 8 9 9 0 1 0 1) :
    H4NineAt W P q h p g u v i 8 9 9 0 1 0 1 ∧
      EightSeventeenUVAt W u v q i := by
  exact Direct196Nongrowth.TwoEntryDirectFlatUVInverse.direct_flat_uv_inverse W P q h p g u v i supplied

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVInverse.direct_flat_uv_inverse

example (W P : Nat) (q h p g u v : Nat → Nat) (d m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.TenOneDepartureData W P q h p g u v d m n ↔
    (TenPhaseMiddleAt W P q h p g u v (d - 1) m n ∧
  ((q (d - 1) = 8 ∧
      carry u (W - d) = (m + n) % 2 ∧ carry v (W - d) = n) ∨
    (q (d - 1) = 17 ∧
      carry u (W - d) = m ∧ carry v (W - d) + n = 1)) ∧
  d < W ∧ d + 1 < W ∧
  FlatNineAt P h p g d ∧ GrowingCoupledNineAt W P q h p g d ∧
  q d = 1 ∧ carry q (d + 1) = 0 ∧ carry q (W - d) = 0 ∧
  u d = 10 * carry u (W - d) + 5 * carry v (W - d) ∧
  v d = 10 * carry v (W - d) ∧
  carry u (d + 1) = carry u (W - d) ∧ carry u (W - (d + 1)) = 0 ∧
  carry v (d + 1) = carry v (W - d) ∧ carry v (W - (d + 1)) = 0 ∧
  FlatNineAt P h p g (d + 1) ∧
  GrowingCoupledNineAt W P q h p g (d + 1) ∧
  carry u (d + 2) = 0 ∧ carry v (d + 2) = 0 ∧
  ((q (d + 1) = 8 ∧
      v (d + 1) + carry v (W - d) = 4 ∧
      u (d + 1) + (carry u (W - d) + carry v (W - d) + 1) / 2 = 2 ∧
      carry u (W - (d + 2)) =
        (carry u (W - d) + carry v (W - d)) % 2 ∧
      carry v (W - (d + 2)) = carry v (W - d) ∧
      carry q (d + 2) = 0 ∧ carry q (W - (d + 1)) = 0) ∨
    (q (d + 1) = 17 ∧ v (d + 1) = 8 ∧
      u (d + 1) + carry u (W - d) = 4 ∧
      carry u (W - (d + 2)) = carry u (W - d) ∧
      carry v (W - (d + 2)) + carry v (W - d) = 1 ∧
      carry q (d + 2) = 1 ∧ carry q (W - (d + 1)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.TenOneDepartureData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.TenOneDepartureRefinement W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 1 →
    ∃ m n, i + 2 * count + 2 ≤ j ∧
      TenOneDepartureData W P q h p g u v (i + 2 * count) m n) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.TenOneDepartureRefinement

example (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    (TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
      TenOneDepartureRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.ten_phase_one_departure W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.ten_phase_one_departure

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.SeventeenFifteenOnePhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    (3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      TenOneDepartureRefinement W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.SeventeenFifteenOnePhaseData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenOnePhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.seventeen_fifteen_one_transport L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenOnePhaseDeparture.seventeen_fifteen_one_transport

example (x y back out inner : Nat) :
    Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.ZeroOrdinaryPort x y back out inner ↔
    (x ≤ 18 ∧ back ≤ 1 ∧ out ≤ 1 ∧ inner ≤ 1 ∧
  out = x / 10 ∧ back = (x + inner) / 10 ∧
  y + 10 * (out + back) = 2 * x + inner ∧
  inner = y % 2 ∧
  ((x = 9 ∧ y = 9 ∧ back = 1 ∧ out = 0 ∧ inner = 1) ∨
    (out = back ∧ x = y / 2 + 10 * back))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.ZeroOrdinaryPort

example (W P : Nat) (q h p g u v : Nat → Nat) (i m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.OneTenContinuationAt W P q h p g u v i m n ↔
    (m ≤ 1 ∧ n ≤ 1 ∧
  FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧
  carry u i = 0 ∧ carry v i = 0 ∧
  carry u (W - i) = m ∧ carry v (W - i) = n ∧
  u i = 2 + 10 * m + 5 * n ∧ v i = 5 + 10 * n ∧ q i = 10 ∧
  carry u (i + 1) = m ∧ carry u (W - (i + 1)) = 1 ∧
  carry v (i + 1) = n ∧ carry v (W - (i + 1)) = 0 ∧
  carry q (i + 1) = 1 ∧ carry q (W - i) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.OneTenContinuationAt

example (W P : Nat) (q h p g u v : Nat → Nat) (d j m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.OneZeroOrdinaryNextData W P q h p g u v d j m n ↔
    (TenOneDepartureData W P q h p g u v d m n ∧
  d + 2 ≤ j ∧ j < W ∧
  carry u (d + 2) = 0 ∧ carry v (d + 2) = 0 ∧
  ZeroOrdinaryPort (u (d + 2)) (v (d + 2))
    (carry u (W - (d + 2))) (carry u (d + 2 + 1))
    (carry u (W - (d + 2 + 1))) ∧
  ZeroOrdinaryPort (v (d + 2)) (q (d + 2))
    (carry v (W - (d + 2))) (carry v (d + 2 + 1))
    (carry v (W - (d + 2 + 1))) ∧
  (q (d + 2) ≠ 9 → q (d + 2) ≠ 18 →
    u (d + 2) = q (d + 2) / 4 +
      10 * carry u (W - (d + 2)) + 5 * carry v (W - (d + 2)) ∧
    v (d + 2) = q (d + 2) / 2 + 10 * carry v (W - (d + 2)) ∧
    carry u (d + 2 + 1) = carry u (W - (d + 2)) ∧
    carry u (W - (d + 2 + 1)) = (q (d + 2) / 2) % 2 ∧
    carry v (d + 2 + 1) = carry v (W - (d + 2)) ∧
    carry v (W - (d + 2 + 1)) = q (d + 2) % 2) ∧
  (∀ m' n', ¬ TenCarryPhaseAt W P q h p g u v (d + 2) m' n') ∧
  ((d + 2 = j ∧ GrowingCoupledLowExit W P q h p g (d + 2)) ∨
    (d + 2 < j ∧ GrowingCoupledNineAt W P q h p g (d + 2) ∧
      (q (d + 2) = 1 ∨ q (d + 2) = 6 ∨ q (d + 2) = 9 ∨
        q (d + 2) = 10 ∨ q (d + 2) = 15 ∨ q (d + 2) = 18))) ∧
  (q (d + 2) = 10 →
    d + 2 < j ∧ OneTenContinuationAt W P q h p g u v (d + 2)
      (carry u (W - (d + 2))) (carry v (W - (d + 2))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.OneZeroOrdinaryNextData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.TenOneContinuationRefinement W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 1 →
    ∃ m n, OneZeroOrdinaryNextData W P q h p g u v (i + 2 * count) j m n) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.TenOneContinuationRefinement

example (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ((TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
      TenOneDepartureRefinement W P q h p g u v i j) ∧
      TenOneContinuationRefinement W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.ten_phase_one_continuation W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.ten_phase_one_continuation

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.SeventeenFifteenOneContinuationData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    ((3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      TenOneDepartureRefinement W P q h p g u v 7 (3 + k)) ∧
      TenOneContinuationRefinement W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.SeventeenFifteenOneContinuationData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenOnePhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenOneContinuationData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.seventeen_fifteen_one_continuation L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation.seventeen_fifteen_one_continuation

example (W P : Nat) (q h p g u v : Nat → Nat) (i a m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenPhaseAt W P q h p g u v i a m n ↔
    (a ≤ 1 ∧ m ≤ 1 ∧ n ≤ 1 ∧
  FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧
  carry u i = a ∧ carry v i = 0 ∧
  carry u (W - i) = m ∧ carry v (W - i) = n ∧
  u i = 2 + 10 * m + 5 * n ∧ v i = 5 + 10 * n ∧ q i = 10 ∧
  carry u (i + 1) = m ∧ carry u (W - (i + 1)) = 1 - a ∧
  carry v (i + 1) = n ∧ carry v (W - (i + 1)) = 0 ∧
  carry q (i + 1) = 1 ∧ carry q (W - i) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenPhaseAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i a m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenMiddleAt W P q h p g u v i a m n ↔
    (a ≤ 1 ∧ m ≤ 1 ∧ n ≤ 1 ∧
  FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧
  carry u (i + 1) = 1 - a ∧ carry v (i + 1) = 0 ∧
  ((q i = 8 ∧ v i + n = 4 ∧
      u i + (m + n + 1) / 2 = 2 + 10 * (1 - a) ∧
      carry u (W - (i + 1)) = (m + n) % 2 ∧
      carry v (W - (i + 1)) = n ∧
      carry q (i + 1) = 0 ∧ carry q (W - i) = 0) ∨
    (q i = 17 ∧ v i = 8 ∧ u i + m = 4 + 10 * (1 - a) ∧
      carry u (W - (i + 1)) = m ∧
      carry v (W - (i + 1)) + n = 1 ∧
      carry q (i + 1) = 1 ∧ carry q (W - i) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenMiddleAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i a m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenReturnAt W P q h p g u v i a m n ↔
    ((q (i - 1) = 8 ∧
    OneTenPhaseAt W P q h p g u v i (1 - a) ((m + n) % 2) n) ∨
  (q (i - 1) = 17 ∧
    OneTenPhaseAt W P q h p g u v i (1 - a) m (1 - n))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenReturnAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j a m n : Nat) :
    Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenTwoStepData W P q h p g u v i j a m n ↔
    (OneTenPhaseAt W P q h p g u v i a m n ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  i + 2 ≤ j ∧ j < W ∧
  OneTenMiddleAt W P q h p g u v (i + 1) a m n ∧
  (q (i + 2) = 10 →
    i + 2 < j ∧ OneTenReturnAt W P q h p g u v (i + 2) a m n) ∧
  ((i + 2 = j ∧ GrowingCoupledLowExit W P q h p g (i + 2)) ∨
    (i + 2 < j ∧ GrowingCoupledNineAt W P q h p g (i + 2) ∧
      ((q (i + 2) = 10 ∧ OneTenReturnAt W P q h p g u v (i + 2) a m n) ∨
        q (i + 2) = 1 ∨ q (i + 2) = 6 ∨ q (i + 2) = 9 ∨
        q (i + 2) = 15 ∨ q (i + 2) = 18)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.OneTenTwoStepData

example (W P : Nat) (q h p g u v : Nat → Nat) (i m n : Nat)
    (initial : OneTenContinuationAt W P q h p g u v i m n) :
    OneTenContinuationAt W P q h p g u v i m n ∧
      OneTenPhaseAt W P q h p g u v i 0 m n := by
  exact Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.one_ten_phase_of_initial W P q h p g u v i m n initial

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.one_ten_phase_of_initial

example (W P : Nat) (q h p g u v : Nat → Nat) (i j a m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (state : OneTenPhaseAt W P q h p g u v i a m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    OneTenTwoStepData W P q h p g u v i j a m n := by
  exact Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.one_ten_two_step W P q h p g u v i j a m n ctx hu hv cu cv uv vq later room state exited before

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.one_ten_two_step

example (W P : Nat) (q h p g u v : Nat → Nat) (d j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, d ≤ s → s < j → GrowingCoupledNineAt W P q h p g s)
    (data : OneZeroOrdinaryNextData W P q h p g u v d j m n) :
    OneZeroOrdinaryNextData W P q h p g u v d j m n ∧
    (q (d + 2) = 10 →
      OneTenTwoStepData W P q h p g u v (d + 2) j 0
        (carry u (W - (d + 2))) (carry v (W - (d + 2)))) := by
  exact Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.one_departure_local_return W P q h p g u v d j m n ctx hu hv cu cv uv vq exited before data

#print axioms Direct196Nongrowth.TwoEntryTenOneTwoStepReturn.one_departure_local_return

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.HighDirectFlatUVMiddleAt W P q h p g u v i ↔
    (carry u i ≤ 1 ∧ carry v i ≤ 1 ∧
  FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧
  carry u (W - i) = 1 ∧ carry v (W - i) = 1 ∧
  carry u (i + 1) = 1 ∧ carry v (i + 1) = 1 ∧
  ((q i = 8 ∧ v i + carry v i = 14 ∧
      u i + (carry u i + carry v i + 1) / 2 = 17 ∧
      ((carry v i = 0 ∧ v i = 14 ∧ u i + carry u i = 17) ∨
       (carry v i = 1 ∧ v i = 13 ∧ u i = 16)) ∧
      carry u (W - (i + 1)) = (carry u i + carry v i) % 2 ∧
      carry v (W - (i + 1)) = carry v i ∧
      carry q (i + 1) = 0 ∧ carry q (W - i) = 0) ∨
   (q i = 17 ∧ v i = 18 ∧ u i + carry u i = 19 ∧
      carry u i = 1 ∧ u i = 18 ∧
      carry u (W - (i + 1)) = carry u i ∧
      carry v (W - (i + 1)) + carry v i = 1 ∧
      carry q (i + 1) = 1 ∧ carry q (W - i) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.HighDirectFlatUVMiddleAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.DirectFlatUVCompatibilityData W P q h p g u v i ↔
    (H4NineAt W P q h p g u v i 8 9 9 0 1 0 1 ∧
  EightSeventeenUVAt W u v q i ∧
  ((carry v (W - i) = 0 ∧
      OneTenMiddleAt W P q h p g u v i
        (1 - carry u (W - i)) (carry u i) (carry v i)) ∨
   (carry v (W - i) = 1 ∧ carry u (W - i) = 0 ∧
      TenPhaseMiddleAt W P q h p g u v i (carry u i) (carry v i)) ∨
   HighDirectFlatUVMiddleAt W P q h p g u v i)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.DirectFlatUVCompatibilityData

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat)
    (supplied : H4NineAt W P q h p g u v i 8 9 9 0 1 0 1) :
    DirectFlatUVCompatibilityData W P q h p g u v i := by
  exact Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.direct_flat_uv_compatibility W P q h p g u v i supplied

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.direct_flat_uv_compatibility

example (W P : Nat) (q h p g u v : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.HighDirectFlatUVTenAt W P q h p g u v i ↔
    (FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧
  H4CellsAt W P q h p g u v i ∧
  q i = 10 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1 ∧
  carry u i = 1 ∧ carry v i = 1 ∧
  carry u (i + 1) ≤ 1 ∧ carry v (i + 1) ≤ 1 ∧
  carry u (W - i) = carry u (i + 1) ∧
  carry v (W - i) = carry v (i + 1) ∧
  v i = 4 + 10 * carry v (i + 1) ∧
  u i + 1 = 2 + 10 * carry u (i + 1) + 5 * carry v (i + 1) ∧
  carry u (W - (i + 1)) = 1 ∧ carry v (W - (i + 1)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.HighDirectFlatUVTenAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.DirectFlatUVReturnData W P q h p g u v i j ↔
    (DirectFlatUVCompatibilityData W P q h p g u v i ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧
  ((carry u (W - i) = 1 ∧ carry v (W - i) = 1) →
    q (i + 1) = 10 →
    i + 1 < j ∧ HighDirectFlatUVTenAt W P q h p g u v (i + 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.DirectFlatUVReturnData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (supplied : H4NineAt W P q h p g u v i 8 9 9 0 1 0 1)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    DirectFlatUVReturnData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.direct_flat_uv_return W P q h p g u v i j ctx hu hv cu cv uv vq limit room supplied exited before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility.direct_flat_uv_return

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighTransport.HighDirectFlatTwoStepData W P q h p g u v i j ↔
    (HighDirectFlatUVTenAt W P q h p g u v i ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧
  i + 1 < j ∧ i + 2 < W ∧
  HighDirectFlatUVMiddleAt W P q h p g u v (i + 1) ∧
  DirectFlatUVReturnData W P q h p g u v (i + 1) j ∧
  H4CellsAt W P q h p g u v (i + 2) ∧
  (q (i + 2) = 10 →
    i + 2 < j ∧ HighDirectFlatUVTenAt W P q h p g u v (i + 2)) ∧
  ((i + 2 = j ∧ GrowingCoupledLowExit W P q h p g (i + 2) ∧
      q (i + 2) ≠ 10) ∨
    (i + 2 < j ∧ GrowingCoupledNineAt W P q h p g (i + 2) ∧
      (q (i + 2) = 1 ∨ q (i + 2) = 6 ∨ q (i + 2) = 9 ∨
        q (i + 2) = 10 ∨ q (i + 2) = 15 ∨ q (i + 2) = 18)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighTransport.HighDirectFlatTwoStepData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (start : HighDirectFlatUVTenAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    HighDirectFlatTwoStepData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighTransport.high_ten_two_step W P q h p g u v i j ctx hu hv cu cv uv vq limit room start exited before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighTransport.high_ten_two_step

example (W P : Nat) (q h p g u v : Nat → Nat) (i j count : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighTransport.HighDirectFlatWalk W P q h p g u v i j count ↔
    (∀ t, t < count →
    HighDirectFlatTwoStepData W P q h p g u v (i + 2 * t) j) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighTransport.HighDirectFlatWalk

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighTransport.HighDirectFlatExitData W P q h p g u v i j ↔
    (HighDirectFlatUVTenAt W P q h p g u v i ∧
  GrowingCoupledLowExit W P q h p g j ∧
  (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧
  ∃ count, 0 < count ∧ i + 2 * count ≤ j ∧
    q (i + 2 * count) ≠ 10 ∧
    HighDirectFlatWalk W P q h p g u v i j count ∧
    HighDirectFlatTwoStepData W P q h p g u v (i + 2 * (count - 1)) j ∧
    ((i + 2 * count = j ∧
        GrowingCoupledLowExit W P q h p g (i + 2 * count)) ∨
      (i + 2 * count < j ∧
        GrowingCoupledNineAt W P q h p g (i + 2 * count) ∧
        (q (i + 2 * count) = 1 ∨ q (i + 2 * count) = 6 ∨
          q (i + 2 * count) = 9 ∨ q (i + 2 * count) = 15 ∨
          q (i + 2 * count) = 18)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighTransport.HighDirectFlatExitData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (start : HighDirectFlatUVTenAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    HighDirectFlatTwoStepData W P q h p g u v i j ∧
      HighDirectFlatExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighTransport.high_ten_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room start exited before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighTransport.high_ten_to_existing_exit

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (supplied : H4NineAt W P q h p g u v i 8 9 9 0 1 0 1)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    DirectFlatUVReturnData W P q h p g u v i j ∧
      ((carry u (W - i) = 1 ∧ carry v (W - i) = 1) →
        q (i + 1) = 10 →
        HighDirectFlatTwoStepData W P q h p g u v (i + 1) j ∧
          HighDirectFlatExitData W P q h p g u v (i + 1) j) := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighTransport.direct_flat_high_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq limit room supplied exited before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighTransport.direct_flat_high_to_existing_exit

example (W P : Nat) (q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineDepartureExit.NineDepartureAt W P q h p g s ↔
    (q (s - 1) = 8 ∧ q s = 9 ∧ h s = 17 ∧ p s = 14 ∧ g s = 9 ∧
  carry q s = 0 ∧ carry q (W - (s - 1)) = 0 ∧
  carry q (s + 1) = 0 ∧ carry q (W - s) = 0 ∧
  carry q (W - (s + 1)) = 0 ∧
  carry h (s + 1) = 1 ∧ carry h (P - (s + 1)) = 0 ∧
  carry p (s + 1) = 1 ∧ carry p (P - (s + 1)) = 1 ∧
  GrowingCoupledNineAt W P q h p g s) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.NineDepartureAt

example (W P : Nat) (q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineDepartureExit.NineDepartureExitData W P q h p g s ↔
    (NineDepartureAt W P q h p g s ∧
  q (s + 1) = 0 ∧ h (s + 1) = 9 ∧ p (s + 1) = 9 ∧ g (s + 1) = 0 ∧
  carry q (s + 2) = 0 ∧ carry q (W - (s + 1)) = 0 ∧
  carry h (s + 2) = 1 ∧ carry h (P - (s + 2)) = 0 ∧
  carry p (s + 2) = 1 ∧ carry p (P - (s + 2)) = 1 ∧
  GrowingCoupledLowExit W P q h p g (s + 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.NineDepartureExitData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenNineDepartureExit.NineDepartureRestriction W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 9 →
    j = i + 2 * count + 1 ∧
      NineDepartureExitData W P q h p g (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.NineDepartureRestriction

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (room : j < W)
    (data : TenPhaseExitData W P q h p g u v i j) :
    TenPhaseExitData W P q h p g u v i j ∧
    NineDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenNineDepartureExit.ten_phase_nine_departure_to_existing_exit W P q h p g u v i j ctx room data

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.ten_phase_nine_departure_to_existing_exit

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    (TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
    NineDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenNineDepartureExit.ten_phase_to_existing_exit_with_nine W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.ten_phase_to_existing_exit_with_nine

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenNineDepartureExit.SeventeenFifteenNinePhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    (3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      NineDepartureRestriction W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.SeventeenFifteenNinePhaseData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNinePhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenNineDepartureExit.seventeen_fifteen_nine_departure L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenNineDepartureExit.seventeen_fifteen_nine_departure

example (W P : Nat) (q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.EighteenDepartureAt W P q h p g s ↔
    (((q (s - 1) = 8 ∧ carry q s = 0 ∧ carry q (W - (s - 1)) = 0) ∨
    (q (s - 1) = 17 ∧ carry q s = 1 ∧ carry q (W - (s - 1)) = 1)) ∧
  q s = 18 ∧ h s = 17 ∧ p s = 14 ∧ g s = 9 ∧
  carry q (s + 1) = 1 ∧ carry q (W - s) = 1 ∧
  carry q (W - (s + 1)) ≤ 1 ∧
  carry h (s + 1) = 1 ∧ carry h (P - (s + 1)) = 0 ∧
  carry p (s + 1) = 1 ∧ carry p (P - (s + 1)) = 1 ∧
  GrowingCoupledNineAt W P q h p g s) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.EighteenDepartureAt

example (W P : Nat) (q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.EighteenDepartureExitData W P q h p g s ↔
    (EighteenDepartureAt W P q h p g s ∧
  ((q (s + 1) = 0 ∧ carry q (s + 2) = 0 ∧
      carry q (W - (s + 1)) = 0 ∧ carry q (W - (s + 2)) ≤ 1) ∨
    (q (s + 1) = 9 ∧ carry q (s + 2) = 1 ∧
      carry q (W - (s + 1)) = 1 ∧ carry q (W - (s + 2)) = 1)) ∧
  h (s + 1) = 9 ∧ p (s + 1) = 9 ∧ g (s + 1) = 0 ∧
  carry h (s + 2) = 1 ∧ carry h (P - (s + 2)) = 0 ∧
  carry p (s + 2) = 1 ∧ carry p (P - (s + 2)) = 1 ∧
  GrowingCoupledLowExit W P q h p g (s + 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.EighteenDepartureExitData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.EighteenDepartureRestriction W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 18 →
    j = i + 2 * count + 1 ∧
      EighteenDepartureExitData W P q h p g (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.EighteenDepartureRestriction

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (room : j < W)
    (data : TenPhaseExitData W P q h p g u v i j) :
    TenPhaseExitData W P q h p g u v i j ∧
    EighteenDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.ten_phase_eighteen_departure_to_existing_exit W P q h p g u v i j ctx room data

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.ten_phase_eighteen_departure_to_existing_exit

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ((TenCarryPhaseAt W P q h p g u v i m n ∧
    TenPhaseExitData W P q h p g u v i j) ∧
    NineDepartureRestriction W P q h p g u v i j) ∧
    EighteenDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.ten_phase_to_existing_exit_with_eighteen W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.ten_phase_to_existing_exit_with_eighteen

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.SeventeenFifteenEighteenPhaseData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    ((3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      NineDepartureRestriction W P q h p g u v 7 (3 + k)) ∧
      EighteenDepartureRestriction W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.SeventeenFifteenEighteenPhaseData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNinePhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenEighteenPhaseData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.seventeen_fifteen_eighteen_departure L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenEighteenDepartureExit.seventeen_fifteen_eighteen_departure

example (W : Nat) (u v q : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenUVAt W u v q s ↔
    (TrueUVAt W u v q s ∧
  carry u s = 1 ∧ carry v s = 1 ∧
  carry u (s + 1) ≤ 1 ∧ carry v (s + 1) ≤ 1 ∧
  carry u (W - s) = carry u (s + 1) ∧
  carry v (W - s) = carry v (s + 1) ∧
  v s = 8 + 10 * carry v (s + 1) ∧
  u s = 3 + 10 * carry u (s + 1) + 5 * carry v (s + 1) ∧
  carry u (W - (s + 1)) = 1 ∧ carry v (W - (s + 1)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenUVAt

example (W : Nat) (v q : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenFollowingVAt W v q s ↔
    ((q (s + 1) = 0 ∧ v (s + 1) + carry v (s + 1) = 10 ∧
      carry v (s + 2) = 1 ∧
      carry v (W - (s + 2)) = carry v (s + 1)) ∨
    (q (s + 1) = 9 ∧
      ((v (s + 1) = 9 ∧ carry v (s + 1) = 0 ∧
          carry v (s + 2) = 0 ∧ carry v (W - (s + 2)) = 1) ∨
       (v (s + 1) = 14 ∧ carry v (s + 2) = 1 ∧
          carry v (W - (s + 2)) + carry v (s + 1) = 1)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenFollowingVAt

example (W P : Nat) (q h p g u v : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenDepartureExitData W P q h p g u v s ↔
    (EighteenDepartureExitData W P q h p g s ∧
  HighDirectFlatUVMiddleAt W P q h p g u v (s - 1) ∧
  H4CellsAt W P q h p g u v s ∧
  H4CellsAt W P q h p g u v (s + 1) ∧
  HighEighteenUVAt W u v q s ∧
  HighEighteenFollowingVAt W v q s) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenDepartureExitData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenDepartureRestriction W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    HighDirectFlatWalk W P q h p g u v i j count →
    q (i + 2 * count) = 18 →
    j = i + 2 * count + 1 ∧
      HighEighteenDepartureExitData W P q h p g u v (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.HighEighteenDepartureRestriction

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (room : j < W)
    (data : HighDirectFlatExitData W P q h p g u v i j) :
    HighDirectFlatExitData W P q h p g u v i j ∧
      HighEighteenDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.high_eighteen_departure_to_existing_exit W P q h p g u v i j ctx hu hv cu cv uv vq room data

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.high_eighteen_departure_to_existing_exit

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (start : HighDirectFlatUVTenAt W P q h p g u v i)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    (HighDirectFlatTwoStepData W P q h p g u v i j ∧
      HighDirectFlatExitData W P q h p g u v i j) ∧
    HighEighteenDepartureRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.high_ten_to_existing_exit_with_eighteen W P q h p g u v i j ctx hu hv cu cv uv vq limit room start exited before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.high_ten_to_existing_exit_with_eighteen

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ t, t < W → nextColumns u W t = v t)
    (vq : ∀ t, t < W → nextColumns v W t = q t)
    (limit : i ≤ j) (room : j < W)
    (supplied : H4NineAt W P q h p g u v i 8 9 9 0 1 0 1)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) :
    (DirectFlatUVReturnData W P q h p g u v i j ∧
      ((carry u (W - i) = 1 ∧ carry v (W - i) = 1) →
        q (i + 1) = 10 →
        HighDirectFlatTwoStepData W P q h p g u v (i + 1) j ∧
          HighDirectFlatExitData W P q h p g u v (i + 1) j)) ∧
    ((carry u (W - i) = 1 ∧ carry v (W - i) = 1) →
      q (i + 1) = 10 →
      HighEighteenDepartureRestriction W P q h p g u v (i + 1) j) := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.direct_flat_high_to_existing_exit_with_eighteen W P q h p g u v i j ctx hu hv cu cv uv vq limit room supplied exited before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit.direct_flat_high_to_existing_exit_with_eighteen

example (W P : Nat) (q h p g u v : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.NineZeroCarryGateData W P q h p g u v s ↔
    (NineDepartureExitData W P q h p g s ∧
  TenCarryPhaseAt W P q h p g u v (s - 2) 0 0 ∧
  TenPhaseMiddleAt W P q h p g u v (s - 1) 0 0 ∧
  carry u s = 0 ∧ carry v s = 1 ∧
  u s = 2 ∧ v s = 4 ∧
  carry u (W - s) = 0 ∧ carry v (W - s) = 0 ∧
  carry u (s + 1) = 0 ∧ carry v (s + 1) = 0 ∧
  carry u (W - (s + 1)) = 0 ∧ carry v (W - (s + 1)) = 0 ∧
  u (s + 1) = 0 ∧ v (s + 1) = 0 ∧
  carry u (s + 2) = 0 ∧ carry v (s + 2) = 0 ∧
  carry u (W - (s + 2)) = 0 ∧ carry v (W - (s + 2)) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.NineZeroCarryGateData

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.NineZeroCarryRestriction W P q h p g u v i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 9 →
    j = i + 2 * count + 1 ∧
      NineZeroCarryGateData W P q h p g u v (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.NineZeroCarryRestriction

example (W P : Nat) (q h p g u v : Nat → Nat) (i j m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (start : TenCarryPhaseAt W P q h p g u v i m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    ((TenCarryPhaseAt W P q h p g u v i m n ∧
      TenPhaseExitData W P q h p g u v i j) ∧
      NineDepartureRestriction W P q h p g u v i j) ∧
      NineZeroCarryRestriction W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.ten_phase_with_nine_zero_gate W P q h p g u v i j m n ctx hu hv cu cv uv vq later room start exited before

#print axioms Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.ten_phase_with_nine_zero_gate

example (W P : Nat) (q h p g u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.SeventeenFifteenNineZeroGateData W P q h p g u v ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    ((3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      NineDepartureRestriction W P q h p g u v 7 (3 + k)) ∧
      NineZeroCarryRestriction W P q h p g u v 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.SeventeenFifteenNineZeroGateData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNinePhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineZeroGateData W P q h p g u v) := by
  exact Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.seventeen_fifteen_nine_zero_gate L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenNineZeroCarryGate.seventeen_fifteen_nine_zero_gate

example (W P : Nat) (r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineRIncomingGate.NineZeroRIncomingData W P r u v q h p g s ↔
    (NineZeroCarryGateData W P q h p g u v s ∧
  ((r s = 1 ∧ r (s + 1) = 0 ∧
    carry r s = 0 ∧ carry r (W - s) = 0 ∧
    carry r (s + 1) = 0 ∧ carry r (W - (s + 1)) = 0 ∧
    carry r (s + 2) = 0 ∧ carry r (W - (s + 2)) = 0) ∨
   (r s = 10 ∧ r (s + 1) = 9 ∧
    carry r s = 1 ∧ carry r (W - s) = 1 ∧
    carry r (s + 1) = 1 ∧ carry r (W - (s + 1)) = 1 ∧
    carry r (s + 2) = 1 ∧ carry r (W - (s + 2)) = 1) ∨
   (r s = 0 ∧ r (s + 1) = 10 ∧
    carry r s = 1 ∧ carry r (W - s) = 0 ∧
    carry r (s + 1) = 0 ∧ carry r (W - (s + 1)) = 1 ∧
    carry r (s + 2) = 1 ∧ carry r (W - (s + 2)) = 0))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineRIncomingGate.NineZeroRIncomingData

example (W P : Nat) (r u v q h p g : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenNineRIncomingGate.NineZeroRRestriction W P r u v q h p g i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 9 →
    j = i + 2 * count + 1 ∧
      NineZeroRIncomingData W P r u v q h p g (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineRIncomingGate.NineZeroRRestriction

example (W P : Nat) (r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenNineRIncomingGate.SeventeenFifteenNineRData W P r u v q h p g ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    (((3 + k ≤ W / 2 ∧ TenPhaseExitData W P q h p g u v 7 (3 + k)) ∧
      NineDepartureRestriction W P q h p g u v 7 (3 + k)) ∧
      NineZeroCarryRestriction W P q h p g u v 7 (3 + k)) ∧
      NineZeroRRestriction W P r u v q h p g 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineRIncomingGate.SeventeenFifteenNineRData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNinePhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineZeroGateData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineRData W P r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryTenNineRIncomingGate.seventeen_fifteen_nine_r_gate L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenNineRIncomingGate.seventeen_fifteen_nine_r_gate

example (x y z d l outer out back inner nextOut nextInner rs rn : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.GrowingAWindow x y z d l outer out back inner nextOut nextInner rs rn ↔
    (x ≤ 18 ∧ y ≤ 18 ∧ z ≤ 18 ∧
  d ≤ 1 ∧ l ≤ 1 ∧ outer ≤ 1 ∧ out ≤ 1 ∧ back ≤ 1 ∧
  inner ≤ 1 ∧ nextOut ≤ 1 ∧ nextInner ≤ 1 ∧
  l = (x + d) / 10 ∧ outer = (x + back) / 10 ∧
  out = (y + l) / 10 ∧ back = (y + inner) / 10 ∧
  nextOut = (z + out) / 10 ∧ inner = (z + nextInner) / 10 ∧
  rs + 10 * (out + outer) = y + x + l + back ∧
  rn + 10 * (nextOut + back) = z + y + out + inner) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.GrowingAWindow

example (x y z l outer out back inner nextOut nextInner : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.OneZeroAProfile x y z l outer out back inner nextOut nextInner ↔
    ((y = 0 ∧ x = 1 + 9 * l ∧ z = 0 ∧ outer = l ∧
    out = 0 ∧ back = 0 ∧ inner = 0 ∧ nextOut = 0) ∨
  (y = 9 ∧ x = 10 ∧ z = 9 ∧ l = 1 ∧ outer = 1 ∧
    out = 1 ∧ back = 1 ∧ inner = 1 ∧ nextOut = 1 ∧ nextInner = 1) ∨
  (y = 10 ∧ x = 9 * l ∧ z = 9 ∧ outer = l ∧
    out = 1 ∧ back = 1 ∧ inner = 0 ∧ nextOut = 1 ∧ nextInner = 0)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.OneZeroAProfile

example (x y z l outer out back inner nextOut nextInner : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.TenNineAProfile x y z l outer out back inner nextOut nextInner ↔
    ((y ≠ 0 ∧ y ≠ 9 ∧ out = back ∧ outer = l ∧ nextOut = inner ∧
    x + y = 10 + 9 * (l + back) ∧
    y + z = 9 + 9 * (back + inner)) ∨
  (y = 0 ∧ x = 9 ∧ l = 1 ∧ outer = 0 ∧ out = 0 ∧ back = 0 ∧
    z = 9 + 9 * inner ∧ nextOut = inner ∧ (inner = 0 → nextInner = 0)) ∨
  (y = 9 ∧ l = 0 ∧ outer = 0 ∧ out = 0 ∧ back = inner ∧
    x + inner = 1 ∧ z = 9 * inner ∧ nextOut = 0 ∧
    (inner = 1 → nextInner = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.TenNineAProfile

example (x y z l outer out back inner nextOut nextInner : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.ZeroTenAProfile x y z l outer out back inner nextOut nextInner ↔
    ((y = 0 ∧ x = 0 ∧ z = 9 ∧ l = 0 ∧ outer = 0 ∧ out = 0 ∧
    back = 0 ∧ inner = 1 ∧ nextOut = 0 ∧ nextInner = 1) ∨
  (y = 9 ∧ x = 10 ∧ z = 0 ∧ l = 1 ∧ outer = 1 ∧ out = 1 ∧
    back = 0 ∧ inner = 0 ∧ nextOut = 0) ∨
  (y = 10 ∧ x = 9 ∧ z = 18 ∧ l = 0 ∧ outer = 1 ∧ out = 1 ∧
    back = 1 ∧ inner = 1 ∧ nextOut = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.ZeroTenAProfile

example (L W : Nat) (a r : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.ActualAGrowingWindow L W a r s ↔
    (0 < s ∧ s + 1 < L ∧ W = L + 1 ∧
  Admissible L a ∧ carry a L = 1 ∧
  (∀ i, i < W → nextColumns a L i = r i) ∧
  GrowingAWindow (a (s - 1)) (a s) (a (s + 1))
      (carry a (s - 1)) (carry a s) (carry a (L - (s - 1)))
      (carry a (s + 1)) (carry a (L - s)) (carry a (L - (s + 1)))
      (carry a (s + 2)) (carry a (L - (s + 2))) (r s) (r (s + 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.ActualAGrowingWindow

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.NineZeroAIncomingData L W P a r u v q h p g s ↔
    (NineZeroRIncomingData W P r u v q h p g s ∧
  ActualAGrowingWindow L W a r s ∧
  ((r s = 1 ∧ r (s + 1) = 0 ∧
    OneZeroAProfile (a (s - 1)) (a s) (a (s + 1))
      (carry a s) (carry a (L - (s - 1))) (carry a (s + 1))
      (carry a (L - s)) (carry a (L - (s + 1)))
      (carry a (s + 2)) (carry a (L - (s + 2)))) ∨
   (r s = 10 ∧ r (s + 1) = 9 ∧
    TenNineAProfile (a (s - 1)) (a s) (a (s + 1))
      (carry a s) (carry a (L - (s - 1))) (carry a (s + 1))
      (carry a (L - s)) (carry a (L - (s + 1)))
      (carry a (s + 2)) (carry a (L - (s + 2)))) ∨
   (r s = 0 ∧ r (s + 1) = 10 ∧
    ZeroTenAProfile (a (s - 1)) (a s) (a (s + 1))
      (carry a s) (carry a (L - (s - 1))) (carry a (s + 1))
      (carry a (L - s)) (carry a (L - (s + 1)))
      (carry a (s + 2)) (carry a (L - (s + 2)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.NineZeroAIncomingData

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat)
    (width : W = L + 1) (ha : Admissible L a) (endA : carry a L = 1)
    (mapA : ∀ i, i < W → nextColumns a L i = r i)
    (positive : 0 < s) (room : s + 1 < L)
    (old : NineZeroRIncomingData W P r u v q h p g s) :
    NineZeroAIncomingData L W P a r u v q h p g s := by
  exact Direct196Nongrowth.TwoEntryTenNineAIncomingGate.nine_r_actual_a_window L W P a r u v q h p g s width ha endA mapA positive room old

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.nine_r_actual_a_window

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.NineZeroARestriction L W P a r u v q h p g i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 9 →
    j = i + 2 * count + 1 ∧
      NineZeroAIncomingData L W P a r u v q h p g (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.NineZeroARestriction

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenNineAIncomingGate.SeventeenFifteenNineAData L W P a r u v q h p g ↔
    (SeventeenFifteenNineRData W P r u v q h p g ∧
  ∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    NineZeroARestriction L W P a r u v q h p g 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.SeventeenFifteenNineAData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNinePhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineZeroGateData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineRData W P r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineAData L W P a r u v q h p g) := by
  exact Direct196Nongrowth.TwoEntryTenNineAIncomingGate.seventeen_fifteen_nine_a_gate L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenNineAIncomingGate.seventeen_fifteen_nine_a_gate

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut.HighEighteenAncestralCutAt L W P a r u v q h p g s ↔
    (HighEighteenDepartureExitData W P q h p g u v s ∧
  ActualAGrowingWindow L W a r (s - 1) ∧
  ActualAGrowingWindow L W a r s ∧
  (q (s + 1) = 9 →
    carry u (s + 1) = 0 → carry v (s + 1) = 1 →
    v (s + 1) = 14 → carry r s = 1 →
    carry r (s + 1) = 1 ∧ q (s + 1) = 9 ∧
    r (s - 1) = 17 ∧ r s = 13 ∧ r (s + 1) = 18 ∧
    carry r (s - 1) = 1 ∧ carry r (W - (s - 1)) = 1 ∧
    carry r (W - s) = 1 ∧ carry r (W - (s + 1)) = 1 ∧
    carry r (s + 2) = 1 ∧ carry r (W - (s + 2)) = 0)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut.HighEighteenAncestralCutAt

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut.SeventeenHighEighteenAncestryData L W P a r u v q h p g ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
          HighEighteenAncestralCutAt L W P a r u v q h p g (i + 2 * count))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut.SeventeenHighEighteenAncestryData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut.seventeen_high_eighteen_ancestor_cut L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut.seventeen_high_eighteen_ancestor_cut

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion.HighEighteenAncestralZeroInletAt L W P a r u v q h p g s ↔
    (HighEighteenAncestralCutAt L W P a r u v q h p g s ∧
  (q (s + 1) = 9 →
    carry u (s + 1) = 0 → carry v (s + 1) = 1 →
    v (s + 1) = 14 → carry r s = 0)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion.HighEighteenAncestralZeroInletAt

example (L W P : Nat) (a r u v q h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion.SeventeenHighEighteenZeroInletData L W P a r u v q h p g ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
          HighEighteenAncestralZeroInletAt L W P a r u v q h p g
            (i + 2 * count))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion.SeventeenHighEighteenZeroInletData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion.seventeen_high_eighteen_zero_inlet L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion.seventeen_high_eighteen_zero_inlet

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts

example (x y l h lo bi : Nat) :
    Direct196Nongrowth.TwoEntryTenNineBIncomingGate.NongrowingBInverse x y l h lo bi ↔
    (x ≤ 18 ∧ l ≤ 1 ∧ h ≤ 1 ∧ lo ≤ 1 ∧ bi ≤ 1 ∧
  lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧
  y + 10 * (lo + h) = 2 * x + l + bi ∧
  bi = (y + l) % 2 ∧
  ((lo = h ∧ x + l = (y + l) / 2 + 10 * h) ∨
    (y = 9 ∧ x = 9 ∧ l + h = 1 ∧ lo = l ∧ bi = h))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.NongrowingBInverse

example (L : Nat) (a b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineBIncomingGate.ActualBInverseWindow L a b s ↔
    (0 < s ∧ s + 1 < L ∧ EightAcceptedIncoming L a b ∧
  NongrowingBInverse (b (s - 1)) (a (s - 1))
    (carry b (s - 1)) (carry b (L - (s - 1)))
    (carry b s) (carry b (L - s)) ∧
  NongrowingBInverse (b s) (a s)
    (carry b s) (carry b (L - s))
    (carry b (s + 1)) (carry b (L - (s + 1))) ∧
  NongrowingBInverse (b (s + 1)) (a (s + 1))
    (carry b (s + 1)) (carry b (L - (s + 1)))
    (carry b (s + 2)) (carry b (L - (s + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.ActualBInverseWindow

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryTenNineBIncomingGate.NineZeroBIncomingData L W P a r u v q h p g b s ↔
    (NineZeroAIncomingData L W P a r u v q h p g s ∧
    ActualBInverseWindow L a b s) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.NineZeroBIncomingData

example
    (L W P : Nat) (a r u v q h p g b : Nat → Nat) (s : Nat)
    (incoming : EightAcceptedIncoming L a b)
    (old : NineZeroAIncomingData L W P a r u v q h p g s) :
    NineZeroBIncomingData L W P a r u v q h p g b s := by
  exact Direct196Nongrowth.TwoEntryTenNineBIncomingGate.nine_a_actual_b_window L W P a r u v q h p g b s incoming old

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.nine_a_actual_b_window

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenNineBIncomingGate.NineZeroBRestriction L W P a r u v q h p g b i j ↔
    (∀ count, 0 < count → i + 2 * count ≤ j →
    TenPhaseWalk W P q h p g u v i count →
    q (i + 2 * count) = 9 →
    j = i + 2 * count + 1 ∧
      NineZeroBIncomingData L W P a r u v q h p g b (i + 2 * count)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.NineZeroBRestriction

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTenNineBIncomingGate.SeventeenFifteenNineBData L W P a r u v q h p g b ↔
    (SeventeenFifteenNineAData L W P a r u v q h p g ∧
  ∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    q 7 = 10 →
    NineZeroBRestriction L W P a r u v q h p g b 7 (3 + k)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.SeventeenFifteenNineBData

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNinePhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineZeroGateData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineRData W P r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineAData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenNineBData L W P a r u v q h p g b) := by
  exact Direct196Nongrowth.TwoEntryTenNineBIncomingGate.seventeen_fifteen_nine_b_gate L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryTenNineBIncomingGate.seventeen_fifteen_nine_b_gate

example (W : Nat) (r : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.EighteenZeroRPortsAt W r s ↔
    (carry r (s + 1) ≤ 1 ∧
  r (s - 2) = 8 + 10 * carry r (s + 1) ∧
  r (s - 1) + carry r (s + 1) = 8 ∧
  r s = 4 + 10 * carry r (s + 1) ∧ r (s + 1) = 8 ∧
  carry r (s - 2) = 0 ∧
  carry r (W - (s - 2)) = carry r (s + 1) ∧
  carry r (s - 1) = carry r (s + 1) ∧
  carry r (W - (s - 1)) = 0 ∧
  carry r (W - s) = carry r (s + 1) ∧
  carry r (W - (s + 1)) = 0 ∧ carry r (s + 2) = 0 ∧
  carry r (W - (s + 2)) + carry r (s + 1) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.EighteenZeroRPortsAt

example (L : Nat) (a : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.EighteenHighAProfileAt L a s ↔
    (a (s - 3) = 8 ∧ a (s - 2) = 9 ∧ a (s - 1) = 17 ∧
  a s = 6 + 9 * carry a (s + 1) ∧
  a (s + 1) = 2 + 9 * carry a (s + 2) ∧
  carry a (s - 2) = 0 ∧ carry a (s - 1) = 0 ∧ carry a s = 1 ∧
  carry a (L - (s - 3)) = 0 ∧ carry a (L - (s - 2)) = 1 ∧
  carry a (L - (s - 1)) = 1 ∧
  carry a (L - s) = carry a (s + 1) ∧
  carry a (L - (s + 1)) = carry a (s + 2)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.EighteenHighAProfileAt

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.HighEighteenZeroIncomingAt L W P a r u v q h p g b s ↔
    (HighEighteenAncestralZeroInletAt L W P a r u v q h p g s ∧
  HighDirectFlatTwoStepData W P q h p g u v (s - 2) (s + 1) ∧
  ActualAGrowingWindow L W a r (s - 2) ∧
  ActualBInverseWindow L a b (s - 2) ∧ ActualBInverseWindow L a b s ∧
  (q (s + 1) = 9 →
    carry u (s + 1) = 0 → carry v (s + 1) = 1 →
    v (s + 1) = 14 →
    EighteenZeroRPortsAt W r s ∧
      (carry r (s + 1) = 1 → EighteenHighAProfileAt L a s))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.HighEighteenZeroIncomingAt

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
          HighEighteenZeroIncomingAt L W P a r u v q h p g b
            (i + 2 * count))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.SeventeenHighEighteenZeroIncomingData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.seventeen_high_eighteen_zero_incoming L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry.seventeen_high_eighteen_zero_incoming

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry



example (L : Nat) (a b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.EighteenJointBData L a b s ↔
    (EighteenHighAProfileAt L a s ∧
  ActualBInverseWindow L a b (s - 2) ∧ ActualBInverseWindow L a b s ∧
  (carry b (s - 3)) ≤ 1 ∧ (carry b (s - 2)) ≤ 1 ∧ (carry b (s - 1)) ≤ 1 ∧ (carry a (s + 1)) ≤ 1 ∧ (carry a (s + 2)) ≤ 1 ∧
  (carry b (s - 2)) + (carry b s) = 1 ∧ (carry b (s - 1)) + (carry b (s + 1)) = 1 ∧
  (carry b (L - (s - 3))) = (carry b (s - 2)) ∧ (carry b (L - (s - 2))) = (carry b (s - 3)) ∧ (carry b (L - (s - 1))) = (carry b s) ∧ (carry b (L - s)) = (carry b (s + 1)) ∧ (carry b (L - (s + 1))) = (carry b (s + 2)) ∧
  (b (s - 3)) + (carry b (s - 3)) = 4 + 10 * (carry b (s - 2)) ∧ (b (s - 1)) = 8 + 10 * (carry b s) ∧
  (b s) + (carry b s) = (6 + 9 * (carry a (s + 1)) + (carry b s)) / 2 + 10 * (carry b (s + 1)) ∧
  (b (s + 1)) + (carry b (s + 1)) = (2 + 9 * (carry a (s + 2)) + (carry b (s + 1))) / 2 + 10 * (carry b (s + 2)) ∧
  (carry b (L - (s + 1))) = ((carry a (s + 1)) + (carry b s)) % 2 ∧ (carry b (L - (s + 2))) = ((carry a (s + 2)) + (carry b (s + 1))) % 2 ∧
  (((carry b (s - 1)) = (carry b (s - 3)) ∧ (b (s - 2)) = 4 + 10 * (carry b (s - 3))) ∨
    ((b (s - 2)) = 9 ∧ (carry b (s - 1)) = (carry b (s - 2)) ∧ (carry b (s - 3)) = (carry b s) ∧ (carry b (s - 3)) + (carry b (s - 1)) = 1)) ∧
  ((carry a (s + 1)) = 0 → (b s) + (carry b s) = 3 + 10 * (carry b (s + 1)) ∧ (carry b (s + 2)) = (carry b s)) ∧
  ((carry a (s + 1)) = 1 → (b s) = 7 + 10 * (carry b (s + 1)) ∧ (carry b (s + 2)) + (carry b s) = 1) ∧
  ((carry a (s + 2)) = 0 → (b (s + 1)) + (carry b (s + 1)) = 1 + 10 * (carry b (s + 2)) ∧ (carry b (L - (s + 2))) = (carry b (s + 1))) ∧
  ((carry a (s + 2)) = 1 → (b (s + 1)) = 5 + 10 * (carry b (s + 2)) ∧ (carry b (L - (s + 2))) + (carry b (s + 1)) = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.EighteenJointBData

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.HighEighteenSharedBAt L W P a r u v q h p g b s ↔
    (HighEighteenZeroIncomingAt L W P a r u v q h p g b s ∧
  (q (s + 1) = 9 →
    carry u (s + 1) = 0 → carry v (s + 1) = 1 →
    v (s + 1) = 14 → carry r (s + 1) = 1 →
    EighteenJointBData L a b s)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.HighEighteenSharedBAt

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.SeventeenHighEighteenSharedBData L W P a r u v q h p g b ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
          HighEighteenSharedBAt L W P a r u v q h p g b
            (i + 2 * count))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.SeventeenHighEighteenSharedBData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.seventeen_high_eighteen_shared_b L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility.seventeen_high_eighteen_shared_b

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor



example (L : Nat) (b c : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.ActualCInverseWindow L b c s ↔
    (0 < s ∧ s + 1 < L ∧ EightSevenSecondIncoming L b c ∧
  NongrowingBInverse (c (s - 1)) (b (s - 1))
    (carry c (s - 1)) (carry c (L - (s - 1)))
    (carry c s) (carry c (L - s)) ∧
  NongrowingBInverse (c s) (b s)
    (carry c s) (carry c (L - s))
    (carry c (s + 1)) (carry c (L - (s + 1))) ∧
  NongrowingBInverse (c (s + 1)) (b (s + 1))
    (carry c (s + 1)) (carry c (L - (s + 1)))
    (carry c (s + 2)) (carry c (L - (s + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.ActualCInverseWindow

example (L : Nat) (a b c : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.EighteenJointCData L a b c s ↔
    (EighteenJointBData L a b s ∧
  ActualCInverseWindow L b c (s - 2) ∧ ActualCInverseWindow L b c s ∧
  (carry b s = 1 →
    (carry c (s - 1)) ≤ 1 ∧ (carry c (L - (s - 1))) ≤ (carry c (s - 1)) ∧ (carry c s) = (carry c (L - (s - 1))) ∧ (carry c (L - s)) = (carry c (s - 1)) ∧ (c (s - 1)) + (carry c (s - 1)) = 9 + 10 * (carry c (L - (s - 1))) ∧
    (carry c (s + 1)) = (carry c (s - 1)) ∧ (carry c (L - (s + 1))) = ((carry a (s + 1)) + (carry c (L - (s - 1)))) % 2 ∧
    (c s) + (carry c (L - (s - 1))) = ((b s) + (carry c (L - (s - 1)))) / 2 + 10 * (carry c (s - 1)) ∧
    (carry c (s + 2)) = (carry c (L - (s + 1))) ∧ (carry c (L - (s + 2))) = ((b (s + 1)) + (carry c (s - 1))) % 2 ∧
    (c (s + 1)) + (carry c (s - 1)) = ((b (s + 1)) + (carry c (s - 1))) / 2 + 10 * (carry c (L - (s + 1))) ∧
    (carry c (L - (s - 1))) + (carry a (s + 1)) + (carry b (s + 1)) ≤ 2 + (carry a (s + 2)) ∧
    ((carry a (s + 1)) = 1 → (carry b (s + 1)) = 1 → (carry a (s + 2)) = 0 →
      (carry c (L - (s - 1))) = 0 ∧ (c (s - 1)) + (carry c (s - 1)) = 9 ∧ (c s) = 8 + 10 * (carry c (s - 1)) ∧ (c (s + 1)) + (carry c (s - 1)) = 10 ∧
      (carry c s) = 0 ∧ (carry c (L - s)) = (carry c (s - 1)) ∧ (carry c (s + 1)) = (carry c (s - 1)) ∧ (carry c (L - (s + 1))) = 1 ∧ (carry c (s + 2)) = 1 ∧ (carry c (L - (s + 2))) = (carry c (s - 1))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.EighteenJointCData

example (L W P : Nat) (a r u v q h p g b c : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.HighEighteenSharedCAt L W P a r u v q h p g b c s ↔
    (HighEighteenSharedBAt L W P a r u v q h p g b s ∧
  EightSevenSecondIncoming L b c ∧
  (q (s + 1) = 9 →
    carry u (s + 1) = 0 → carry v (s + 1) = 1 →
    v (s + 1) = 14 → carry r (s + 1) = 1 →
    EighteenJointCData L a b c s)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.HighEighteenSharedCAt

example (L W P : Nat) (a r u v q h p g b c : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.SeventeenHighEighteenSharedCData L W P a r u v q h p g b c ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
          HighEighteenSharedCAt L W P a r u v q h p g b c
            (i + 2 * count))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.SeventeenHighEighteenSharedCData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.seventeen_high_eighteen_shared_c L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility.seventeen_high_eighteen_shared_c

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor



example (L J : Nat) (c e f : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.ActualOuterInverseWindow L J c e f s ↔
    (0 < s ∧ s + 1 < L ∧ EightSevenOuterIncoming L J c e f ∧
  NongrowingBInverse (e (s - 1)) (c (s - 1))
    (carry e (s - 1)) (carry e (L - (s - 1)))
    (carry e s) (carry e (L - s)) ∧
  NongrowingBInverse (e s) (c s)
    (carry e s) (carry e (L - s))
    (carry e (s + 1)) (carry e (L - (s + 1))) ∧
  NongrowingBInverse (e (s + 1)) (c (s + 1))
    (carry e (s + 1)) (carry e (L - (s + 1)))
    (carry e (s + 2)) (carry e (L - (s + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.ActualOuterInverseWindow

example (L J : Nat) (c e f : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.OuterNineThreeFifteenAt L J c e f s ↔
    (ActualOuterInverseWindow L J c e f s ∧
  3 ≤ s ∧ s + 1 < J ∧
  ActualAGrowingWindow J L f e (s - 1) ∧ ActualAGrowingWindow J L f e s ∧
  e (s - 1) = 9 ∧ e s = 3 ∧ e (s + 1) = 15 ∧
  carry e (s - 1) = 1 ∧ carry e s = 1 ∧
  carry e (s + 1) = 0 ∧ carry e (s + 2) = 1 ∧
  carry e (L - (s - 1)) = 0 ∧ carry e (L - s) = 0 ∧
  carry e (L - (s + 1)) = 1 ∧ carry e (L - (s + 2)) = 0 ∧
  f (s - 2) = 5 + 9 * carry f (s - 1) ∧
  f (s - 1) = 13 ∧ f s = 9 ∧ f (s + 1) = 5 ∧
  carry f (s - 1) ≤ 1 ∧
  carry f (J - (s - 2)) = carry f (s - 1) ∧
  carry f s = 1 ∧ carry f (s + 1) = 1 ∧ carry f (s + 2) = 0 ∧
  carry f (J - (s - 1)) = 1 ∧
  carry f (J - s) = 0 ∧ carry f (J - (s + 1)) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.OuterNineThreeFifteenAt

example (L J : Nat) (a b c e f : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.EighteenJointOuterData L J a b c e f s ↔
    (EighteenJointCData L a b c s ∧
  ActualOuterInverseWindow L J c e f (s - 2) ∧
  ActualOuterInverseWindow L J c e f s ∧
  (carry b s = 1 →
    carry a (s + 1) = 1 → carry b (s + 1) = 1 → carry a (s + 2) = 0 →
    carry c (s - 1) = 0 → carry e s = 1 → carry e (L - s) = 0 →
    OuterNineThreeFifteenAt L J c e f s)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.EighteenJointOuterData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f s ↔
    (HighEighteenSharedCAt L W P a r u v q h p g b c s ∧
  EightSevenOuterIncoming L J c e f ∧
  (q (s + 1) = 9 →
    carry u (s + 1) = 0 → carry v (s + 1) = 1 →
    v (s + 1) = 14 → carry r (s + 1) = 1 →
    EighteenJointOuterData L J a b c e f s)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.HighEighteenSharedOuterAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
          HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
            (i + 2 * count))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.SeventeenHighEighteenSharedOuterData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.seventeen_high_eighteen_shared_outer L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility.seventeen_high_eighteen_shared_outer

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility



example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology.SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧ 3 + k = i + 3 ∧
          HighDirectFlatUVTenAt W P q h p g u v i ∧
          HighDirectFlatTwoStepData W P q h p g u v i (3 + k) ∧
          HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f (i + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology.SeventeenHighEighteenFirstCountData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology.seventeen_high_eighteen_first_count L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology.seventeen_high_eighteen_first_count

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology



example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor.HighEighteenEntryPrecursorAt L W P a r u v q h p g s ↔
    (EightEntrySystem L W P a r u v q h p g ∧
  HighDirectFlatUVTenAt W P q h p g u v (s - 2) ∧
  HighDirectFlatUVMiddleAt W P q h p g u v (s - 3) ∧
  q (s - 3) = 17 ∧ r (s - 3) = 8 ∧
  q (s - 4) = 1 ∧ r (s - 4) = 9 ∧ u (s - 4) = 9 ∧ v (s - 4) = 0 ∧
  a (s - 4) = 0 ∧ (a (s - 5) = 9 ∨ a (s - 5) = 18) ∧
  carry r (s - 4) = 1 ∧ carry r (W - (s - 4)) = 0 ∧
  carry u (s - 4) = 1 ∧ carry v (s - 4) = 0 ∧
  carry u (W - (s - 4)) = 1 ∧ carry v (W - (s - 4)) = 0 ∧
  carry q (s - 3) = 0 ∧ carry q (W - (s - 4)) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor.HighEighteenEntryPrecursorAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor.SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g (i + 2)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor.SeventeenHighEighteenEntryPrecursorData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor.seventeen_high_eighteen_entry_precursor L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor.seventeen_high_eighteen_entry_precursor

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor



example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion.SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            carry e (i + 2 * count) = 1 →
            carry e (L - (i + 2 * count)) = 0 →
            False)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion.SeventeenHighEighteenOuterEntryExclusionData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion.seventeen_high_eighteen_outer_entry_exclusion L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion.seventeen_high_eighteen_outer_entry_exclusion

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion



example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero.SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            carry e (i + 2 * count) = 0 ∧
            e (i + 2 * count) = 4 + 10 * carry e (L - (i + 2 * count)) ∧
            carry e (i + 2 * count + 1) = carry e (L - (i + 2 * count)) ∧
            carry e (L - (i + 2 * count + 1)) = 0)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero.SeventeenHighEighteenOuterCarryZeroData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero.seventeen_high_eighteen_outer_carry_zero L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero.seventeen_high_eighteen_outer_carry_zero

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero



example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry.SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            carry e (i + 2 * count) = 0 ∧
            e (i + 2 * count) = 4 + 10 * carry e (L - (i + 2 * count)) ∧
            carry e (i + 2 * count + 1) = carry e (L - (i + 2 * count)) ∧
            carry e (L - (i + 2 * count + 1)) = 0 ∧
            (carry e (L - (i + 2 * count)) = 0 →
              carry b (i + 2 * count - 3) = 1))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry.SeventeenHighEighteenOuterFourEntryData

example
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry.seventeen_high_eighteen_outer_four_entry L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry.seventeen_high_eighteen_outer_four_entry

-- R449: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry

example (L : Nat) (a b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry.EighteenOuterFourNormalFarBAt L a b s ↔
  (b (s - 5) ≠ 9 ∧
  ((a (s - 5) = 9 ∧ b (s - 5) = 4 ∧
      carry b (s - 5) = 0 ∧ carry b (L - (s - 5)) = 0) ∨
   (a (s - 5) = 18 ∧ b (s - 5) = 8 ∧
      carry b (s - 5) = 1 ∧ carry b (L - (s - 5)) = 0))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry.EighteenOuterFourNormalFarBAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry.SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            carry e (i + 2 * count) = 0 ∧
            e (i + 2 * count) = 4 + 10 * carry e (L - (i + 2 * count)) ∧
            carry e (i + 2 * count + 1) = carry e (L - (i + 2 * count)) ∧
            carry e (L - (i + 2 * count + 1)) = 0 ∧
            (carry e (L - (i + 2 * count)) = 0 →
              carry b (i + 2 * count - 3) = 1 ∧
              EighteenOuterFourNormalFarBAt L a b (i + 2 * count)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry.SeventeenHighEighteenOuterFourNormalData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry.seventeen_high_eighteen_outer_four_normal L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry.seventeen_high_eighteen_outer_four_normal

-- R450: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry

example (L : Nat) (a b : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight.EighteenOuterFourFarEightAt L a b s ↔
  (EighteenOuterFourNormalFarBAt L a b s ∧
  a (s - 5) = 18 ∧ b (s - 5) = 8 ∧
  carry b (s - 5) = 1 ∧ carry b (L - (s - 5)) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight.EighteenOuterFourFarEightAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight.SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            carry e (i + 2 * count) = 0 ∧
            e (i + 2 * count) = 4 + 10 * carry e (L - (i + 2 * count)) ∧
            carry e (i + 2 * count + 1) = carry e (L - (i + 2 * count)) ∧
            carry e (L - (i + 2 * count + 1)) = 0 ∧
            (carry e (L - (i + 2 * count)) = 0 →
              carry b (i + 2 * count - 3) = 1 ∧
              EighteenOuterFourFarEightAt L a b (i + 2 * count)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight.SeventeenHighEighteenOuterFourFarEightData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight.seventeen_high_eighteen_outer_four_far_eight L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight.seventeen_high_eighteen_outer_four_far_eight

-- R451: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight

example (L : Nat) (e : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion.EighteenOuterFourteenAt L e s ↔
  (carry e s = 0 ∧ carry e (L - s) = 1 ∧ e s = 14 ∧
  carry e (s + 1) = 1 ∧ carry e (L - (s + 1)) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion.EighteenOuterFourteenAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion.SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            EighteenOuterFourteenAt L e (i + 2 * count))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion.SeventeenHighEighteenOuterFourteenData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion.seventeen_high_eighteen_outer_fourteen L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion.seventeen_high_eighteen_outer_fourteen

-- R452: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion

example (L : Nat) (b e : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry.EighteenOuterFourteenZeroEntryAt L b e s ↔
  (EighteenOuterFourteenAt L e s ∧ carry b (s - 3) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry.EighteenOuterFourteenZeroEntryAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry.SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            EighteenOuterFourteenZeroEntryAt L b e (i + 2 * count))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry.SeventeenHighEighteenOuterFourteenZeroEntryData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry.seventeen_high_eighteen_outer_fourteen_zero_entry L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry.seventeen_high_eighteen_outer_fourteen_zero_entry

-- R453: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry

example (L : Nat) (b e q : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree.EighteenOuterFourteenPriorRestrictionAt L b e q s ↔
  (EighteenOuterFourteenZeroEntryAt L b e s ∧ q (s - 5) ≠ 3) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree.EighteenOuterFourteenPriorRestrictionAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree.SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            EighteenOuterFourteenPriorRestrictionAt L b e q (i + 2 * count))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree.SeventeenHighEighteenOuterFourteenPriorThreeData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree.seventeen_high_eighteen_outer_fourteen_prior_three L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree.seventeen_high_eighteen_outer_fourteen_prior_three

-- R454: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree

example (W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.EighteenPriorTwelveReentryAt W P a r u v q h p g s ↔
  (10 ≤ s ∧ s - 6 + 6 = s ∧ 3 ≤ s - 6 ∧ s - 6 < s - 5 ∧
  q (s - 6) = 1 ∧ r (s - 6) = 9 ∧ u (s - 6) = 9 ∧ v (s - 6) = 0 ∧
  h (s - 6) = 9 ∧ p (s - 6) = 9 ∧
  (a (s - 6) = 7 ∨ a (s - 6) = 16) ∧
  carry r (s - 6) = 0 ∧ carry r (W - (s - 6)) = 1 ∧
  carry u (s - 6) = 1 ∧ carry u (W - (s - 6)) = 1 ∧
  carry v (s - 6) = 1 ∧ carry v (W - (s - 6)) = 0 ∧
  q (s - 5) = 12 ∧ r (s - 5) = 16 ∧ u (s - 5) = 12 ∧ v (s - 5) = 6 ∧
  carry r (s - 5) = 0 ∧ carry r (W - (s - 5)) = 1 ∧
  carry u (s - 5) = 1 ∧ carry u (W - (s - 5)) = 1 ∧
  carry v (s - 5) = 0 ∧ carry v (W - (s - 5)) = 0 ∧
  TrueUVAt W u v q (s - 5) ∧
  ReversedHNineAt W P q h p g u v (s - 6)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.EighteenPriorTwelveReentryAt

example (L W P : Nat) (a r u v q h p g b e : Nat → Nat) (s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.EighteenOuterFourteenPriorTransportAt L W P a r u v q h p g b e s j ↔
  (EighteenOuterFourteenPriorRestrictionAt L b e q s ∧
  (q (s - 5) = 8 ∨ q (s - 5) = 12 ∨ q (s - 5) = 17) ∧
  (q (s - 5) = 12 →
    EighteenPriorTwelveReentryAt W P a r u v q h p g s ∧
    ReversedHExitData W P q h p g u v (s - 6) j)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.EighteenOuterFourteenPriorTransportAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            EighteenOuterFourteenPriorTransportAt L W P a r u v q h p g b e
              (i + 2 * count) (3 + k))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.SeventeenHighEighteenOuterFourteenPriorTransportData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.seventeen_high_eighteen_outer_fourteen_prior_transport L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport.seventeen_high_eighteen_outer_fourteen_prior_transport

-- R455: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedPNineTransport
open Direct196Nongrowth.TwoEntryReversedPDepartureTransport
open Direct196Nongrowth.TwoEntryReversedPHighNineReduction
open Direct196Nongrowth.TwoEntryBothReversedNineTransport
open Direct196Nongrowth.TwoEntryBothReversedOneFourExit
open Direct196Nongrowth.TwoEntryH11RejoinTransport
open Direct196Nongrowth.TwoEntryBothReversedFourRejoin
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree

example (W P : Nat) (q h p g u v : Nat → Nat) (t : Nat)
    (low : ClusterLowAt W P q h p g u v t)
    (qNine : q t = 9) (hNine : h t = 9)
    (pNine : p t = 9) (gZero : g t = 0) :
    False := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.cluster_low_excludes_eighteen_terminal W P q h p g u v t low qNine hNine pNine gZero

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.cluster_low_excludes_eighteen_terminal

example (W P : Nat) (q h p g u v : Nat → Nat) (t j : Nat)
    (old : ClusterTerminalAt W P q h p g u v t j)
    (qNine : q j = 9) (hNine : h j = 9)
    (pNine : p j = 9) (gZero : g j = 0) :
    ClusterTerminalAt W P q h p g u v t j ∧
      t < j ∧ ClusterDirectFlatAt W P q h p g u v t := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.cluster_terminal_eighteen_is_direct_flat W P q h p g u v t j old qNine hNine pNine gZero

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.cluster_terminal_eighteen_is_direct_flat

example (W P : Nat) (q h p g u v : Nat → Nat) (d j : Nat)
    (old : ClusterResolutionData W P q h p g u v d j)
    (qNine : q j = 9) (hNine : h j = 9)
    (pNine : p j = 9) (gZero : g j = 0) :
    ClusterResolutionData W P q h p g u v d j ∧
    ∃ count path, 0 < count ∧ count ≤ j - d ∧
      ClusterTrace W P q h p g u v d j count path ∧
      ClusterTerminalAt W P q h p g u v (path count) j ∧
      path count < j ∧ ClusterDirectFlatAt W P q h p g u v (path count) := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.cluster_resolution_eighteen_retains_flat_path W P q h p g u v d j old qNine hNine pNine gZero

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.cluster_resolution_eighteen_retains_flat_path

example (W P : Nat) (q h p g u v : Nat → Nat) (s selected : Nat)
    (ten : 10 ≤ s) (twelve : q (s - 5) = 12)
    (positive : 0 < selected)
    (walk : ReversedHWalk W P q h p g u v (s - 6) selected) :
    selected = 1 := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.prior_twelve_rh_length_one W P q h p g u v s selected ten twelve positive walk

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.prior_twelve_rh_length_one

example (W P : Nat) (q h p g u v : Nat → Nat) (s j selected : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.PriorTwelveSelectedAt W P q h p g u v s j selected ↔
  (0 < selected ∧ (s - 6) + selected ≤ j ∧
    ReversedHWalk W P q h p g u v (s - 6) selected ∧
    ReversedHStepData W P q h p g u v ((s - 6) + selected - 1) j ∧
    (((s - 6) + selected = j ∧ ReversedHLowAt W P q h p g u v ((s - 6) + selected)) ∨
      ((s - 6) + selected < j ∧ ReversedHDepartureAt W P q h p g u v ((s - 6) + selected) ∧
        h ((s - 6) + selected) = 4 ∧ H4TransportData W P q h p g u v ((s - 6) + selected) j) ∨
      ((s - 6) + selected < j ∧ (s - 6) + selected + 1 = j ∧
        ReversedHDepartureAt W P q h p g u v ((s - 6) + selected) ∧
        h ((s - 6) + selected) = 6 ∧ H6FollowingAt W P q h p g u v ((s - 6) + selected)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.PriorTwelveSelectedAt

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.EighteenPriorTwelveSameEntryAt L W P a r u v q h p g i s j ↔
  (HighEighteenEntryPrecursorAt L W P a r u v q h p g s ∧
  EighteenPriorTwelveReentryAt W P a r u v q h p g s ∧
  ResolvedHClusterData W P q h p g u v (s - 6) j ∧
  ∃ selected, PriorTwelveSelectedAt W P q h p g u v s j selected ∧ selected = 1 ∧
    ∃ count path, count = 2 ∧ 0 < count ∧ count ≤ j - (s - 6) ∧
      ClusterTrace W P q h p g u v (s - 6) j count path ∧
      path 0 = s - 6 ∧ path 1 = s - 6 + selected ∧
      path count = s - 3 ∧
      ClusterTerminalAt W P q h p g u v (path count) j ∧
      s - 3 < j ∧ ClusterDirectFlatAt W P q h p g u v (s - 3) ∧
      H4TransportData W P q h p g u v (s - 5) j ∧
      HighDirectFlatUVMiddleAt W P q h p g u v (s - 3) ∧
      HighDirectFlatUVTenAt W P q h p g u v i ∧
      s - 3 + 1 = i ∧ ¬ s - 3 + 1 < i) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.EighteenPriorTwelveSameEntryAt

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (i s j : Nat)
    (room : j < W)
    (entry : HighEighteenEntryPrecursorAt L W P a r u v q h p g s)
    (prior : EighteenPriorTwelveReentryAt W P a r u v q h p g s)
    (old : ResolvedHExitData W P q h p g u v (s - 6) j)
    (sameExit : j = s + 1) (sameHigh : s = i + 2) :
    EighteenPriorTwelveSameEntryAt L W P a r u v q h p g i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.prior_twelve_resolved_same_entry L W P a r u v q h p g i s j room entry prior old sameExit sameHigh

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.prior_twelve_resolved_same_entry

example (L W P : Nat) (a r u v q h p g b e : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e i s j ↔
  (EighteenOuterFourteenPriorTransportAt L W P a r u v q h p g b e s j ∧
  (q (s - 5) = 12 →
    EighteenPriorTwelveSameEntryAt L W P a r u v q h p g i s j)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.EighteenOuterFourteenPriorClusterAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.SeventeenHighEighteenOuterFourteenPriorClusterData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.seventeen_high_eighteen_outer_fourteen_prior_cluster L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage.seventeen_high_eighteen_outer_fourteen_prior_cluster

-- R456: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.EighteenPriorEightEntryAt L W P a r u v q h p g s ↔
  (HighEighteenEntryPrecursorAt L W P a r u v q h p g s ∧
  q (s - 5) = 8 ∧ r (s - 5) = 15 ∧ u (s - 5) = 11 ∧ v (s - 5) = 4 ∧
  carry r (s - 5) = 1 ∧ carry r (W - (s - 5)) = 1 ∧
  carry u (s - 5) = 1 ∧ carry u (W - (s - 5)) = 1 ∧
  carry v (s - 5) = 0 ∧ carry v (W - (s - 5)) = 0 ∧
  FlatNineAt P h p g (s - 5) ∧ TrueUVAt W u v q (s - 5) ∧
  ((a (s - 5) = 9 ∧ carry a (s - 5) = 0 ∧
      carry a (L - (s - 5)) = 0 ∧ a (s - 6) = 6) ∨
    (a (s - 5) = 18 ∧ carry a (L - (s - 5)) = 1 ∧
      ((a (s - 6) = 6 ∧ carry a (s - 5) = 0) ∨
       (a (s - 6) = 15 ∧ carry a (s - 5) = 1)))) ∧
  ((q (s - 6) = 1 ∧ r (s - 6) = 14 ∧ u (s - 6) = 9 ∧ v (s - 6) = 0 ∧
      carry r (s - 6) = 0 ∧ carry r (W - (s - 6)) = 1 ∧
      carry u (s - 6) = 1 ∧ carry u (W - (s - 6)) = 1 ∧
      carry v (s - 6) = 1 ∧ carry v (W - (s - 6)) = 0 ∧
      carry q (s - 5) = 0 ∧ carry q (W - (s - 6)) = 0) ∨
    (q (s - 6) = 10 ∧ r (s - 6) = 15 ∧ u (s - 6) = 12 ∧ v (s - 6) = 5 ∧
      carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 1 ∧
      carry u (s - 6) = 0 ∧ carry u (W - (s - 6)) = 1 ∧
      carry v (s - 6) = 0 ∧ carry v (W - (s - 6)) = 0 ∧
      carry q (s - 5) = 1 ∧ carry q (W - (s - 6)) = 1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.EighteenPriorEightEntryAt

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat)
    (eight : 8 ≤ s) (room : s + 1 < L)
    (entry : HighEighteenEntryPrecursorAt L W P a r u v q h p g s)
    (earlierBand : GrowingCoupledNineAt W P q h p g (s - 4))
    (farBand : GrowingCoupledNineAt W P q h p g (s - 5))
    (eightValue : q (s - 5) = 8) :
    EighteenPriorEightEntryAt L W P a r u v q h p g s := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.actual_entry_prior_eight_ports L W P a r u v q h p g s eight room entry earlierBand farBand eightValue

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.actual_entry_prior_eight_ports

example (J : Nat) (f e : Nat → Nat) (n : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.EighteenZeroOneFWindowAt J f e n ↔
  (Admissible J f ∧ carry f J = 1 ∧
  (∀ i, i < J + 1 → nextColumns f J i = e i) ∧
  0 < n ∧ n + 5 < J ∧
  (e n = 0 ∧ e (n + 1) = 1 ∧ e (n + 2) = 1 ∧
    e (n + 3) = 4 ∧ e (n + 4) = 14 ∧ e (n + 5) = 4) ∧
  f (n + 2) = 0 ∧ f (n + 3) = 4 ∧ f (n + 4) = 9 ∧ f (n + 5) = 14 ∧
  carry f (J - (n + 2)) = 0 ∧
  carry f (n + 3) = 0 ∧ carry f (J - (n + 3)) = 0 ∧
  carry f (n + 4) = 0 ∧ carry f (J - (n + 4)) = 1 ∧
  carry f (n + 5) = 0 ∧ carry f (J - (n + 5)) = 1 ∧ carry f (n + 6) = 1 ∧
  f (n + 1) = 1 + 9 * carry f (n + 2) ∧
  carry f (J - (n + 1)) = carry f (n + 2) ∧
  f n = 9 * carry f n ∧ f (n - 1) = 9 * carry f n ∧
  carry f (J - n) = carry f n ∧ carry f (J - (n - 1)) = carry f n ∧
  carry f (n + 1) = carry f n ∧
  carry f n ≤ carry f (n - 1) ∧ carry f n ≤ carry f (n + 2)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.EighteenZeroOneFWindowAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e i s j ∧
  EighteenPriorEightEntryAt L W P a r u v q h p g s ∧
  EighteenJointOuterData L J a b c e f s ∧ EightSevenOuterIncoming L J c e f ∧
  s + 1 < J ∧ EighteenZeroOneFWindowAt J f e (s - 4) ∧
  b (s - 4) = 0 ∧ carry b (s - 4) = 0 ∧ carry b (L - (s - 4)) = 0 ∧
  c (s - 4) = 0 ∧ carry c (s - 4) = 0 ∧ carry c (L - (s - 4)) = 0 ∧
  e (s - 4) = 0 ∧ carry e (s - 4) = 0 ∧ carry e (L - (s - 4)) = 0 ∧
  ((a (s - 5) = 9 ∧ b (s - 5) = 4 ∧ c (s - 5) = 2 ∧ e (s - 5) = 1 ∧
      carry b (s - 5) = 1 ∧ carry b (L - (s - 5)) = 0 ∧
      carry c (s - 5) = 0 ∧ carry c (L - (s - 5)) = 0 ∧
      carry e (s - 5) = 0 ∧ carry e (L - (s - 5)) = 0) ∨
    (a (s - 5) = 18 ∧ b (s - 5) = 9 ∧ c (s - 5) = 4 ∧ e (s - 5) = 2 ∧
      carry b (s - 5) = 0 ∧ carry b (L - (s - 5)) = 0 ∧
      carry c (s - 5) = 1 ∧ carry c (L - (s - 5)) = 0 ∧
      carry e (s - 5) = 0 ∧ carry e (L - (s - 5)) = 0)) ∧
  f (s - 6) = e (s - 5) + 9 * carry f (s - 5) ∧
  carry f (J - (s - 6)) = carry f (s - 5) ∧
  f (s - 5) = 9 * carry f (s - 4) ∧
  carry f (s - 4) ≤ carry f (s - 5)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.EighteenPriorEightOuterAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (eight : 8 ≤ s)
    (entry : HighEighteenEntryPrecursorAt L W P a r u v q h p g s)
    (outer : EightSevenOuterIncoming L J c e f)
    (joint : EighteenJointOuterData L J a b c e f s)
    (old : EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e i s j)
    (bHigh : carry b s = 1)
    (aFirst : carry a (s + 1) = 1)
    (bFirst : carry b (s + 1) = 1)
    (aLast : carry a (s + 2) = 0)
    (cLow : carry c (s - 1) = 0)
    (earlierBand : GrowingCoupledNineAt W P q h p g (s - 4))
    (farBand : GrowingCoupledNineAt W P q h p g (s - 5))
    (eightValue : q (s - 5) = 8) :
    EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.actual_entry_prior_eight_outer L W P J a r u v q h p g b c e f i s j eight entry outer joint old bHigh aFirst bFirst aLast cLow earlierBand farBand eightValue

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.actual_entry_prior_eight_outer

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.SeventeenHighEighteenOuterFourteenPriorEightData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.seventeen_high_eighteen_outer_fourteen_prior_eight L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight.seventeen_high_eighteen_outer_fourteen_prior_eight

-- R457: complete new contracts; inherited assertions above remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (eight : 8 ≤ s)
    (old : EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f i s j) :
    10 ≤ s := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.actual_prior_eight_intrinsic_room L W P J a r u v q h p g b c e f i s j eight old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.actual_prior_eight_intrinsic_room

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (ten : 10 ≤ s)
    (old : EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f i s j)
    (currentBand : GrowingCoupledNineAt W P q h p g (s - 6))
    (previousBand : GrowingCoupledNineAt W P q h p g (s - 7)) :
    h (s - 6) ≠ 1 := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.actual_prior_eight_not_one L W P J a r u v q h p g b c e f i s j ten old currentBand previousBand

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.actual_prior_eight_not_one

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f i s j ∧
  10 ≤ s ∧
  GrowingCoupledNineAt W P q h p g (s - 6) ∧
  GrowingCoupledNineAt W P q h p g (s - 7) ∧
  H4CellsAt W P q h p g u v (s - 6) ∧ h (s - 6) ≠ 1 ∧
  ((H4NineAt W P q h p g u v (s - 6) 1 4 9 0 1 0 1 ∧
      carry h (s - 6) = 0 ∧ carry h (P - (s - 6)) = 0 ∧
      carry p (s - 6) = 0 ∧ carry p (P - (s - 6)) = 1) ∨
    (FlatNineAt P h p g (s - 6) ∧
      carry h (s - 6) = 0 ∧ carry h (P - (s - 6)) = 1 ∧
      carry p (s - 6) = 0 ∧ carry p (P - (s - 6)) = 1 ∧
      (q (s - 6) = 10 →
        OneTenPhaseAt W P q h p g u v (s - 6) 0 1 0)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.EighteenPriorEightEarlierAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (ten : 10 ≤ s)
    (old : EighteenPriorEightOuterAt L W P J a r u v q h p g b c e f i s j)
    (currentBand : GrowingCoupledNineAt W P q h p g (s - 6))
    (previousBand : GrowingCoupledNineAt W P q h p g (s - 7)) :
    EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.actual_prior_eight_earlier_band L W P J a r u v q h p g b c e f i s j ten old currentBand previousBand

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.actual_prior_eight_earlier_band

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.SeventeenHighEighteenPriorEightBandData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.seventeen_high_eighteen_prior_eight_band L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand.seventeen_high_eighteen_prior_eight_band

-- R458: three exact missing OneTen transport assertions; two shared definitions already occur literally above.

open Lychrel196
open DecimalDigits
open FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryTenNextCore
open Direct196Nongrowth.TwoEntryActualTenNextHistory
open OverflowNormalizationCertificate
open Direct196Nongrowth
open SevenColumnKernel.PalindromeBridge
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open OverflowCarryNormalization
open Direct196Nongrowth.TwoEntryGrowingThirdCover
open Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
open Direct196Nongrowth.TwoEntryActualOneNextContraction
open Direct196Nongrowth.TwoEntryTenIncomingCore
open Direct196Nongrowth.TwoEntryActualTenIncomingHistory
open DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore
open DecimalWidthGrowth
open NormalizationBridge
open Agent124.PrefixK
open SevenColumn
open Agent124.FastPred
open DecimalMass
open Direct196Nongrowth.TwoEntryTenGrowingJoinCore
open SevenColumn.Certificate
open Agent124.Forward
open Agent124.CodeCert
open Agent124.FwdW3
open Direct196Nongrowth.TwoEntryActualTenGrowingHistory
open Direct196Nongrowth.TwoEntryTenThreeObstructionCore
open Direct196Nongrowth.TwoEntryActualTenThreeExclusion
open Direct196Nongrowth.TwoEntryTenZeroObstructionCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryActualTenZeroExclusion
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryActualTenContinuation
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
open Direct196Nongrowth.TwoEntryTenShiftedPhaseCore
open Direct196Nongrowth.TwoEntryActualTenShiftedPhase
open Direct196Nongrowth.TwoEntryTenBoundaryTransportCore
open Direct196Nongrowth.TwoEntryActualTenBoundaryTransport
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryActualTenEightFirstExit
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryTenAcceptedPrefixCore
open Actual196FourteenSourceEighteenZeroReturn
open Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors
open CarryHistory
open Direct196Overflow
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts
open Direct196Nongrowth.TwoEntryActualTenEightSeventeenPorts
open Direct196Nongrowth.TwoEntryTenEightFifteenEightPorts
open Direct196Nongrowth.TwoEntryActualTenEightResidualPorts
open Direct196Nongrowth.TwoEntryTenOneExitReturnCore
open Direct196Nongrowth.TwoEntryTenOneThreeReturnCore
open Direct196Nongrowth.TwoEntryActualTenEightResidualReturns
open Direct196Nongrowth.TwoEntryTenOneMixedReturnCore
open Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts
open Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open (growing_actual_interior_balance)
open Actual196TwoFourteenOuterAncestry
open Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryTenOneVariableTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i j count : Nat) :
    Direct196Nongrowth.TwoEntryTenOneVariableTransport.OneTenCanonicalWalk W P q h p g u v i j count ↔
    (∀ t, t < count →
    OneTenTwoStepData W P q h p g u v (i + 2 * t) j
      (carry u (i + 2 * t)) (carry u (W - (i + 2 * t)))
      (carry v (W - (i + 2 * t))) ∧
    (t + 1 < count →
      OneTenReturnAt W P q h p g u v (i + 2 * (t + 1))
        (carry u (i + 2 * t)) (carry u (W - (i + 2 * t)))
        (carry v (W - (i + 2 * t))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneVariableTransport.OneTenCanonicalWalk

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat) :
    Direct196Nongrowth.TwoEntryTenOneVariableTransport.OneTenExitData W P q h p g u v i j ↔
    (GrowingCoupledLowExit W P q h p g j ∧
  (∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) ∧
  ∃ count, 0 < count ∧ i + 2 * count ≤ j ∧
    q (i + 2 * count) ≠ 10 ∧
    OneTenCanonicalWalk W P q h p g u v i j count ∧
    OneTenTwoStepData W P q h p g u v (i + 2 * (count - 1)) j
      (carry u (i + 2 * (count - 1)))
      (carry u (W - (i + 2 * (count - 1))))
      (carry v (W - (i + 2 * (count - 1)))) ∧
    ((i + 2 * count = j ∧
        GrowingCoupledLowExit W P q h p g (i + 2 * count)) ∨
      (i + 2 * count < j ∧
        GrowingCoupledNineAt W P q h p g (i + 2 * count) ∧
        (q (i + 2 * count) = 1 ∨ q (i + 2 * count) = 6 ∨
          q (i + 2 * count) = 9 ∨ q (i + 2 * count) = 15 ∨
          q (i + 2 * count) = 18)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTenOneVariableTransport.OneTenExitData

example
    (W P : Nat) (q h p g u v : Nat → Nat) (i j a m n : Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hu : Admissible W u) (hv : Admissible W v)
    (cu : carry u W = 0) (cv : carry v W = 0)
    (uv : ∀ s, s < W → nextColumns u W s = v s)
    (vq : ∀ s, s < W → nextColumns v W s = q s)
    (later : i < j) (room : j < W)
    (state : OneTenPhaseAt W P q h p g u v i a m n)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s) :
    OneTenTwoStepData W P q h p g u v i j a m n ∧
      OneTenExitData W P q h p g u v i j := by
  exact Direct196Nongrowth.TwoEntryTenOneVariableTransport.one_ten_to_existing_exit W P q h p g u v i j a m n ctx hu hv cu cv uv vq later room state exited before

#print axioms Direct196Nongrowth.TwoEntryTenOneVariableTransport.one_ten_to_existing_exit

-- R458: six complete additive contracts; all parent assertions remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport

example (W P : Nat) (q h p g u v : Nat → Nat) (i j selected : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.PriorEightOneTenSelectedAt W P q h p g u v i j selected ↔
  (0 < selected ∧ i + 2 * selected ≤ j ∧
    q (i + 2 * selected) ≠ 10 ∧
    OneTenCanonicalWalk W P q h p g u v i j selected ∧
    OneTenTwoStepData W P q h p g u v (i + 2 * (selected - 1)) j
      (carry u (i + 2 * (selected - 1)))
      (carry u (W - (i + 2 * (selected - 1))))
      (carry v (W - (i + 2 * (selected - 1)))) ∧
    ((i + 2 * selected = j ∧
        GrowingCoupledLowExit W P q h p g (i + 2 * selected)) ∨
      (i + 2 * selected < j ∧
        GrowingCoupledNineAt W P q h p g (i + 2 * selected) ∧
        (q (i + 2 * selected) = 1 ∨ q (i + 2 * selected) = 6 ∨
          q (i + 2 * selected) = 9 ∨ q (i + 2 * selected) = 15 ∨
          q (i + 2 * selected) = 18)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.PriorEightOneTenSelectedAt

example (W P : Nat) (q h p g u v : Nat → Nat) (i j : Nat)
    (old : OneTenExitData W P q h p g u v i j)
    (notTen : q (i + 2) ≠ 10) :
    OneTenExitData W P q h p g u v i j ∧
      ∃ selected, PriorEightOneTenSelectedAt W P q h p g u v i j selected ∧
        selected = 1 := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.select_existing_one_ten_first_departure W P q h p g u v i j old notTen

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.select_existing_one_ten_first_departure

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.EighteenPriorEightOneTransportAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f i s j ∧
  q (s - 6) = 10 ∧ h (s - 6) = 9 ∧ s = i + 2 ∧ j = s + 1 ∧
  OneTenTwoStepData W P q h p g u v (s - 6) j 0 1 0 ∧
  OneTenExitData W P q h p g u v (s - 6) j ∧
  ∃ selected, PriorEightOneTenSelectedAt W P q h p g u v (s - 6) j selected ∧
    selected = 1 ∧
    s - 6 = i - 4 ∧ s - 6 + 1 = i - 3 ∧
    s - 6 + 2 * selected = s - 4 ∧
    s - 6 + 2 * selected = i - 2 ∧
    (s - 6 + 2 * selected) + 2 = i ∧
    s - 6 < s - 6 + 2 * selected ∧
    s - 6 + 2 * selected < i ∧ i < j ∧ j = i + 3 ∧
    q (s - 6 + 2 * selected) = 1 ∧
    r (s - 6 + 2 * selected) = 9 ∧
    u (s - 6 + 2 * selected) = 9 ∧
    v (s - 6 + 2 * selected) = 0 ∧
    carry r (s - 6 + 2 * selected) = 1 ∧
    carry r (W - (s - 6 + 2 * selected)) = 0 ∧
    carry u (s - 6 + 2 * selected) = 1 ∧
    carry v (s - 6 + 2 * selected) = 0 ∧
    carry u (W - (s - 6 + 2 * selected)) = 1 ∧
    carry v (W - (s - 6 + 2 * selected)) = 0 ∧
    carry q ((s - 6 + 2 * selected) + 1) = 0 ∧
    carry q (W - (s - 6 + 2 * selected)) = 0 ∧
    OneTenMiddleAt W P q h p g u v (s - 6 + 1) 0 1 0 ∧
    GrowingCoupledNineAt W P q h p g (s - 6 + 2 * selected) ∧
    HighDirectFlatUVMiddleAt W P q h p g u v (i - 1) ∧
    q (i - 1) = 17 ∧ HighDirectFlatUVTenAt W P q h p g u v i) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.EighteenPriorEightOneTransportAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f i s j)
    (sameEntry : s = i + 2) (sameExit : j = s + 1)
    (exited : GrowingCoupledLowExit W P q h p g j)
    (before : ∀ t, 3 ≤ t → t < j → GrowingCoupledNineAt W P q h p g t)
    (qTen : q (s - 6) = 10) (hNine : h (s - 6) = 9) :
    EighteenPriorEightOneTransportAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.actual_prior_eight_one_transport L W P J a r u v q h p g b c e f i s j old sameEntry sameExit exited before qTen hNine

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.actual_prior_eight_one_transport

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneTransportAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.SeventeenHighEighteenPriorEightOneData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.seventeen_high_eighteen_prior_eight_one L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport.seventeen_high_eighteen_prior_eight_one

-- R459: complete existing Q1 state and exact replacement consumer.

open DecimalDigits
open FoldedDecimal
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11ZeroEntrance
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport

example (W P : Nat) (q h p g : Nat → Nat) (w : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne.HighNineU11EarlierQOneAt W P q h p g w ↔
  (GrowingCoupledNineAt W P q h p g w ∧ q w = 1 ∧
  carry h (w + 1) = 0 ∧ carry h (P - (w + 1)) = 1 ∧
  carry p (w + 1) = 0 ∧ carry p (P - (w + 1)) = 1 ∧
  ((h w = 4 ∧ p w = 9 ∧
      carry h w = 0 ∧ carry h (P - w) = 0 ∧
      carry p w = 0 ∧ carry p (P - w) = 1 ∧
      (q (w - 1) = 3 ∨ q (w - 1) = 12)) ∨
   (h w = 9 ∧ p w = 9 ∧
      carry h w = 0 ∧ carry h (P - w) = 1 ∧
      carry p w = 0 ∧ carry p (P - w) = 1 ∧
      FlatNineAt P h p g w ∧
      (q (w - 1) = 8 ∨ q (w - 1) = 17)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne.HighNineU11EarlierQOneAt

example
    (W P : Nat) (q h p g : Nat → Nat) (k n : Nat)
    (before : ∀ t, t < k → GrowingCoupledNineAt W P q h p g (3 + t))
    (inside : n + 2 < k)
    (qOne : q (4 + n) = 1)
    (flat : FlatNineAt P h p g (5 + n)) :
    HighNineU11EarlierQOneAt W P q h p g (4 + n) := by
  exact Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport.earlier_q_one_from_before_flat W P q h p g k n before inside qOne flat

#print axioms Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport.earlier_q_one_from_before_flat

-- R459: four additive contracts; all prior assertions remain literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.EighteenPriorEightOneFlatAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneTransportAt L W P J a r u v q h p g b c e f i s j ∧
  HighNineU11EarlierQOneAt W P q h p g (s - 4) ∧
  q ((s - 4) - 1) = 8 ∧ q ((s - 4) + 1) = 17 ∧
  FlatNineAt P h p g (s - 4) ∧
  h (s - 4) = 9 ∧ p (s - 4) = 9 ∧
  carry h (s - 4) = 0 ∧ carry h (P - (s - 4)) = 1 ∧
  carry p (s - 4) = 0 ∧ carry p (P - (s - 4)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.EighteenPriorEightOneFlatAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j k : Nat)
    (old : EighteenPriorEightOneTransportAt L W P J a r u v q h p g b c e f i s j)
    (sameClock : j = 3 + k)
    (before : ∀ t, t < k → GrowingCoupledNineAt W P q h p g (3 + t)) :
    EighteenPriorEightOneFlatAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.actual_prior_eight_one_flat L W P J a r u v q h p g b c e f i s j k old sameClock before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.actual_prior_eight_one_flat

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneFlatAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.SeventeenHighEighteenPriorEightOneFlatData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.seventeen_high_eighteen_prior_eight_one_flat L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat.seventeen_high_eighteen_prior_eight_one_flat

-- R460: four additive contracts; the entire R459 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.EighteenPriorEightOneSharedCutsAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneFlatAt L W P J a r u v q h p g b c e f i s j ∧
  carry a (s - 4) ≤ 1 ∧
  carry a (s - 5) ≤ carry a (s - 4) ∧
  a (s - 6) = 6 + 9 * carry a (s - 5) ∧
  a (s - 5) = 9 + 9 * carry a (s - 4) ∧
  a (s - 4) = 0 ∧
  carry a (L - (s - 6)) = carry a (s - 5) ∧
  carry a (L - (s - 5)) = carry a (s - 4) ∧
  carry a (L - (s - 4)) = 0 ∧ carry a (s - 3) = 0 ∧
  r (s - 4) = 9 ∧ carry r (s - 4) = 1 ∧ carry r (W - (s - 4)) = 0 ∧
  carry r (s - 3) = 1 ∧ carry r (W - (s - 3)) = 0 ∧
  carry u (s - 3) = 1 ∧ carry u (W - (s - 3)) = 1 ∧
  carry v (s - 3) = 0 ∧ carry v (W - (s - 3)) = 1 ∧
  b (s - 5) = 4 + 5 * carry a (s - 4) ∧
  carry b (s - 5) + carry a (s - 4) = 1 ∧
  carry b (L - (s - 5)) = 0 ∧
  c (s - 5) = 2 + 2 * carry a (s - 4) ∧
  carry c (s - 5) = carry a (s - 4) ∧ carry c (L - (s - 5)) = 0 ∧
  e (s - 5) = 1 + carry a (s - 4) ∧
  carry e (s - 5) = 0 ∧ carry e (L - (s - 5)) = 0 ∧
  b (s - 4) = 0 ∧ c (s - 4) = 0 ∧ e (s - 4) = 0 ∧
  carry b (s - 4) = 0 ∧ carry b (L - (s - 4)) = 0 ∧
  carry c (s - 4) = 0 ∧ carry c (L - (s - 4)) = 0 ∧
  carry e (s - 4) = 0 ∧ carry e (L - (s - 4)) = 0 ∧
  f (s - 6) = 1 + carry a (s - 4) + 9 * carry f (s - 5) ∧
  carry f (J - (s - 6)) = carry f (s - 5) ∧
  f (s - 5) = 9 * carry f (s - 4) ∧
  carry f (s - 4) ≤ carry f (s - 5) ∧
  r (s - 4) + 10 * carry a (L - (s - 5)) =
    a (s - 5) + carry a (s - 4)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.EighteenPriorEightOneSharedCutsAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneFlatAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneSharedCutsAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.actual_prior_eight_one_shared_cuts L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.actual_prior_eight_one_shared_cuts

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneSharedCutsAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.SeventeenHighEighteenPriorEightOneSharedCutsData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.seventeen_high_eighteen_prior_eight_one_shared_cuts L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts.seventeen_high_eighteen_prior_eight_one_shared_cuts

-- R461: four additive contracts; the entire R460 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.EighteenPriorEightOneZeroEtaAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneSharedCutsAt L W P J a r u v q h p g b c e f i s j ∧
  carry a (s - 5) = 0 ∧ a (s - 6) = 6 ∧
  carry a (L - (s - 6)) = 0 ∧ a (s - 6) ≠ 15) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.EighteenPriorEightOneZeroEtaAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneSharedCutsAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneZeroEtaAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.actual_prior_eight_one_zero_eta L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.actual_prior_eight_one_zero_eta

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneZeroEtaAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.SeventeenHighEighteenPriorEightOneZeroEtaData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.seventeen_high_eighteen_prior_eight_one_zero_eta L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta.seventeen_high_eighteen_prior_eight_one_zero_eta

-- R462: four additive contracts; the entire R461 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.EighteenPriorEightOneZeroBitsAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneZeroEtaAt L W P J a r u v q h p g b c e f i s j ∧
  carry a (s - 4) = 0 ∧ a (s - 5) = 9 ∧
  b (s - 5) = 4 ∧ c (s - 5) = 2 ∧ e (s - 5) = 1 ∧
  f (s - 6) = 1 + 9 * carry f (s - 5)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.EighteenPriorEightOneZeroBitsAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneZeroEtaAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneZeroBitsAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.actual_prior_eight_one_zero_bits L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.actual_prior_eight_one_zero_bits

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneZeroBitsAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.SeventeenHighEighteenPriorEightOneZeroBitsData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.seventeen_high_eighteen_prior_eight_one_zero_bits L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits.seventeen_high_eighteen_prior_eight_one_zero_bits

-- R463: four additive contracts; the entire R462 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.EighteenPriorEightOneResidualAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneZeroBitsAt L W P J a r u v q h p g b c e f i s j ∧
  12 ≤ s ∧
  b (s - 6) = 13 ∧ carry b (s - 6) = 0 ∧ carry b (L - (s - 6)) = 1 ∧
  c (s - 6) = 6 ∧ carry c (s - 6) = 1 ∧ carry c (L - (s - 6)) = 0 ∧
  e (s - 6) = 3 ∧ carry e (s - 6) = 0 ∧ carry e (L - (s - 6)) = 0 ∧
  carry a (s - 6) ≤ 1 ∧ carry b (L - (s - 7)) ≤ 1 ∧
  carry c (L - (s - 7)) ≤ 1 ∧
  carry a (s - 6) + carry b (L - (s - 7)) ≤ 1 ∧
  1 ≤ carry b (L - (s - 7)) + carry c (L - (s - 7)) ∧
  a (s - 7) = 9 + 9 * carry a (s - 6) ∧
  carry a (L - (s - 7)) = carry a (s - 6) ∧
  (carry a (s - 6) = 0 → carry a (s - 7) = 0) ∧
  b (s - 7) = 4 + 4 * carry a (s - 6) + 5 * carry b (L - (s - 7)) ∧
  carry b (s - 7) = carry a (s - 6) ∧
  c (s - 7) = 7 + 2 * carry a (s - 6) +
    2 * carry b (L - (s - 7)) + 5 * carry c (L - (s - 7)) ∧
  carry c (s - 7) = carry b (L - (s - 7)) ∧
  e (s - 7) = 3 + carry a (s - 6) +
    carry b (L - (s - 7)) + 3 * carry c (L - (s - 7)) ∧
  carry e (s - 7) + carry c (L - (s - 7)) = 1 ∧
  carry e (L - (s - 7)) = 0 ∧
  4 ≤ e (s - 7) ∧ e (s - 7) ≤ 7 ∧
  carry f (s - 6) ≤ 1 ∧ carry f (s - 7) ≤ 1 ∧
  f (s - 7) = 2 + 9 * carry f (s - 6) ∧
  carry f (J - (s - 7)) = carry f (s - 6) ∧
  f (s - 8) = 1 + carry a (s - 6) + carry b (L - (s - 7)) +
    3 * carry c (L - (s - 7)) + 9 * carry f (s - 7) ∧
  carry f (J - (s - 8)) = carry f (s - 7)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.EighteenPriorEightOneResidualAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneZeroBitsAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneResidualAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.actual_prior_eight_one_residual L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.actual_prior_eight_one_residual

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneResidualAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.SeventeenHighEighteenPriorEightOneResidualData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.seventeen_high_eighteen_prior_eight_one_residual L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual.seventeen_high_eighteen_prior_eight_one_residual

-- R464: four additive contracts; the entire R463 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneResidualAt L W P J a r u v q h p g b c e f i s j ∧
  carry a (s - 6) + carry b (L - (s - 7)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.EighteenPriorEightOneTightCutAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneResidualAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.actual_prior_eight_one_tight_cut L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.actual_prior_eight_one_tight_cut

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.SeventeenHighEighteenPriorEightOneTightCutData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.seventeen_high_eighteen_prior_eight_one_tight_cut L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut.seventeen_high_eighteen_prior_eight_one_tight_cut

-- R465: four additive contracts; the entire R464 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f i s j ∧
  carry a (s - 6) = 0 ∧ carry b (L - (s - 7)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.EighteenPriorEightOneZeroLambdaAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.actual_prior_eight_one_zero_lambda L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.actual_prior_eight_one_zero_lambda

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.SeventeenHighEighteenPriorEightOneZeroLambdaData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.seventeen_high_eighteen_prior_eight_one_zero_lambda L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda.seventeen_high_eighteen_prior_eight_one_zero_lambda

-- R466: four additive contracts; the entire R465 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.EighteenPriorEightOneRhoOneAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j ∧
  carry c (L - (s - 7)) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.EighteenPriorEightOneRhoOneAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneRhoOneAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.actual_prior_eight_one_rho_one L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.actual_prior_eight_one_rho_one

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneRhoOneAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.SeventeenHighEighteenPriorEightOneRhoOneData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.seventeen_high_eighteen_prior_eight_one_rho_one L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne.seventeen_high_eighteen_prior_eight_one_rho_one

-- R467: four additive contracts; the entire R466 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.EighteenPriorEightOneDeltaOneAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneRhoOneAt L W P J a r u v q h p g b c e f i s j ∧
  13 ≤ s ∧
  carry f (s - 7) = 1 ∧
  f (s - 9) = 9 ∧
  carry f (s - 9) = 0 ∧
  carry f (J - (s - 9)) = 1 ∧
  f (s - 8) = 14 ∧
  carry f (s - 8) = 0 ∧
  carry f (J - (s - 8)) = 1 ∧
  e (s - 8) = 4 ∧
  carry e (s - 8) = 1 ∧
  carry e (L - (s - 8)) = 0 ∧
  c (s - 8) = 9 ∧
  carry c (s - 8) = 1 ∧
  carry c (L - (s - 8)) = 1 ∧
  b (s - 8) = 0 ∧
  carry b (L - (s - 8)) = 0 ∧
  carry b (s - 8) ≤ 1 ∧
  a (s - 8) = 1 + carry b (s - 8) ∧
  carry a (L - (s - 8)) = 0 ∧
  r (s - 7) = 10 + carry b (s - 8) ∧
  carry r (s - 7) = 0 ∧
  carry r (W - (s - 7)) = 1 ∧
  u (s - 7) = 1 + 2 * carry b (s - 8) ∧
  carry u (s - 7) = 1 ∧
  carry u (W - (s - 7)) = 0 ∧
  v (s - 7) = 4 + 4 * carry b (s - 8) ∧
  carry v (s - 7) = carry b (s - 8) ∧
  carry v (W - (s - 7)) = 0 ∧
  q (s - 7) = 8 + 9 * carry b (s - 8) ∧
  carry q (s - 6) = carry b (s - 8) ∧
  carry q (W - (s - 7)) = carry b (s - 8)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.EighteenPriorEightOneDeltaOneAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneRhoOneAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneDeltaOneAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.actual_prior_eight_one_delta_one L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.actual_prior_eight_one_delta_one

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneDeltaOneAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.SeventeenHighEighteenPriorEightOneDeltaOneData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.seventeen_high_eighteen_prior_eight_one_delta_one L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne.seventeen_high_eighteen_prior_eight_one_delta_one

-- R468: four additive contracts; the entire R467 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.EighteenPriorEightOneEarlierMiddleAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneDeltaOneAt L W P J a r u v q h p g b c e f i s j ∧
  FlatNineAt P h p g (s - 7) ∧
  OneTenMiddleAt W P q h p g u v (s - 7) 1 1 (carry b (s - 8)) ∧
  OneTenReturnAt W P q h p g u v (s - 6) 1 1 (carry b (s - 8)) ∧
  carry h (s - 7) = 0 ∧
  carry h (P - (s - 7)) = 1 ∧
  carry p (s - 7) = 0 ∧
  carry p (P - (s - 7)) = 1 ∧
  (q (s - 8) = 1 ∨ q (s - 8) = 10) ∧
  carry q (s - 7) = q (s - 8) / 10 ∧
  carry q (W - (s - 8)) = q (s - 8) / 10 ∧
  (q (s - 8) = 1 →
    r (s - 8) = 4 + 3 * carry b (s - 8) ∧
    u (s - 8) = 10 + 5 * carry b (s - 8) ∧
    v (s - 8) = 10 * carry b (s - 8) ∧
    carry r (s - 8) = 1 - carry b (s - 8) ∧
    carry r (W - (s - 8)) = 0 ∧
    carry u (s - 8) = 0 ∧ carry u (W - (s - 8)) = 1 ∧
    carry v (s - 8) = 1 ∧ carry v (W - (s - 8)) = carry b (s - 8)) ∧
  (q (s - 8) = 10 →
    r (s - 8) = 5 + 3 * carry b (s - 8) ∧
    u (s - 8) = 12 + 5 * carry b (s - 8) ∧
    v (s - 8) = 5 + 10 * carry b (s - 8) ∧
    carry r (s - 8) = 1 - carry b (s - 8) ∧
    carry r (W - (s - 8)) = 0 ∧
    carry u (s - 8) = 1 ∧ carry u (W - (s - 8)) = 1 ∧
    carry v (s - 8) = 0 ∧ carry v (W - (s - 8)) = carry b (s - 8))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.EighteenPriorEightOneEarlierMiddleAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneDeltaOneAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneEarlierMiddleAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.actual_prior_eight_one_earlier_middle L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.actual_prior_eight_one_earlier_middle

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneEarlierMiddleAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.SeventeenHighEighteenPriorEightOneEarlierMiddleData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.seventeen_high_eighteen_prior_eight_one_earlier_middle L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle.seventeen_high_eighteen_prior_eight_one_earlier_middle

-- R469: four additive contracts; the entire R468 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.EighteenPriorEightOneEarlierBandAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneEarlierMiddleAt L W P J a r u v q h p g b c e f i s j ∧
  (∀ n, 3 ≤ n → n < j → GrowingCoupledNineAt W P q h p g n) ∧
  GrowingCoupledNineAt W P q h p g (s - 9) ∧
  GrowingCoupledNineAt W P q h p g (s - 8) ∧
  H4CellsAt W P q h p g u v (s - 8) ∧
  h (s - 8) ≠ 1 ∧
  (q (s - 8) = 1 → HighNineU11EarlierQOneAt W P q h p g (s - 8)) ∧
  ((H4NineAt W P q h p g u v (s - 8) 1 4 9 0 1 0 1 ∧
      carry h (s - 8) = 0 ∧ carry h (P - (s - 8)) = 0 ∧
      carry p (s - 8) = 0 ∧ carry p (P - (s - 8)) = 1) ∨
    (FlatNineAt P h p g (s - 8) ∧
      carry h (s - 8) = 0 ∧ carry h (P - (s - 8)) = 1 ∧
      carry p (s - 8) = 0 ∧ carry p (P - (s - 8)) = 1 ∧
      (q (s - 8) = 10 →
        OneTenPhaseAt W P q h p g u v (s - 8) 1 1 (carry b (s - 8)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.EighteenPriorEightOneEarlierBandAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneEarlierMiddleAt L W P J a r u v q h p g b c e f i s j)
    (before : ∀ n, 3 ≤ n → n < j → GrowingCoupledNineAt W P q h p g n) :
    EighteenPriorEightOneEarlierBandAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.actual_prior_eight_one_earlier_band L W P J a r u v q h p g b c e f i s j old before

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.actual_prior_eight_one_earlier_band

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneEarlierBandAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.SeventeenHighEighteenPriorEightOneEarlierBandData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.seventeen_high_eighteen_prior_eight_one_earlier_band L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand.seventeen_high_eighteen_prior_eight_one_earlier_band

-- R470: four additive contracts; the entire R469 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.EighteenPriorEightOneTauTenAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneEarlierBandAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 10 → carry b (s - 8) = 0) ∧
  (carry b (s - 8) = 1 → q (s - 8) = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.EighteenPriorEightOneTauTenAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneEarlierBandAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneTauTenAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.actual_prior_eight_one_tau_ten L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.actual_prior_eight_one_tau_ten

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneTauTenAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.SeventeenHighEighteenPriorEightOneTauTenData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.seventeen_high_eighteen_prior_eight_one_tau_ten L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion.seventeen_high_eighteen_prior_eight_one_tau_ten

-- R471: four additive contracts; the entire R470 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneTauTenAt L W P J a r u v q h p g b c e f i s j ∧
  carry b (s - 8) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.EighteenPriorEightOneTauZeroAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneTauTenAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.actual_prior_eight_one_tau_zero L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.actual_prior_eight_one_tau_zero

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.SeventeenHighEighteenPriorEightOneTauZeroData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.seventeen_high_eighteen_prior_eight_one_tau_zero L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero.seventeen_high_eighteen_prior_eight_one_tau_zero

-- R472: four additive contracts; the entire R471 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.EighteenPriorEightOneTauZeroQOneAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 1 →
    HighNineU11EarlierQOneAt W P q h p g (s - 8) ∧
    14 ≤ s ∧
    ((a (s - 9) = 3 ∧
    b (s - 9) = 1 ∧
    c (s - 9) = 10 ∧
    e (s - 9) = 15 ∧
    carry a (s - 8) = 0 ∧
    carry a (L - (s - 9)) = 0 ∧
    carry b (s - 9) = 1 ∧
    carry b (L - (s - 9)) = 0 ∧
    carry c (s - 9) = 0 ∧
    carry c (L - (s - 9)) = 1 ∧
    carry e (s - 9) = 0 ∧
    carry e (L - (s - 9)) = 1 ∧
    a (s - 10) = 9 ∧
    b (s - 10) = 9 ∧
    c (s - 10) = 9 ∧
    e (s - 10) = 9 ∧
    f (s - 10) = 5 ∧
    carry a (L - (s - 10)) = 0 ∧
    carry b (s - 10) = 1 ∧
    carry b (L - (s - 10)) = 0 ∧
    carry c (s - 10) = 0 ∧
    carry c (L - (s - 10)) = 1 ∧
    carry e (s - 10) = 0 ∧
    carry e (L - (s - 10)) = 1 ∧
    carry f (J - (s - 10)) = 0 ∧
    q (s - 9) ≠ 17 ∧
    ((q (s - 9) = 3 ∧
        r (s - 9) = 12 ∧
        u (s - 9) = 5 ∧
        v (s - 9) = 11 ∧
        carry r (s - 9) = 1 ∧
        carry r (W - (s - 9)) = 1 ∧
        carry u (s - 9) = 0 ∧
        carry u (W - (s - 9)) = 0 ∧
        carry v (s - 9) = 1 ∧
        carry v (W - (s - 9)) = 1 ∧
        carry a (s - 10) = 0 ∧
        carry a (s - 9) = 0) ∨
      (q (s - 9) = 8 ∧
        r (s - 9) = 13 ∧
        u (s - 9) = 6 ∧
        v (s - 9) = 14 ∧
        carry r (s - 9) = 0 ∧
        carry r (W - (s - 9)) = 1 ∧
        carry u (s - 9) = 1 ∧
        carry u (W - (s - 9)) = 0 ∧
        carry v (s - 9) = 0 ∧
        carry v (W - (s - 9)) = 1 ∧
        carry a (s - 10) = 1 ∧
        carry a (s - 9) = 1) ∨
      (q (s - 9) = 12 ∧
        r (s - 9) = 13 ∧
        u (s - 9) = 7 ∧
        v (s - 9) = 16 ∧
        carry r (s - 9) = 1 ∧
        carry r (W - (s - 9)) = 1 ∧
        carry u (s - 9) = 1 ∧
        carry u (W - (s - 9)) = 0 ∧
        carry v (s - 9) = 0 ∧
        carry v (W - (s - 9)) = 1 ∧
        carry a (s - 10) = 1 ∧
        carry a (s - 9) = 1))) ∨
      (a (s - 9) = 12 ∧ b (s - 9) = 6 ∧ c (s - 9) = 12 ∧ e (s - 9) = 16 ∧
      carry a (s - 8) = 1 ∧ carry a (L - (s - 9)) = 1 ∧
      carry b (s - 9) = 0 ∧ carry b (L - (s - 9)) = 0 ∧
      carry c (s - 9) = 1 ∧ carry c (L - (s - 9)) = 1 ∧
      carry e (s - 9) = 0 ∧ carry e (L - (s - 9)) = 1 ∧
      a (s - 10) = 18 ∧ b (s - 10) = 9 ∧ c (s - 10) = 14 ∧
      e (s - 10) = 6 ∧ f (s - 10) = 6 ∧ f (s - 11) = 0 ∧
      carry a (s - 9) = 1 ∧ carry a (L - (s - 10)) = 1 ∧
      carry b (s - 10) = 0 ∧ carry b (L - (s - 10)) = 0 ∧
      carry c (s - 10) = 0 ∧ carry c (L - (s - 10)) = 1 ∧
      carry e (s - 10) = 1 ∧ carry e (L - (s - 10)) = 0 ∧
      carry f (s - 10) = 0 ∧ carry f (J - (s - 10)) = 0 ∧
      carry f (J - (s - 11)) = 0 ∧
      15 ≤ s ∧
      q (s - 9) = 3 ∧ r (s - 9) = 12 ∧ u (s - 9) = 5 ∧ v (s - 9) = 11 ∧
      carry r (s - 9) = 1 ∧ carry r (W - (s - 9)) = 1 ∧
      carry u (s - 9) = 0 ∧ carry u (W - (s - 9)) = 0 ∧
      carry v (s - 9) = 1 ∧ carry v (W - (s - 9)) = 1)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.EighteenPriorEightOneTauZeroQOneAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneTauZeroAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOneTauZeroQOneAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.actual_prior_eight_one_tau_zero_q_one L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.actual_prior_eight_one_tau_zero_q_one

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOneTauZeroQOneAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.SeventeenHighEighteenPriorEightOneTauZeroQOneData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.seventeen_high_eighteen_prior_eight_one_tau_zero_q_one L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne.seventeen_high_eighteen_prior_eight_one_tau_zero_q_one

-- R473: four additive contracts; the entire R472 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.EighteenPriorEightOnePhysicalMiddleAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOneTauZeroQOneAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 1 →
    H4CellsAt W P q h p g u v (s - 9) ∧
    ((q (s - 9) = 3 ∧
        H4NineAt W P q h p g u v (s - 9) 3 4 9 0 0 0 1 ∧
        carry h (s - 9) = 1 ∧ carry h (P - (s - 9)) = 0 ∧
        carry p (s - 9) = 0 ∧ carry p (P - (s - 9)) = 1 ∧
        (q (s - 10) = 1 ∨ q (s - 10) = 10)) ∨
      (q (s - 9) = 8 ∧
        H4NineAt W P q h p g u v (s - 9) 8 9 9 0 1 0 1 ∧
        FlatNineAt P h p g (s - 9) ∧
        TenPhaseMiddleAt W P q h p g u v (s - 9) 1 0 ∧
        carry h (s - 9) = 0 ∧ carry h (P - (s - 9)) = 1 ∧
        carry p (s - 9) = 0 ∧ carry p (P - (s - 9)) = 1 ∧
        (q (s - 10) = 1 ∨ q (s - 10) = 10)) ∨
      (q (s - 9) = 12 ∧
        H4NineAt W P q h p g u v (s - 9) 12 2 4 0 0 0 1 ∧
        carry h (s - 9) = 0 ∧ carry h (P - (s - 9)) = 0 ∧
        carry p (s - 9) = 0 ∧ carry p (P - (s - 9)) = 0 ∧
        q (s - 10) = 9 ∧ carry q (s - 10) = 0 ∧
        carry q (s - 9) = 0 ∧ carry q (W - (s - 10)) = 1) ∨
      (q (s - 9) = 12 ∧
        H4NineAt W P q h p g u v (s - 9) 3 4 9 0 0 0 1 ∧
        carry h (s - 9) = 1 ∧ carry h (P - (s - 9)) = 0 ∧
        carry p (s - 9) = 0 ∧ carry p (P - (s - 9)) = 1 ∧
        (q (s - 10) = 1 ∨ q (s - 10) = 10))) ∧
    q (s - 9) ≠ 12 ∧
    ((q (s - 9) = 3 ∧
        H4NineAt W P q h p g u v (s - 9) 3 4 9 0 0 0 1 ∧
        carry h (s - 9) = 1 ∧ carry h (P - (s - 9)) = 0 ∧
        carry p (s - 9) = 0 ∧ carry p (P - (s - 9)) = 1 ∧
        (q (s - 10) = 1 ∨ q (s - 10) = 10)) ∨
      (q (s - 9) = 8 ∧
        H4NineAt W P q h p g u v (s - 9) 8 9 9 0 1 0 1 ∧
        FlatNineAt P h p g (s - 9) ∧
        TenPhaseMiddleAt W P q h p g u v (s - 9) 1 0 ∧
        carry h (s - 9) = 0 ∧ carry h (P - (s - 9)) = 1 ∧
        carry p (s - 9) = 0 ∧ carry p (P - (s - 9)) = 1 ∧
        (q (s - 10) = 1 ∨ q (s - 10) = 10))) ∧
    (a (s - 9) = 12 →
      (a (s - 9) = 12 ∧ b (s - 9) = 6 ∧ c (s - 9) = 12 ∧ e (s - 9) = 16 ∧
      carry a (s - 8) = 1 ∧ carry a (L - (s - 9)) = 1 ∧
      carry b (s - 9) = 0 ∧ carry b (L - (s - 9)) = 0 ∧
      carry c (s - 9) = 1 ∧ carry c (L - (s - 9)) = 1 ∧
      carry e (s - 9) = 0 ∧ carry e (L - (s - 9)) = 1 ∧
      a (s - 10) = 18 ∧ b (s - 10) = 9 ∧ c (s - 10) = 14 ∧
      e (s - 10) = 6 ∧ f (s - 10) = 6 ∧ f (s - 11) = 0 ∧
      carry a (s - 9) = 1 ∧ carry a (L - (s - 10)) = 1 ∧
      carry b (s - 10) = 0 ∧ carry b (L - (s - 10)) = 0 ∧
      carry c (s - 10) = 0 ∧ carry c (L - (s - 10)) = 1 ∧
      carry e (s - 10) = 1 ∧ carry e (L - (s - 10)) = 0 ∧
      carry f (s - 10) = 0 ∧ carry f (J - (s - 10)) = 0 ∧
      carry f (J - (s - 11)) = 0 ∧
      15 ≤ s ∧
      q (s - 9) = 3 ∧ r (s - 9) = 12 ∧ u (s - 9) = 5 ∧ v (s - 9) = 11 ∧
      carry r (s - 9) = 1 ∧ carry r (W - (s - 9)) = 1 ∧
      carry u (s - 9) = 0 ∧ carry u (W - (s - 9)) = 0 ∧
      carry v (s - 9) = 1 ∧ carry v (W - (s - 9)) = 1)))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.EighteenPriorEightOnePhysicalMiddleAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOneTauZeroQOneAt L W P J a r u v q h p g b c e f i s j) :
    EighteenPriorEightOnePhysicalMiddleAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.actual_prior_eight_one_physical_middle L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.actual_prior_eight_one_physical_middle

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.SeventeenHighEighteenPriorEightOnePhysicalMiddleData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenPriorEightOnePhysicalMiddleAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.SeventeenHighEighteenPriorEightOnePhysicalMiddleData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOnePhysicalMiddleData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.seventeen_high_eighteen_prior_eight_one_physical_middle L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle.seventeen_high_eighteen_prior_eight_one_physical_middle

-- R474: four additive contracts; the entire corrected R473 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenPriorEightOnePhysicalMiddleAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 1 → a (s - 9) = 12 →
    16 ≤ s ∧
    q (s - 10) = 10 ∧
    q (s - 11) = 17 ∧
    ReversedHNineAt W P q h p g u v (s - 10) ∧
    H4CellsAt W P q h p g u v (s - 10) ∧
    h (s - 10) = 9 ∧
    p (s - 10) = 9 ∧
    carry h (s - 10) = 1 ∧
    carry h (P - (s - 10)) = 0 ∧
    carry p (s - 10) = 0 ∧
    carry p (P - (s - 10)) = 1 ∧
    r (s - 10) = 13 ∧
    u (s - 10) = 7 ∧
    v (s - 10) = 14 ∧
    carry r (s - 10) = 0 ∧
    carry r (W - (s - 10)) = 1 ∧
    carry u (s - 10) = 0 ∧
    carry u (W - (s - 10)) = 0 ∧
    carry v (s - 10) = 1 ∧
    carry v (W - (s - 10)) = 1 ∧
    a (s - 11) = 4 ∧
    b (s - 11) = 2 ∧
    c (s - 11) = 0 ∧
    e (s - 11) = 10 ∧
    f (s - 11) = 0 ∧
    f (s - 12) = 9 ∧
    carry a (s - 10) = 0 ∧
    carry a (L - (s - 11)) = 0 ∧
    carry b (s - 11) = 0 ∧
    carry b (L - (s - 11)) = 0 ∧
    carry c (s - 11) = 1 ∧
    carry c (L - (s - 11)) = 0 ∧
    carry e (s - 11) = 0 ∧
    carry e (L - (s - 11)) = 1 ∧
    carry f (s - 11) = 1 ∧
    carry f (s - 12) = 1 ∧
    carry f (J - (s - 12)) = 0 ∧
    u (s - 11) = 9 ∧
    v (s - 11) = 18 ∧
    carry r (s - 11) = 0 ∧
    carry u (s - 11) = 0 ∧
    carry u (W - (s - 11)) = 0 ∧
    carry v (s - 11) = 0 ∧
    carry v (W - (s - 11)) = 1 ∧
    TrueUVAt W u v q (s - 11) ∧
    ((r (s - 11) = 4 ∧ carry r (W - (s - 11)) = 0 ∧
      a (s - 12) = 0 ∧ carry a (s - 11) = 0 ∧
      carry a (L - (s - 12)) = 0) ∨
     (r (s - 11) = 9 ∧ carry r (W - (s - 11)) = 1 ∧
      ((a (s - 12) = 5 ∧ carry a (s - 11) = 0 ∧
        carry a (L - (s - 12)) = 0) ∨
       (a (s - 12) = 14 ∧ carry a (s - 11) = 1 ∧
        carry a (L - (s - 12)) = 1)))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.EighteenExceptionalTwelvePredecessorAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenPriorEightOnePhysicalMiddleAt L W P J a r u v q h p g b c e f i s j) :
    EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.actual_exceptional_twelve_predecessor L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.actual_exceptional_twelve_predecessor

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.SeventeenHighEighteenExceptionalTwelvePredecessorData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.SeventeenHighEighteenExceptionalTwelvePredecessorData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOnePhysicalMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelvePredecessorData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.seventeen_high_eighteen_exceptional_twelve_predecessor L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor.seventeen_high_eighteen_exceptional_twelve_predecessor

-- R475: four additive contracts; the entire R474 audit remains literal.


set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.EighteenExceptionalTwelveRFourAt L W P J a r u v q h p g b c e f i s j ↔
  (EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 1 → a (s - 9) = 12 →
    17 ≤ s ∧
    r (s - 11) = 4 ∧
    carry r (W - (s - 11)) = 0 ∧
    a (s - 12) = 0 ∧
    carry a (s - 11) = 0 ∧
    carry a (L - (s - 12)) = 0 ∧
    b (s - 12) = 0 ∧
    c (s - 12) = 10 ∧
    e (s - 12) = 4 ∧
    f (s - 13) = 14 ∧
    carry b (s - 12) = 0 ∧
    carry b (L - (s - 12)) = 0 ∧
    carry c (s - 12) = 0 ∧
    carry c (L - (s - 12)) = 1 ∧
    carry e (s - 12) = 1 ∧
    carry e (L - (s - 12)) = 0 ∧
    carry f (J - (s - 13)) = 1 ∧
    carry f (s - 13) ≤ 1 ∧
    r (s - 12) ≤ 2 ∧
    u (s - 12) ≤ 4 ∧
    v (s - 12) ≤ 9 ∧
    carry r (W - (s - 12)) = 0 ∧
    carry u (W - (s - 12)) = 0 ∧
    u (s - 12) = 2 * r (s - 12) + carry r (s - 12) ∧
    v (s - 12) = 2 * u (s - 12) + carry u (s - 12) ∧
    TrueUVAt W u v q (s - 12))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.EighteenExceptionalTwelveRFourAt

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j) :
    EighteenExceptionalTwelveRFourAt L W P J a r u v q h p g b c e f i s j := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.actual_exceptional_twelve_r_four L W P J a r u v q h p g b c e f i s j old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.actual_exceptional_twelve_r_four

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.SeventeenHighEighteenExceptionalTwelveRFourData L W P J a r u v q h p g b c e f ↔
  (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenExceptionalTwelveRFourAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.SeventeenHighEighteenExceptionalTwelveRFourData

example (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOnePhysicalMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelvePredecessorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelveRFourData L W P J a r u v q h p g b c e f := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.seventeen_high_eighteen_exceptional_twelve_r_four L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour.seventeen_high_eighteen_exceptional_twelve_r_four
