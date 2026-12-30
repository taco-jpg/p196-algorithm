import P196.Direct196Nongrowth.KFourUnitFourPreviousImageActual
import P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore

/-!
A literal original29 consumer. The already selected W at t-9 is retained
and its genuine t-10 predecessor is produced once. The complete old
result, including the old j/k tuple and every outgoing alternative,
is the first projection. No room, growth choice, or clock premise is
added. Both zero and nine alternatives remain explicit.
SOURCE_ONLY_UNCOMPILED. The full original-frame object context is unbound.
-/
namespace Direct196Nongrowth.KFourUnitFourEarlierImageActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore


open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore

set_option autoImplicit false
set_option Elab.async false

structure OriginalEarlierImage (t R : Nat) (z : Nat → Nat) : Prop where
  time_lower : 12 ≤ t
  actual_earlier :
    ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t - 9)) w K ∧
      step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
      SameIncomingDigits w z K R ∧ PreviousPrefixCases w z K R ∧
      carry (columnSum w K) K = 1 ∧ columnSum z R 2 = 9 ∧
      Canonical (orbit 196 (t - 10)) v J ∧
      step (orbit 196 (t - 10)) = orbit 196 (t - 9) ∧
      SameIncomingDigits v w J K ∧ EarlierPrefix v w J K ∧
      CoupledEarlierThird v w z J K R ∧
      (∃ i, 3 ≤ i ∧ i < J ∧ 2 * i < J ∧ 10 ≤ columnSum v J i) ∧
      ¬ Palindrome (orbit 196 (t - 9)) ∧
      ¬ Palindrome (orbit 196 (t - 10))

theorem same_supplied_earlier_image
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
    ((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z := by
  have hOld := same_supplied_previous_image
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  obtain ⟨w, K, hw, hWZ, hEdge, hPrefix, hGrow, hNine, hNotW⟩ :=
    hOld.2.actual_predecessor
  have hSaved := hPrefix
  rcases hPrefix with hng | hg
  · have hc := hng.2.1
    omega
  · rcases hg with ⟨_, _, hK5, hW0, hW1, _, _, _, _, _, _, _, hThird⟩
    have hW2 : columnSum w K 2 = 0 ∨ columnSum w K 2 = 9 := by
      rcases hThird.2 with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    obtain ⟨ht, v, J, hv, hVW, hIncoming, hPrevious⟩ :=
      actual_earlier_predecessor t K w hw hK5 hW0 hW1 hW2
    have hSelected := hOld.2.selected_old_third
    rcases hSelected with ⟨_, _, hZlow, hZback, _, _⟩
    have hCoupled := correlate_growing_third
      J K R v w z hPrevious hSaved hGrow hEdge.carry_bounds hZlow hZback
    have hInner := earlier_inner_high
      (orbit 196 (t - 10)) (orbit 196 (t - 9)) J K v w hv hVW hPrevious hNotW
    refine ⟨hOld, ?_⟩
    exact {
      time_lower := ht
      actual_earlier := ⟨w, K, v, J, hw, hWZ, hEdge, hSaved, hGrow, hNine,
        hv, hVW, hIncoming, hPrevious, hCoupled, hInner, hNotW,
        hF.no_earlier_hit (t - 10) (by omega)⟩
    }

#print axioms same_supplied_earlier_image

end Direct196Nongrowth.KFourUnitFourEarlierImageActual
