import P196.Direct196Nongrowth.KFourUnitFourReverseContinuation
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry

/-!
An additive original29 attachment. The original output is retained
literally, including its SAME j/k tuple and every old branch. A genuine
canonical row at t-9 is produced from the orbit and joined to SAME z.
No age, room, growth choice, least-high or k-order premise is added.
The t-10 numeric orbit edge eliminates the nongrowing predecessor mode;
no second retained inverse row is selected.
SOURCE_ONLY_UNCOMPILED. The full original-frame object context is unbound.
-/
namespace Direct196Nongrowth.KFourUnitFourPreviousImageActual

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

set_option autoImplicit false
set_option Elab.async false

structure OriginalPreviousImage (t R M : Nat) (z y : Nat → Nat) : Prop where
  time_lower : 11 ≤ t
  actual_predecessor :
    ∃ (w : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t - 9)) w K ∧
      step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
      SameIncomingDigits w z K R ∧ PreviousPrefixCases w z K R ∧
      carry (columnSum w K) K = 1 ∧ columnSum z R 2 = 9 ∧
      ¬ Palindrome (orbit 196 (t - 9))
  selected_old_third :
    columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
    carry (columnSum z R) 3 = 1 ∧
    carry (columnSum z R) (R - 3) = 0 ∧
    y 2 = 0 ∧ y (M - 3) = 9
  excluded_four_eight :
    ¬ (z 0 = 1 ∧ z (R - 1) = 2 ∧ z 1 = 4 ∧ z (R - 2) = 8)
  fixed_allocation_excluded :
    orbit 196 (t - 8) ≠
      Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedValue 0

theorem same_supplied_previous_image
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
    (columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y := by
  have hOld := same_supplied_positive_reverse_continuation
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hZ := hp.2
  rcases hZ with ⟨_, _, _, _, _, _, hZ0, hZ1, _, _, _, _, _, hZcases⟩
  have hZ2 : columnSum z R 2 = 4 ∨ columnSum z R 2 = 9 ∨
      columnSum z R 2 = 6 := by
    rcases hZcases with h | h | h
    · exact Or.inl h.2.1
    · exact Or.inr (Or.inl h.2.1)
    · exact Or.inr (Or.inr h.2.1)
  obtain ⟨ht, w, K, hw, hWZ, hEdge, hPrefix, hGrow, hNine⟩ :=
    actual_predecessor_grows t R z hz hZ0 hZ1 hZ2
  have hSelected :
      columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧
      carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9 := by
    rcases hZcases with h | h | h
    · have hFour := h.2.1
      omega
    · exact h
    · have hSix := h.2.1
      omega
  have hR : 5 ≤ R := by
    rcases hPrefix with h | h
    · have hwidth := h.1
      have hK := h.2.2.1
      omega
    · have hwidth := h.1
      have hK := h.2.2.1
      omega
  have hExcluded :
      ¬ (z 0 = 1 ∧ z (R - 1) = 2 ∧ z 1 = 4 ∧ z (R - 2) = 8) := by
    rintro ⟨_, hLead, hLow, hHigh⟩
    have hIndex : R - 1 - 1 = R - 2 := by omega
    have hHigh' : z (R - 1 - 1) = 8 := by
      simpa only [hIndex] using hHigh
    exact canonical_four_eight_not_image (orbit 196 (t - 8)) R 1 z hz
      (by omega) (by omega) hLow hHigh' (orbit 196 (t - 9)) hWZ
  have hFixed :
      orbit 196 (t - 8) ≠
        Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedValue 0 := by
    intro heq
    exact fixed_oldest_not_in_step_image (orbit 196 (t - 9)) (hWZ.trans heq)
  refine ⟨hOld, ?_⟩
  exact {
    time_lower := ht
    actual_predecessor := ⟨w, K, hw, hWZ, hEdge, hPrefix, hGrow, hNine,
      hF.no_earlier_hit (t - 9) (by omega)⟩
    selected_old_third := hSelected
    excluded_four_eight := hExcluded
    fixed_allocation_excluded := hFixed
  }

#print axioms same_supplied_previous_image

end Direct196Nongrowth.KFourUnitFourPreviousImageActual
