import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore

/-!
The complete prior Original29 result is the first conjunct.
The same canonical t-11 witness also carries every finite post-reset
balance and every strictly pre-departure nine-band specialization.
No original caller hypothesis, tuple, order, or reflected orientation is added.
SOURCE_ONLY_UNCOMPILED. Original actual context remains UNBOUND.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual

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

open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual

set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.KFourUnitFourZeroThirdSelectorActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore


open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore

def GenuineZeroThirdBalancedReset (t J K j : Nat) (v Q Z Y A : Nat → Nat) : Prop :=
  12 ≤ t ∧
    ∃ u : Nat → Nat,
      Canonical (orbit 196 (t - 11)) u J ∧
      step (orbit 196 (t - 11)) = orbit 196 (t - 10) ∧
      SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
      SixNineZeroPorts (columnSum u J) v J ∧
      ¬ Palindrome (orbit 196 (t - 11)) ∧
      (∀ i, i < J →
        columnSum v J i +
            10 * (carry (columnSum u J) (i + 1) + carry (columnSum u J) (J - i)) =
          2 * columnSum u J i + carry (columnSum u J) i +
            carry (columnSum u J) (J - 1 - i)) ∧
      (columnSum u J 3 ≤ 4 ∧ carry (columnSum u J) 4 = 0 ∧
        columnSum v J 3 =
          2 * columnSum u J 3 + 1 + backCarry (columnSum u J) J 4 ∧
        backCarry (columnSum u J) J 4 ≤ 1 ∧
        (columnSum u J 3 = 4 → backCarry (columnSum u J) J 4 = 0)) ∧
      (∀ i, 3 ≤ i → i ≤ j →
        EarlierBandEquation (columnSum u J) (columnSum v J) Q Z Y A K i) ∧
      (∀ n, 4 + n ≤ j + 1 →
        PostResetBalance (columnSum u J) (columnSum v J) Q Z Y A K n) ∧
      (∀ n, 4 + n ≤ j →
        NineBandConstraint (columnSum u J) (columnSum v J) Q Z Y K n)

def SameRetainedZeroThirdBandBalance (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 → j < m →
    GenuineZeroThirdBalancedReset t J K j v (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V)

theorem same_supplied_zero_third_band_balance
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
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
    SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdBandBalance t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_first_reset
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero hjm
  have hGenuine := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero hjm
  obtain ⟨ht, u, hu, hstep, hMap, hng, hports, hNot, hEq, hReset, hBE⟩ :=
    hGenuine
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
    _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hJK : J = K := hVPrefix.width
  have hS : Admissible K (columnSum u J) := by
    simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
  have hmK := hFirst.valid
  have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
    rcases hTail with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, _hCut, _hExit,
      _hjk, _hkU, _hHalf, _hHighE, hAband, _hAcut, _hAlo, _hAupper, _hRest⟩
    intro i hi hij
    exact (hAband i hi hij).1
  have hBalanced : ∀ n, 4 + n ≤ j + 1 →
      PostResetBalance (columnSum u J) (columnSum v J) (columnSum w K)
        (columnSum z R) (columnSum y M) (columnSum x V) K n := by
    intro n hn
    exact post_reset_interval_balance
      (columnSum u J) (columnSum v J) (columnSum w K)
      (columnSum z R) (columnSum y M) (columnSum x V) K n
      hS hRows hports.low3 hReset.2.1 (by omega) (by
        intro r hr
        exact hBE (4 + r) (by omega) (by omega))
  refine ⟨ht, u, hu, hstep, hMap, hng, hports, hNot, hEq, hReset, hBE,
    hBalanced, ?_⟩
  intro n hn
  exact post_reset_nine_band
    (columnSum u J) (columnSum v J) (columnSum w K)
    (columnSum z R) (columnSum y M) (columnSum x V) K n
    (hBalanced n (by omega)) (by
      intro r hr
      exact hBand (4 + r) (by omega) (by omega))

#print axioms GenuineZeroThirdBalancedReset
#print axioms SameRetainedZeroThirdBandBalance
#print axioms same_supplied_zero_third_band_balance

end Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceActual
