import P196.Direct196Nongrowth.KFourUnitFourRetainedIncomingPorts
import P196.Direct196Nongrowth.FourEntryStrong
import P196.Direct196Nongrowth.KFourUnitFourReverseContinuationCore
import P196.Direct196Nongrowth.KFourUnitFourEarlierImageCore
import P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore

/-!
Universal-only projection of the retained zero-third selector.
The literal original29 inputs and the complete SAME-tuple antecedent
remain. No earlier-tuple existence or OriginalEarlierHigh conjunction
is returned. The selected old third is derived directly from the
admitted PreviousImageCore.actual_predecessor_grows contract and hp.

The copied retained-row and departure definitions have separate names;
their entire bodies are preserved. No original declaration is changed.
This removes the actual PreviousImage/EarlierImage/EarlierHigh supplier
calls and the ReturnPhysicalAncestry dependency from the proof.

SOURCE_ONLY_UNCOMPILED. Original input-type import ancestry remains
explicitly UNBOUND; no completed original29 or original196 claim.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual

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

set_option autoImplicit false
set_option Elab.async false

def ProjectedEarlierRowsRetained (t R : Nat) (z w : Nat → Nat) (K : Nat)
    (v : Nat → Nat) (J : Nat) : Prop :=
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

/-- The entire old departure tuple after its two existential binders.
All old alternatives, the later high, and every nested continuation
remain part of this definition. -/
def ProjectedDepartureAt (A B G E Y Z : Nat → Nat) (V U j k : Nat) : Prop :=
  let _ := Y;
  let _ := Z;
  3 ≤ j ∧ j < U ∧ 2 * j + 2 ≤ U ∧
    (∀ i, 2 ≤ i → i < j → B i = 9) ∧
    (∀ i, 2 ≤ i → i < j → E i = 0) ∧
    NineCut B G U j ∧ NineExit B G E U j ∧
    j + 1 ≤ k ∧ k < U + 1 ∧ 2 * k < U + 1 ∧ 10 ≤ E k ∧
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧ B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 ∧
    TripleLowCut E (U + 1) j ∧
    (∀ i, 2 ≤ i → i < j → row1 E (U + 1) i ≤ 1 ∧ row2 E (U + 1) i ≤ 3) ∧
    Direct196Nongrowth.TripleLowGuard
      (2 * A j + backCarry B U (j + 1) - 9)
      (carry E (U - j)) (carry (row1 E (U + 1)) (U - j))
      (carry (row2 E (U + 1)) (U - j)) ∧
    E j ≠ 6 ∧ ¬ (A j = 7 ∧ backCarry B U (j + 1) = 1) ∧
    (E j = 4 → FourLowerNext A B G E V U j) ∧
    (E j = 0 → ZeroNext A B G E V U j ∧
      (E (j + 1) = 0 →
        ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧ ReverseNineCut A B G V U m ∧
          ReverseDeparture A B G E V U m ∧
          (∀ i, j + 1 + 1 ≤ i → i < m →
            A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
              ReverseNineCut A B G V U i))) ∧
    (E j = 1 → OneFollowing A B G E V U j) ∧
    (E j = 2 → TwoFollowing A B G E V U j) ∧
    (E j = 3 → ThreeFollowing A B G E V U j) ∧
    (E j = 0 → E (j + 1) = 0) ∧
    (E j = 0 →
      ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧
        ReverseContinuationForm A B G E V U m k ∧
        (∀ i, 2 ≤ i → i < m → E i = 0) ∧
        (∀ i, j + 1 + 1 ≤ i → i < m →
          A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
            ReverseNineCut A B G V U i))

def SameProjectedZeroThirdExclusion (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    ProjectedEarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    ProjectedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 → m ≤ j →
    ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9)

/-- The original caller supplies no new selector, ordering, reset, or
nine-band premise. The conclusion is uniform over every SAME retained
tuple; this theorem does not supply existence of such a tuple. -/
theorem same_supplied_zero_third_exclusion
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
    SameProjectedZeroThirdExclusion t L W U V R M e g b x z y := by
  have _retained_hF := hF
  have _retained_hb := hb
  have _retained_hwidth := hwidth
  have _retained_hcolumns := hcolumns
  have _retained_hmodes := hmodes
  have _retained_hx := hx
  have _retained_hy := hy
  have _retained_hZY := hZY
  have _retained_hYX := hYX
  have _retained_hXB := hXB
  have _retained_h0 := h0
  have _retained_h1 := h1
  have _retained_h2 := h2
  have hZ := hp.2
  rcases hZ with ⟨_, _, _, _, _, _, hZ0, hZ1, _, _, _, _, _, hZcases⟩
  have hZ2 : columnSum z R 2 = 4 ∨ columnSum z R 2 = 9 ∨
      columnSum z R 2 = 6 := by
    rcases hZcases with h | h | h
    · exact Or.inl h.2.1
    · exact Or.inr (Or.inl h.2.1)
    · exact Or.inr (Or.inr h.2.1)
  obtain ⟨_ht, _w, _K, _hw, _hWZ, _hEdge, _hPrefix, _hGrow, hNine⟩ :=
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
  rcases hSelected with ⟨hY2, _hZ2, hZlow, hZback, _hz2, _hzh2⟩
  have hYparts := hp.1.2
  rcases hYparts with ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh,
    _hY0, _hY1, _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩
  have hYlow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hn | hf
    · exact hn.2.1
    · have h14 := hf.1
      omega
  intro w K v J m j k hKeep hRows hFirst hTail hZero hmj
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9,
    _hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hJK : J = K := hVPrefix.width
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hc := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMK : M = K + 1 := by omega
  have hInitial :
      Direct196Nongrowth.KFourUnitFourGenuinePrefixCore.PrefixInitial
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M) K 3 := by
    rcases hCoupled with hz0 | hz9
    · rcases hz0 with ⟨_hK6, hQ2, _hP2, _hPlow, hPback, _hw2, _hwh2,
        hQlow, _hQback2, _hQback3, _hz2, _hzh2⟩
      refine ⟨?_, ?_, hQlow, hZlow, ?_, hYlow, ?_⟩
      · simpa only [Nat.reduceSub] using hQ2
      · simpa only [hJK] using hPback
      · simpa only [hRK] using hZback
      · simpa only [hMK] using hYback
    · have hQ9 := hz9.2.1
      omega
  have hBand : ∀ i, 3 ≤ i → i < m → columnSum x V i = 9 := by
    rcases hTail with ⟨_, _, _, _, _, _, _, _, _, _, _, hAband, _⟩
    intro i hi him
    exact (hAband i hi (by omega)).1
  exact Direct196Nongrowth.KFourUnitFourGenuinePrefixCore.first_high_preceding_pair_impossible
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) K m hRows hFirst hInitial hBand

#print axioms ProjectedEarlierRowsRetained
#print axioms ProjectedDepartureAt
#print axioms SameProjectedZeroThirdExclusion
#print axioms same_supplied_zero_third_exclusion

end Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual
