import P196.Direct196Nongrowth.KFourUnitFourEarlierImageActual
import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore

/-!
The exact old original29 result is retained as the first projection.
The one already-supplied t-10/t-9 tuple and the same departure j/k are
used below. The nine branch forces an earlier high at3 before k; the
zero branch retains its actual high at an index at least4, without
asserting any ordering relative to j or k.
SOURCE_ONLY_UNCOMPILED. The whole actual object context remains unbound.
-/
namespace Direct196Nongrowth.KFourUnitFourEarlierHighActual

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

set_option autoImplicit false
set_option Elab.async false

/-- The entire already-supplied witness tail, literally preserved. -/
def EarlierRowsRetained (t R : Nat) (z w : Nat → Nat) (K : Nat)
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
def RetainedDepartureAt (A B G E Y Z : Nat → Nat) (V U j k : Nat) : Prop :=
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

def EarlierHighAlternatives (P Q Z : Nat → Nat) (K j k : Nat) : Prop :=
  (Q 2 = 0 ∧ P 3 ≤ 9 ∧ 9 ≤ K ∧
    ∃ i, 4 ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ P i) ∨
  (Q 2 = 9 ∧ 16 ≤ P 3 ∧ P 3 ≤ 17 ∧ carry P 4 = 1 ∧
    13 ≤ Q 3 ∧ Q 3 ≤ 15 ∧ 4 ≤ Z 3 ∧ Z 3 ≤ 6 ∧
    (P 3 = 16 → carry P (K - 4) = 1) ∧
    3 ≠ K - 4 ∧ 8 ≤ K ∧ 3 ≤ j ∧ 3 < k)

def OriginalEarlierHigh (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k))

theorem same_supplied_earlier_high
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
    (((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y := by
  have hOld := same_supplied_earlier_image
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  obtain ⟨w, K, v, J, hSaved⟩ := hOld.2.actual_earlier
  rcases hSaved with ⟨hw, hWZ, hWMap, hWPrefix, hWg, hZ9, hv, hVW,
    hVMap, hVPrefix, hCoupled, hHigh, hNotW, hNotV⟩
  have hKeep : EarlierRowsRetained t R z w K v J :=
    ⟨hw, hWZ, hWMap, hWPrefix, hWg, hZ9, hv, hVW,
      hVMap, hVPrefix, hCoupled, hHigh, hNotW, hNotV⟩
  have hJK : J = K := hVPrefix.width
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hc := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hMK : M = K + 1 := by omega
  have hVK : V = K + 1 := by omega
  have hZYmap := canonical_step_digits
    (orbit 196 (t - 8)) (orbit 196 (t - 7)) R M z y hz hy hZY
  have hYAmap := canonical_step_digits
    (orbit 196 (t - 7)) (orbit 196 (t - 6)) M V y x hy hx hYX
  have hYng : carry (columnSum y M) M = 0 := hp.1.2.2.1
  have hZng : carry (columnSum z R) R = 0 := hp.2.2.1
  have hRows : FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K := {
    p_admissible := by
      simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hv
    w_admissible := NormalizationBridge.canonical_admissible _ _ _ hw
    z_admissible := by
      simpa only [hRK] using NormalizationBridge.canonical_admissible _ _ _ hz
    y_admissible := by
      simpa only [hMK] using NormalizationBridge.canonical_admissible _ _ _ hy
    a_admissible := by
      simpa only [hVK] using NormalizationBridge.canonical_admissible _ _ _ hx
    p_nongrowth := by simpa only [hJK] using hVPrefix.nongrowth
    w_growth := hWg
    z_nongrowth := by simpa only [hRK] using hZng
    y_nongrowth := by simpa only [hMK] using hYng
    pw_columns := by
      intro i hi
      have h := hVMap.columns i hi
      simpa only [hJK] using h
    wz_columns := by
      intro i hi
      have h := hWMap.columns i (by omega)
      exact h
    zy_columns := by
      intro i hi
      have h := hZYmap.columns i (by omega)
      simpa only [hRK] using h
    ya_columns := by
      intro i hi
      have h := hYAmap.columns i (by omega)
      simpa only [hMK] using h
  }
  have hSelected := hOld.1.2.selected_old_third
  rcases hSelected with ⟨hY2, _hZ2, hZlow, hZback, _hz2, _hzh2⟩
  have hYparts := hp.1.2
  rcases hYparts with ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh,
    _hY0, _hY1, _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩
  have hYlow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hn | hf
    · exact hn.2.1
    · have h14 := hf.1
      omega
  have hAback : carry (columnSum x V) (V - 3) = 0 := by
    rcases hp.1.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  have hCases :
      (columnSum w K 2 = 0 ∧ columnSum v J 3 ≤ 9 ∧ 9 ≤ K ∧
        ∃ i, 4 ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ columnSum v J i) ∨
      (columnSum w K 2 = 9 ∧ 16 ≤ columnSum v J 3 ∧ columnSum v J 3 ≤ 17 ∧
        carry (columnSum v J) 4 = 1 ∧
        13 ≤ columnSum w K 3 ∧ columnSum w K 3 ≤ 15 ∧
        4 ≤ columnSum z R 3 ∧ columnSum z R 3 ≤ 6 ∧
        (columnSum v J 3 = 16 → carry (columnSum v J) (K - 4) = 1) ∧
        3 ≠ K - 4 ∧ 8 ≤ K) := by
    rcases hCoupled with hz0 | hz9
    · rcases hz0 with ⟨hK6, hQ2, _hP2, _hPlow, hPback, _hw2, _hwh2,
        _hQlow, _hQback2, _hQback3, _hz2, _hzh2⟩
      have hPb : carry (columnSum v J) (K - 3) = 0 := by
        simpa only [hJK] using hPback
      have hHighK : ∃ i, 3 ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ columnSum v J i := by
        simpa only [hJK] using hHigh
      have hLater := high_after_zero_cut (columnSum v J) K 3
        hRows.p_admissible (by omega) hPb hHighK
      have hCell := (folded_carry_transition (columnSum v J) K 3 (by omega)
        hRows.p_admissible.2.2.2.1).2
      rw [hPb] at hCell
      have hLow : columnSum v J 3 ≤ 9 := by omega
      have hK9 : 9 ≤ K := by
        obtain ⟨i, hi4, _hi, hleft, _hlarge⟩ := hLater
        omega
      exact Or.inl ⟨hQ2, hLow, hK9, hLater⟩
    · rcases hz9 with ⟨hK7, hQ2, _hP2, hPlow, hPback, _hw2, _hwh2,
        hQlow, _hQback2, hQback3, _hz2, _hzh2⟩
      have hPb : carry (columnSum v J) (K - 3) = 1 := by
        simpa only [hJK] using hPback
      have hZb : carry (columnSum z R) (K + 1 - 3) = 0 := by
        simpa only [hRK] using hZback
      have hYb : carry (columnSum y M) (K + 1 - 3) = 1 := by
        simpa only [hMK] using hYback
      have hAb : carry (columnSum x V) (K + 1 - 3) = 0 := by
        simpa only [hVK] using hAback
      have hWindow := nine_cut_forces_high
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) K 3 hRows (by decide) (by omega) hPlow hPb
        (by simpa only [Nat.reduceSub] using hQ2) hQlow hQback3
        hZlow hZb hYlow hYb hAb
      rcases hWindow with ⟨hP16, hP17, hPnext, hQ13, hQ15, hZ4, hZ6, hPbit, hCentre⟩
      have hix : K - 1 - 3 = K - 4 := by omega
      have hBit : columnSum v J 3 = 16 → carry (columnSum v J) (K - 4) = 1 := by
        simpa only [hix] using hPbit
      have hNotCentre : 3 ≠ K - 4 := by simpa only [hix] using hCentre
      have hK8 : 8 ≤ K := by omega
      exact Or.inr ⟨hQ2, hP16, hP17, hPnext, hQ13, hQ15, hZ4, hZ6,
        hBit, hNotCentre, hK8⟩
  have hP0 : columnSum v J 0 = 6 := hVPrefix.outer
  have hP1 : columnSum v J 1 = 9 := hVPrefix.second
  have hP2 : columnSum v J 2 ≤ 9 := by
    rcases hVPrefix.third with hz | hn
    · have h := hz.2.1
      omega
    · have h := hn.2.1
      omega
  have hFront : ∀ r, r < 3 → columnSum v J r ≤ 9 := by
    intro r hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · omega
    · omega
    · exact hP2
  have hHighK : ∃ i, 3 ≤ i ∧ i < K ∧ 2 * i < K ∧ 10 ≤ columnSum v J i := by
    simpa only [hJK] using hHigh
  obtain ⟨m, hFirst⟩ := first_high_emission (columnSum v J) K 3
    hRows.p_admissible hRows.p_nongrowth hFront hHighK
  have hOutputs : ∀ r, r < K → output (columnSum v J) r = w r := by
    rcases hVMap.digits with ⟨_hc, _hKJ, hout⟩ | ⟨hc, _hKJ, _hout⟩
    · intro r hr
      exact hout r (by omega)
    · have hng := hVPrefix.nongrowth
      omega
  have hLowDigit : w m = columnSum v J m - 10 :=
    (hOutputs m hFirst.valid).symm.trans hFirst.low_digit
  have hHighDigit : w (K - 1 - m) =
      columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) :=
    (hOutputs (K - 1 - m) (by have hm := hFirst.valid; omega)).symm.trans hFirst.high_digit
  have hPair : columnSum w K m = 2 * (columnSum v J m - 10) +
      carry (columnSum v J) (K - 1 - m) :=
    (hRows.pw_columns m hFirst.valid).symm.trans hFirst.pair
  have hm0 : 0 < m := by
    have hm3 := hFirst.start
    omega
  have hPrevious :
      (columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
        columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
      (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
        columnSum w K (m - 1) = 9) := by
    have h := hFirst.previous hm0
    have hmap := hRows.pw_columns (m - 1) (by have hm := hFirst.valid; omega)
    rw [hmap] at h
    exact h
  have hGrowing :
      columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m) := by
    have h := next_column_overflow_interior (columnSum w K) K m hm0 hFirst.valid
      hRows.w_admissible.2.2.2.1 hRows.w_growth
    have hmap := hRows.wz_columns m (by have hm := hFirst.valid; omega)
    rw [hmap, hPair] at h
    exact h
  have hZeroPosition : columnSum w K 2 = 0 → 4 ≤ m := by
    intro hQzero
    rcases hCases with hz | hn
    · have hLow := hz.2.1
      have hm3 := hFirst.start
      have hLarge := hFirst.large
      by_cases hm : m = 3
      · rw [hm] at hLarge
        omega
      · omega
    · have hQnine := hn.1
      omega
  have hNinePosition : columnSum w K 2 = 9 → m = 3 := by
    intro hQnine
    rcases hCases with hz | hn
    · have hQzero := hz.1
      omega
    · have hHigh3 := hn.2.1
      have hm3 := hFirst.start
      by_cases h3m : 3 < m
      · have hLow3 := hFirst.before 3 h3m
        omega
      · omega
  refine ⟨hOld, w, K, v, J, hKeep, hRows, m, hFirst,
    hLowDigit, hHighDigit, hPair, hPrevious, hGrowing, hZeroPosition, hNinePosition, ?_⟩
  intro he
  obtain ⟨_hInit, _hBalance, j, k, hTail⟩ := hOld.1.1 he
  have hj : 3 ≤ j := hTail.1
  have hjk : j + 1 ≤ k := hTail.2.2.2.2.2.2.2.1
  refine ⟨j, k, hTail, ?_, ?_⟩
  · rcases hCases with hz | hn
    · exact Or.inl hz
    · rcases hn with ⟨hQ2, hP16, hP17, hPnext, hQ13, hQ15, hZ4, hZ6,
        hBit, hNotCentre, hK8⟩
      exact Or.inr ⟨hQ2, hP16, hP17, hPnext, hQ13, hQ15, hZ4, hZ6,
        hBit, hNotCentre, hK8, hj, by omega⟩
  · intro hQnine
    have hm := hNinePosition hQnine
    exact ⟨by omega, by omega⟩

#print axioms same_supplied_earlier_high

end Direct196Nongrowth.KFourUnitFourEarlierHighActual
