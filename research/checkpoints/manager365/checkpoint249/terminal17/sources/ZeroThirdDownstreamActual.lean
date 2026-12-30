import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEighteenBoundaryCore
import P196.Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
import P196.Direct196Nongrowth.KFourUnitFourYHighDownstreamCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore

/-!
SAME Original29 downstream boundary refinement.
The complete source residual remains first; CoupledRows and whole final_low
come from the existing original supplier, independently of earlier witnesses.
SOURCE_ONLY_UNCOMPILED. The remaining alternatives are not claimed empty.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdDownstreamActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdEighteenBoundaryCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

def DownstreamBoundaryResidual
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  CoupledRows A B G E V U ∧
  (∀ i, i < U + 1 → row3 E (U + 1) i ≤ 9) ∧
  RetainedDepartureAt A B G E Y Z V U j k ∧
  (P j = 9 →
    (Q j = 9 ∧ m ≤ j + 2 ∧ SelectedOddCut (samePrefixCut P Q Z Y K j)) ∨
    (Q j = 18 ∧ EighteenBoundary P Q Z Y A B G E K V U m j ∧
      ∃ r, j + 2 ≤ r ∧ r < k ∧
        ReverseContinuationForm A B G E V U r k ∧
        (∀ i, 2 ≤ i → i < r → E i = 0) ∧
        (∀ i, j + 2 ≤ i → i < r →
          A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
            ReverseNineCut A B G V U i))) ∧
  (P (j - 1) = 9 ∧ P j = 9 → m = j + 1) ∧
  (∀ S : Nat → Nat,
    LowImagePorts S P K (j - 1) → LowImagePorts S P K j →
    carry S j ≠ backCarry S K (j - 1) →
    carry S (j + 1) ≠ backCarry S K j → m = j + 1) ∧
  (Q j % 2 = 1 → carry Q (j + 1) = 0 →
    backCarry Q K (j + 1) = 0 → m ≤ j + 12)

def SameRetainedZeroThirdDownstream (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      (GenuineZeroThirdSourceResidual t J K m j v
        (columnSum w K) (columnSum z R) (columnSum y M) (columnSum x V) ∧
      DownstreamBoundaryResidual
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        K V U m j k)

theorem same_supplied_zero_third_downstream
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
  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_source_residual
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hOddAll := same_supplied_zero_third_odd_departure_coverage
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hFinalAll := same_supplied_zero_third_final_low
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  obtain ⟨_wf, _Kf, _vf, _Jf, _hKeepf, _hRowsf, hC, _hRestf⟩ := hFinalAll.2
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · apply Or.inr
    have hBad : j < m := by omega
    have hResidual : GenuineZeroThirdSourceResidual t J K m j v
        (columnSum w K) (columnSum z R) (columnSum y M) (columnSum x V) := by
      rcases hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    have hCopy := hResidual
    rcases hCopy with ⟨_hBad, _ht, _u, _hu, _hstep, _hMap, _hng, _hports,
      _hNot, _hEq, _hReset, _hBandEq, hCut, _hImages, _hEarly⟩
    have hVK : V = K + 1 := by
      have hRM : R = M := hp.2.1
      have hMV : M = V := hp.1.2.1
      have hRK : R = K + 1 := by
        obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hRest⟩ := hKeep
        rcases hWPrefix with hng | hg
        · have hNoGrowth := hng.2.1
          omega
        · exact hg.1
      omega
    have hTailCopy := hTail
    rcases hTailCopy with ⟨hj, _hjU, _hRoom, _hBband, _hEband, hNine, hExit,
      _hjk, _hkU, _hHalf, _hHigh, _hAband, hIncoming, hLower, hUpper,
      hALow, hBValue, hEmit, _hExpr, hTriple, _hLowPrefix, _hGuard,
      _hNotSix, _hNotSevenOne, _hFour, _hZeroNext, _hOne, _hTwo, _hThree,
      hZeroZero, hForm⟩
    have hD : RetainedDeparture (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) V U j :=
      ⟨hIncoming, hLower, hUpper, hALow, hBValue, hEmit, hNine, hExit, hTriple⟩
    have hCases : columnSum v J j = 9 →
        (columnSum w K j = 9 ∧ m ≤ j + 2 ∧
          SelectedOddCut (samePrefixCut (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) K j)) ∨
        (columnSum w K j = 18 ∧
          EighteenBoundary (columnSum v J) (columnSum w K) (columnSum z R)
            (columnSum y M) (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) K V U m j ∧
          ∃ r, j + 2 ≤ r ∧ r < k ∧
            ReverseContinuationForm (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U r k ∧
            (∀ i, 2 ≤ i → i < r → columnSum e L i = 0) ∧
            (∀ i, j + 2 ≤ i → i < r →
              columnSum x V i = 9 ∧ columnSum b U i = 9 ∧
                columnSum g W i = 9 ∧ columnSum e L i = 0 ∧
                ReverseNineCut (columnSum x V) (columnSum b U)
                  (columnSum g W) V U i)) := by
      intro hP9
      have hImage := pre_minimum_nine_image
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) K m j hRows hFirst hBad hP9
      rcases hImage with h18 | h9
      · have hBoundary := eighteen_departure_boundary
          (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
          (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
          K V U m j hRows hFirst hC hVK hCut.prefix_certificate
          hj hBad hD hZeroZero hP9 h18.2.2
        refine Or.inr ⟨h18.2.2, hBoundary, ?_⟩
        simpa only [Nat.add_assoc] using hForm hBoundary.current_e
      · have hReflect : carry (columnSum v J) (K - j) = 1 := h9.1
        have hParity := hCut.reflected_outer
        have hOdd : columnSum w K (j - 1) % 2 = 1 := by omega
        have hKnown := hOddAll.2 w K v J m j k
          hKeep hRows hFirst hTail hZero hOdd
        exact Or.inl ⟨h9.2.2, hKnown.1, hKnown.2 hBad⟩
    have hPair : columnSum v J (j - 1) = 9 ∧ columnSum v J j = 9 →
        m = j + 1 := by
      rintro ⟨hPrevP9, hP9⟩
      have hPreviousImage := pre_minimum_nine_image
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) K m (j - 1) hRows hFirst (by omega) hPrevP9
      have hPrevQ9 : columnSum w K (j - 1) = 9 := by
        rcases hPreviousImage with h18 | h9
        · have hPrev18 := h18.2.2
          rcases hCases hP9 with hCurrent9 | hCurrent18
          · rcases hCurrent9.2.2 with h11 | h01
            · have hPrev : columnSum w K (j - 1) = 9 := by
                simpa only [samePrefixCut] using congrArg PrefixCut.previousQ h11
              omega
            · have hPrev : columnSum w K (j - 1) = 1 := by
                simpa only [samePrefixCut] using congrArg PrefixCut.previousQ h01
              omega
          · have hPrev6 := hCurrent18.2.1.previous_q
            omega
        · exact h9.2.2
      have hOdd : columnSum w K (j - 1) % 2 = 1 := by rw [hPrevQ9]; decide
      have hSelected := (hOddAll.2 w K v J m j k
        hKeep hRows hFirst hTail hZero hOdd).2 hBad
      rcases hSelected with h11 | h01
      · have hQLow : carry (columnSum w K) j = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.qLow h11
        have hQBack : carry (columnSum w K) (K - j) = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.qBack h11
        have hZLow : carry (columnSum z R) j = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.zLow h11
        have hYLow : carry (columnSum y M) j = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.yLow h11
        have hShort := hOddAll.1.1.1.2
          w K v J m j k hKeep hRows hFirst hTail hZero
          hPrevQ9 hQLow hQBack hZLow hYLow
        omega
      · have hPrev1 : columnSum w K (j - 1) = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.previousQ h01
        omega
    have hMixedPair : ∀ S : Nat → Nat,
        LowImagePorts S (columnSum v J) K (j - 1) →
        LowImagePorts S (columnSum v J) K j →
        carry S j ≠ backCarry S K (j - 1) →
        carry S (j + 1) ≠ backCarry S K j → m = j + 1 := by
      intro S hLeft hRight hMixedLeft hMixedRight
      have hIndex : j - 1 + 1 = j := by omega
      have hLeftNine := (low_image_mixed_iff S (columnSum v J) K (j - 1) hLeft).1
        (by simpa only [hIndex] using hMixedLeft)
      have hRightNine := (low_image_mixed_iff S (columnSum v J) K j hRight).1 hMixedRight
      exact hPair ⟨hLeftNine.2, hRightNine.2⟩
    refine ⟨hResidual, hC, hC.final_low.whole_low, hTail, hCases, hPair, hMixedPair, ?_⟩
    intro hOdd hLow hBack
    exact odd_zero_ports_terminal_gap
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      K V U m j hRows hFirst hC hVK hBad hOdd hLow hBack

#print axioms DownstreamBoundaryResidual
#print axioms SameRetainedZeroThirdDownstream
#print axioms same_supplied_zero_third_downstream


open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourYHighDownstreamCore

/-- The SAME earliest Y-high, original departure, and later high endpoint.
The earlier-exit arm remains present. The boundary arm keeps every
remaining Y12/Y13/Y14 allocation and the full physical seven successor. -/
def EarliestYDownstream
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ j ∧ r < m ∧ r < k ∧
    FirstYHighAfter Y (K + 1) 3 r ∧ PreHighColumn P Q Z Y A K r ∧
    (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
    (r = j → YHighDepartureCases Y A B G E V U j ∧
      (Y j = 14 → E j = 7 → j + 1 < k))

def SameRetainedZeroThirdYExitDownstream (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨ EarliestYDownstream
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      K V U m j k
theorem same_supplied_zero_third_y_exit_downstream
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
  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_downstream
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · apply Or.inr
    have hBad : j < m := by omega
    have hPrior : GenuineZeroThirdSourceResidual t J K m j v
        (columnSum w K) (columnSum z R) (columnSum y M) (columnSum x V) ∧
        DownstreamBoundaryResidual
          (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
          (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
          K V U m j k := by
      rcases hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    have hC := hPrior.2.1
    have hKeepCopy := hKeep
    rcases hKeepCopy with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, hZ9, _hKeepRest⟩
    have hRK : R = K + 1 := by
      rcases hWPrefix with hng | hg
      · have hc := hng.2.1
        omega
      · exact hg.1
    have hRM : R = M := hp.2.1
    have hMV : M = V := hp.1.2.1
    have hMK : M = K + 1 := by omega
    have hVK : V = K + 1 := by omega
    have hZPorts := hp.2
    rcases hZPorts with ⟨_hRM, _hZng, _hy0, _hyLast, _hy1, _hyHigh,
      _hZ0, _hZ1, _hZlo1, _hZlo2, _hZb1, _hZb2, _hExcluded, hZcases⟩
    have hY2 : columnSum y M 2 = 9 := by
      rcases hZcases with h4 | h9 | h6
      · have hc := h4.2.1
        omega
      · exact h9.1
      · have hc := h6.2.1
        omega
    have hYPorts := hp.1.2
    rcases hYPorts with ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh,
      _hY0, _hY1, _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩
    have hYlow : carry (columnSum y M) 3 = 0 := by
      rcases hYcases with hn | hf
      · exact hn.2.1
      · have h14 := hf.1
        omega
    have hYback3 : backCarry (columnSum y M) (K + 1) 3 = 1 := by
      simpa only [backCarry, hMK] using hYback
    have hTailCopy := hTail
    rcases hTailCopy with ⟨hj, _hjU, _hRoom, _hBband, _hEband, hNine, hExit,
      hjk, _hkU, _hHalf, hHigh, hAband, hIncoming, hLower, hUpper,
      hALow, hBValue, hEmit, _hExpr, hTriple, _hLowPrefix, _hGuard,
      hNotSix, _hTailRest⟩
    have hD : RetainedDeparture (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) V U j :=
      ⟨hIncoming, hLower, hUpper, hALow, hBValue, hEmit, hNine, hExit, hTriple⟩
    have hmK := hFirst.valid
    have hmHalf := hFirst.half
    have hmStart := hFirst.start
    obtain ⟨r, hFirstY⟩ := first_y_high_exists (columnSum y M) (K + 1) 3
      hRows.y_admissible (by omega) hYlow hYback3
    have hrj := first_y_exit_le_departure
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) K j r hRows hj (by omega) hFirstY hUpper
    have hrm : r < m := by omega
    have hrk : r < k := by omega
    have hCol := pre_high_column
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) K m r hRows hFirst hFirstY.start hrm
    have hBalance := first_exit_YA_balance
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) K 3 r hRows hFirstY
    have hInner := hFirstY.inner_back
    refine ⟨r, hFirstY.start, hrj, hrm, hrk, hFirstY, hCol, ?_, ?_⟩
    · intro hr
      have hNineA := (hAband r hFirstY.start hr).1
      omega
    · intro heq
      have hAt := hFirstY.cuts r hFirstY.start (by omega)
      have hYLowJ : carry (columnSum y M) j = 0 := by
        simpa only [heq] using hAt.1
      have hYBackJ : backCarry (columnSum y M) V j = 1 := by
        simpa only [heq, hVK] using hAt.2
      have hLargeJ : 10 ≤ columnSum y M j := by
        simpa only [heq] using hFirstY.large
      have hYV : Admissible V (columnSum y M) := by
        simpa only [hVK] using hRows.y_admissible
      have hYngV : carry (columnSum y M) V = 0 := by
        simpa only [hVK] using hRows.y_nongrowth
      have hYAV : ∀ n, n < V →
          nextColumns (columnSum y M) V n = columnSum x V n := by
        intro n hn
        simpa only [hVK] using hRows.ya_columns n (by omega)
      have hRoom : j + 1 < V := by omega
      have hCases := first_y_high_departure_downstream
        (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
        (columnSum e L) V U j hYV hYngV hYAV hC hD hRoom
        hYLowJ hYBackJ hLargeJ hNotSix
      refine ⟨hCases, ?_⟩
      intro hY14 hE7
      have hNext := fourteen_seven_next
        (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
        (columnSum e L) V U j hYV hYngV hYAV hC hD hRoom
        hYLowJ hYBackJ hY14 hE7
      have hNextE := hNext.output_next
      by_cases hEqK : k = j + 1
      · rw [hEqK] at hHigh
        omega
      · omega

#print axioms EarliestYDownstream
#print axioms SameRetainedZeroThirdYExitDownstream
#print axioms same_supplied_zero_third_y_exit_downstream

/-- The same earliest Y-high witness, with the full old alternatives
and an arbitrary-length terminal-carry continuation in its Y14/E7 arm. -/
def EarliestYSevenContinuation
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ j ∧ r < m ∧ r < k ∧
    FirstYHighAfter Y (K + 1) 3 r ∧ PreHighColumn P Q Z Y A K r ∧
    (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
    (r = j → YHighDepartureCases Y A B G E V U j ∧
      (Y j = 14 → E j = 7 → j + 1 < k) ∧
      (Y j = 14 → E j = 7 → SevenRunToHigh E (U + 1) j k))

def SameRetainedZeroThirdSevenContinuation (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨ EarliestYSevenContinuation
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      K V U m j k
theorem same_supplied_zero_third_seven_continuation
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
  (  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_y_exit_downstream
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · apply Or.inr
    have hPrior : GenuineZeroThirdSourceResidual t J K m j v
        (columnSum w K) (columnSum z R) (columnSum y M) (columnSum x V) ∧
        DownstreamBoundaryResidual
          (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
          (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
          K V U m j k := by
      rcases hOld.1.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    have hC := hPrior.2.1
    have hExit : EarliestYDownstream
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        K V U m j k := by
      rcases hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    rcases hExit with ⟨r, hr3, hrj, hrm, hrk, hFirstY, hCol, hEarlier, hBoundary⟩
    refine ⟨r, hr3, hrj, hrm, hrk, hFirstY, hCol, hEarlier, ?_⟩
    intro heq
    have hAt := hBoundary heq
    refine ⟨hAt.1, hAt.2, ?_⟩
    intro hY14 hE7
    have hNext : columnSum e L (j + 1) = 7 := by
      have hCases := hAt.1
      rcases hCases with h4 | h5 | h6 | h7 | h8
      · have hy12 := h4.1
        omega
      · have hy12 := h5.1
        omega
      · have hy13 := h6.1
        omega
      · have hy13 := h7.1
        omega
      · rcases h8.2.2.2 with hSeven | hEight
        · exact hSeven.2.output_next
        · omega
    have hTailCopy := hTail
    rcases hTailCopy with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, _hNine, _hExit,
      hjk, _hkU, hHalf, hHigh, _hAband, _hIncoming, _hLower, _hUpper,
      _hALow, _hBValue, _hEmit, _hExpr, hTriple, _hRest⟩
    exact seven_run_to_high (columnSum e L) (U + 1) j k hC.final_low
      hTriple hE7 hNext hjk hHalf hHigh

#print axioms EarliestYSevenContinuation
#print axioms SameRetainedZeroThirdSevenContinuation
#print axioms same_supplied_zero_third_seven_continuation

def EarliestYWithoutEighteen
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ j ∧ r < m ∧ r < k ∧
    FirstYHighAfter Y (K + 1) 3 r ∧ PreHighColumn P Q Z Y A K r ∧
    (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
    (r = j → YHighDepartureCases Y A B G E V U j ∧
      (Y j = 14 → E j = 7 → j + 1 < k) ∧
      (Y j = 14 → E j = 7 → SevenRunWithoutEighteen E (U + 1) j k))

def SameRetainedZeroThirdEighteenExclusion (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨ EarliestYWithoutEighteen
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      K V U m j k
theorem same_supplied_zero_third_eighteen_exclusion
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
  (  (  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdEighteenExclusion t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_seven_continuation
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · apply Or.inr
    have hPrior : GenuineZeroThirdSourceResidual t J K m j v
        (columnSum w K) (columnSum z R) (columnSum y M) (columnSum x V) ∧
        DownstreamBoundaryResidual
          (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
          (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
          K V U m j k := by
      rcases hOld.1.1.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    have hC := hPrior.2.1
    have hExit : EarliestYSevenContinuation
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        K V U m j k := by
      rcases hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    rcases hExit with ⟨r, hr3, hrj, hrm, hrk, hFirstY, hCol, hEarlier, hBoundary⟩
    refine ⟨r, hr3, hrj, hrm, hrk, hFirstY, hCol, hEarlier, ?_⟩
    intro heq
    have hAt := hBoundary heq
    refine ⟨hAt.1, hAt.2.1, ?_⟩
    intro hY14 hE7
    have hRun := hAt.2.2 hY14 hE7
    have hG16 : columnSum g W j = 16 := by
      have hCases := hAt.1
      rcases hCases with h4 | h5 | h6 | h7 | h8
      · have hy12 := h4.1
        omega
      · have hy12 := h5.1
        omega
      · have hy13 := h6.1
        omega
      · have hy13 := h7.1
        omega
      · rcases h8.2.2.2 with hSeven | hEight
        · exact hSeven.2.middle_current
        · omega
    exact seven_run_without_eighteen (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U j k hC hTail.1 hE7 hG16 hRun

#print axioms EarliestYWithoutEighteen
#print axioms SameRetainedZeroThirdEighteenExclusion
#print axioms same_supplied_zero_third_eighteen_exclusion


def EarliestYSeventeenPorts
    (P Q Z Y A B G E : Nat → Nat) (K V U m j k : Nat) : Prop :=
  ∃ r, 3 ≤ r ∧ r ≤ j ∧ r < m ∧ r < k ∧
    FirstYHighAfter Y (K + 1) 3 r ∧ PreHighColumn P Q Z Y A K r ∧
    (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
    (r = j → YHighDepartureCases Y A B G E V U j ∧
      (Y j = 14 → E j = 7 → j + 1 < k) ∧
      (Y j = 14 → E j = 7 → SevenRunWithSeventeenPorts B G E U j k))

def SameRetainedZeroThirdSeventeenPorts (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨ EarliestYSeventeenPorts
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      K V U m j k

theorem same_supplied_zero_third_seventeen_ports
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
  (
  (  (  (  (
    (((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdYExitDownstream t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSevenContinuation t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdEighteenExclusion t L W U V R M e g b x z y
  ) ∧ SameRetainedZeroThirdSeventeenPorts t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_eighteen_exclusion
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · apply Or.inr
    have hPrior : GenuineZeroThirdSourceResidual t J K m j v
        (columnSum w K) (columnSum z R) (columnSum y M) (columnSum x V) ∧
        DownstreamBoundaryResidual
          (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
          (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
          K V U m j k := by
      rcases hOld.1.1.1.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    have hC := hPrior.2.1
    have hExit : EarliestYWithoutEighteen
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
        K V U m j k := by
      rcases hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero with h | h
      · exact False.elim (hOrder h)
      · exact h
    rcases hExit with ⟨r, hr3, hrj, hrm, hrk, hFirstY, hCol, hEarlier, hBoundary⟩
    refine ⟨r, hr3, hrj, hrm, hrk, hFirstY, hCol, hEarlier, ?_⟩
    intro heq
    have hAt := hBoundary heq
    refine ⟨hAt.1, hAt.2.1, ?_⟩
    intro hY14 hE7
    have hRun := hAt.2.2 hY14 hE7
    have hPorts : FourteenSevenNext (columnSum y M) (columnSum x V)
        (columnSum b U) (columnSum g W) (columnSum e L) V U j := by
      have hCases := hAt.1
      rcases hCases with h4 | h5 | h6 | h7 | h8
      · have hy12 := h4.1
        omega
      · have hy12 := h5.1
        omega
      · have hy13 := h6.1
        omega
      · have hy13 := h7.1
        omega
      · rcases h8.2.2.2 with hSeven | hEight
        · exact hSeven.2
        · omega
    exact seven_run_with_seventeen_ports (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
      V U j k hC hTail.1 hE7 hPorts hRun

#print axioms EarliestYSeventeenPorts
#print axioms SameRetainedZeroThirdSeventeenPorts
#print axioms same_supplied_zero_third_seventeen_ports

end Direct196Nongrowth.KFourUnitFourZeroThirdDownstreamActual
