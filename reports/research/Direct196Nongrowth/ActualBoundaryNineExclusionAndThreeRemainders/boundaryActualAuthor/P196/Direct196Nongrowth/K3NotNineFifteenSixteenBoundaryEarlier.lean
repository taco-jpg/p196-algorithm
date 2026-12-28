import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory
import P196.Direct196Nongrowth.FifthBoundaryPredecessors
import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Add an earlier canonical predecessor only in the
conclusion-side r=4 or r=9 branch. All original8 premises, every previous
conclusion, SAME p,L and the fifth-history a,b,V,H witnesses are retained.
The exact inverse-prefix bridge and table are imported without recomputation. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier
open Direct196Nongrowth.K3NotNineFifteenSixteenFourthProfiles
open P196.Direct196Nongrowth.ElevenFifthSamePredecessors
open Direct196Nongrowth.K3NotNineFifteenSixteenNextHigh
open Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles
open P196.Direct196Nongrowth.NongrowingFourteenNextHigh
open Direct196Nongrowth.K3NotNineFifteenSeventeenCorrelations
open P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open Direct196Nongrowth.K3NotNineFifteenElevenFuture
open Direct196Nongrowth.K3NotNineFifteenElevenFourth
open Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine
open Direct196Nongrowth.K3NotNineFifteenSeventeenOriginal24
open P196.Direct196Nongrowth.Original24SevenEightCorrelations
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory
open Direct196Nongrowth.FifthBoundaryPredecessors
open SevenColumnProjection

/-- The old fifth-history witnesses remain the witnesses of the new boundary
predecessor conclusion. The boundary restriction is conclusion-side only. -/
def ActualFifthBoundaryEarlier (t L : Nat) (p : Nat → Nat) : Prop :=
  ∃ (a b : Nat → Nat) (V H : Nat),
    Canonical (orbit 196 ((t - 6) - 2)) a V ∧
    Canonical (orbit 196 ((t - 6) - 1)) b H ∧
    FifthHistory a b V H L (columnSum p L 4) ∧
    ((columnSum p L 4 = 4 ∨ columnSum p L 4 = 9) →
      ∃ (f : Nat → Nat) (N : Nat),
        Canonical (orbit 196 ((t - 6) - 3)) f N ∧
        27 ≤ V ∧ 26 ≤ N ∧
        nextWidth (columnSum f N) N = V ∧
        (∀ i, i < V →
          nextColumns (columnSum f N) N i = columnSum a V i) ∧
        (wordPrefix (columnSum a V) 5, wordPrefix (columnSum f N) 5) ∈
          boundaryPairs ∧
        (columnSum p L 4 = 9 →
          columnSum f N 0 = 4 ∧ carry (columnSum f N) N = 0))

private theorem boundary_word_supported
    (r : Nat) (w : List Nat)
    (hWord : w ∈ [[9,16,2,0,r-2], [9,16,2,0,r+7],
      [9,16,11,0,r-2], [9,16,11,0,r+7], [9,16,11,9,r+7]])
    (hr : r = 4 ∨ r = 9) :
    w ∈ boundaryTargets := by
  rcases hr with rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hWord
    rcases hWord with h | h | h | h | h
    all_goals simp [h, boundaryTargets, boundaryRows]

theorem global_not_nine_fifteen_sixteen_boundary_earlier
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → ElevenFuture (columnSum p L) L e ell) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → ElevenFourth (columnSum p L) L) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        Q (columnSum p L) L 3 = 17 → Q (columnSum p L) L 4 ≠ 9) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 17 →
        SeventeenFourth (columnSum p L) L ∧
        ∃ q : Original24Inputs (t - 6),
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 17 →
        ∃ q : Original24Inputs (t - 6),
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4 ∧
          CorrelatedOriginal24History q ∧ SevenEightCorrelation q) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 17 →
        ∃ q : Original24Inputs (t - 6),
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4 ∧
          CorrelatedOriginal24History q ∧ SevenEightCorrelation q ∧
          SeventeenTenProfiles (columnSum p L) L ∧
          (∀ i, i < ell →
            nextColumns (Q (columnSum p L) L) L i = columnSum e ell i)) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        SixteenNextHigh (columnSum e ell) ell) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        SixteenSevenProfiles (columnSum p L) L ∧
        (∀ i, i < ell →
          nextColumns (Q (columnSum p L) L) L i = columnSum e ell i)) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        ActualFifthPredecessors t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        ActualFifthBoundaryEarlier t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
      hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
      hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch⟩ :=
    global_not_nine_fifteen_sixteen_fifth_history
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
    hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
    hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen
  obtain ⟨a, b, V, H, ha, hb, hFifth⟩ :=
    hFifthBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen
  refine ⟨a, b, V, H, ha, hb, hFifth, ?_⟩
  intro hBoundary
  rcases hFifth with
    ⟨hV, hH, hHV, hLH, hIncoming, hEWord, hAGrow, hELow, hEBack, hAWord⟩
  have hL : 29 ≤ L := hHistory.2.1
  have hVLarge : 27 ≤ V := by omega
  have hTime : 5 ≤ t - 6 := by
    have hTime0 := hCommon.1
    omega
  obtain ⟨f, N, hf⟩ := DecimalDigits.canonical_exists
    (orbit 196 ((t - 6) - 3))
    (DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - 3))
  have hClock : ((t - 6) - 3) + 1 = (t - 6) - 2 := by omega
  have hStep : step (orbit 196 ((t - 6) - 3)) =
      orbit 196 ((t - 6) - 2) := by
    rw [← hClock]
    rfl
  have haStep : Canonical (step (orbit 196 ((t - 6) - 3))) a V := by
    rw [hStep]
    exact ha
  obtain ⟨fNext, hNextCanonical, hNextColumns⟩ :=
    representation_next (orbit 196 ((t - 6) - 3)) f (columnSum f N) N
      hf (fun _ _ => rfl)
  obtain ⟨hWidth, hSameColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 ((t - 6) - 3))) fNext a
      (nextWidth (columnSum f N) N) V hNextCanonical haStep
  have hSame : ∀ i, i < V →
      nextColumns (columnSum f N) N i = columnSum a V i := by
    intro i hi
    exact (hNextColumns i (by omega)).symm.trans
      (hSameColumns i (by omega))
  have hWidthBound : V ≤ N + 1 := by
    rw [← hWidth]
    unfold nextWidth
    split <;> omega
  have hNLarge : 26 ≤ N := by omega
  have hAdm : Admissible N (columnSum f N) :=
    NormalizationBridge.canonical_admissible
      (orbit 196 ((t - 6) - 3)) f N hf
  have hPrefixSame :
      wordPrefix (nextColumns (columnSum f N) N) 5 =
        wordPrefix (columnSum a V) 5 := by
    change
      [nextColumns (columnSum f N) N 0, nextColumns (columnSum f N) N 1,
        nextColumns (columnSum f N) N 2, nextColumns (columnSum f N) N 3,
        nextColumns (columnSum f N) N 4] =
      [columnSum a V 0, columnSum a V 1, columnSum a V 2,
        columnSum a V 3, columnSum a V 4]
    rw [hSame 0 (by omega), hSame 1 (by omega), hSame 2 (by omega),
      hSame 3 (by omega), hSame 4 (by omega)]
  have hActual : wordPrefix (columnSum f N) 5 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum a V) 5) := by
    have h := SevenColumnProjection.actual_mem_prefixPredecessors
      (columnSum f N) N 5 hAdm (by decide) (by omega)
    rw [hPrefixSame] at h
    exact h
  change wordPrefix (columnSum a V) 5 ∈
    [[9,16,2,0,columnSum p L 4-2], [9,16,2,0,columnSum p L 4+7],
      [9,16,11,0,columnSum p L 4-2], [9,16,11,0,columnSum p L 4+7],
      [9,16,11,9,columnSum p L 4+7]] at hAWord
  have hTarget := boundary_word_supported (columnSum p L 4)
    (wordPrefix (columnSum a V) 5) hAWord hBoundary
  have hPair := FifthBoundaryPredecessors.predecessor_supported
    (wordPrefix (columnSum a V) 5) (wordPrefix (columnSum f N) 5)
    hTarget hActual
  refine ⟨f, N, hf, hVLarge, hNLarge, hWidth, hSame, hPair, ?_⟩
  intro hNine
  have hNineTarget : wordPrefix (columnSum a V) 5 ∈ nineTargets := by
    simpa [hNine, nineTargets] using hAWord
  have hOuter := FifthBoundaryPredecessors.nine_parent_outer_four
    (wordPrefix (columnSum a V) 5) (wordPrefix (columnSum f N) 5)
    hNineTarget hActual
  change columnSum f N 0 = 4 at hOuter
  refine ⟨hOuter, ?_⟩
  exact NormalizationBridge.outer_small_no_overflow
    (columnSum f N) N hAdm (by omega)

#print axioms global_not_nine_fifteen_sixteen_boundary_earlier
end Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier
