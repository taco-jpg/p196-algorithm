import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFourDoubleEarlier
import P196.Direct196Nongrowth.FourEarlierBranchPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Retain the whole original8 result and SAME A,E,F,G,H witnesses. Attach actual I at (t-6)-6 through canonical successor agreement and the exact conditional three-row branch table. Both outer2 nongrowth and outer13 growth phases remain correlated with their widths. No inverse computation or native execution. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdEarlier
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
open Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier
open P196.Direct196Nongrowth.BoundaryNineRankReuse
open Direct196Nongrowth.K3NotNineFifteenSixteenFifthNotNine
open P196.Direct196Nongrowth.BoundaryFourRankReuse
open Direct196Nongrowth.K3NotNineFifteenSixteenFourGrowing
open Direct196Nongrowth.FourGrowingPredecessors
open Direct196Nongrowth.K3NotNineFifteenSixteenFourEarlier
open Direct196Nongrowth.FourEarlierPredecessors
open Direct196Nongrowth.K3NotNineFifteenSixteenFourDoubleEarlier
open Direct196Nongrowth.FourEarlierBranchPredecessors

def ActualFourThirdEarlierChain (t L : Nat) (p : Nat → Nat) : Prop :=
  ∃ (a b : Nat → Nat) (V H : Nat) (f : Nat → Nat) (N : Nat)
      (z : Nat → Nat) (M : Nat) (w : Nat → Nat) (K : Nat) (y : Nat → Nat) (P : Nat),
    Canonical (orbit 196 ((t - 6) - 2)) a V ∧
    Canonical (orbit 196 ((t - 6) - 1)) b H ∧
    FifthHistory a b V H L (columnSum p L 4) ∧
    Canonical (orbit 196 ((t - 6) - 3)) f N ∧
    Canonical (orbit 196 ((t - 6) - 4)) z M ∧
    27 ≤ V ∧ 26 ≤ N ∧ 26 ≤ M ∧
    nextWidth (columnSum f N) N = V ∧
    (∀ i, i < V →
      nextColumns (columnSum f N) N i = columnSum a V i) ∧
    (wordPrefix (columnSum a V) 5, wordPrefix (columnSum f N) 5) ∈
      boundaryPairs ∧
    wordPrefix (columnSum a V) 5 = [9,16,11,9,11] ∧
    wordPrefix (columnSum f N) 5 ∈
      [[18,7,4,5,6], [18,16,13,5,6], [18,16,13,5,15]] ∧
    columnSum f N 0 = 18 ∧ carry (columnSum f N) N = 1 ∧ V = N + 1 ∧
    nextWidth (columnSum z M) M = N ∧
    (∀ i, i < N →
      nextColumns (columnSum z M) M i = columnSum f N i) ∧
    (wordPrefix (columnSum f N) 5, wordPrefix (columnSum z M) 5) ∈
      growingPairs ∧
    columnSum z M 0 = 9 ∧ carry (columnSum z M) M = 0 ∧ M = N ∧
    Canonical (orbit 196 ((t - 6) - 5)) w K ∧
    26 ≤ K ∧ nextWidth (columnSum w K) K = M ∧
    (∀ i, i < M →
      nextColumns (columnSum w K) K i = columnSum z M i) ∧
    (wordPrefix (columnSum z M) 5, wordPrefix (columnSum w K) 5) ∈
      earlierPairs ∧
    columnSum w K 0 = 4 ∧ carry (columnSum w K) K = 0 ∧ K = M ∧
    Canonical (orbit 196 ((t - 6) - 6)) y P ∧
    25 ≤ P ∧ nextWidth (columnSum y P) P = K ∧
    (∀ i, i < K →
      nextColumns (columnSum y P) P i = columnSum w K i) ∧
    (wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈
      branchPairs ∧
    ((columnSum y P 0 = 2 ∧ carry (columnSum y P) P = 0 ∧ P = K) ∨
      (columnSum y P 0 = 13 ∧ carry (columnSum y P) P = 1 ∧ K = P + 1))

private theorem branch_target_supported (p q : List Nat)
    (h : (p, q) ∈ earlierPairs) : q ∈ branchTargets := by
  have hChecked : earlierPairs.all
      (fun pq => decide (pq.2 ∈ branchTargets)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hChecked) (p, q) h)

theorem global_not_nine_fifteen_sixteen_four_third_earlier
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
        ActualFifthBoundaryEarlier t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 ≠ 9) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourGrowingEarlier t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourDoubleEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourThirdEarlierChain t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
      hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
      hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch,
      hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch⟩ :=
    global_not_nine_fifteen_sixteen_four_double_earlier
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
    hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
    hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch,
    hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  obtain ⟨a, b, V, H, f, N, z, M, w, K, ha, hb, hFifth, hf, hz,
      hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact,
      hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG,
      hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG,
      hPairGH, hHOuter, hHZero, hKWidth⟩ :=
    hDoubleEarlierBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  have hTime : 6 ≤ t - 6 := by
    have hTime0 := hCommon.1
    omega
  obtain ⟨y, P, hy⟩ := DecimalDigits.canonical_exists
    (orbit 196 ((t - 6) - 6))
    (DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - 6))
  have hClock : ((t - 6) - 6) + 1 = (t - 6) - 5 := by omega
  have hStep : step (orbit 196 ((t - 6) - 6)) =
      orbit 196 ((t - 6) - 5) := by
    rw [← hClock]
    rfl
  have hwStep : Canonical (step (orbit 196 ((t - 6) - 6))) w K := by
    rw [hStep]
    exact hw
  obtain ⟨yNext, hNextCanonical, hNextColumns⟩ :=
    representation_next (orbit 196 ((t - 6) - 6)) y (columnSum y P) P
      hy (fun _ _ => rfl)
  obtain ⟨hWidthI, hSameColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 ((t - 6) - 6))) yNext w
      (nextWidth (columnSum y P) P) K hNextCanonical hwStep
  have hIToH : ∀ i, i < K →
      nextColumns (columnSum y P) P i = columnSum w K i := by
    intro i hi
    exact (hNextColumns i (by omega)).symm.trans
      (hSameColumns i (by omega))
  have hWidthBound : K ≤ P + 1 := by
    rw [← hWidthI]
    unfold nextWidth
    split <;> omega
  have hPLarge : 25 ≤ P := by omega
  have hAdmI : Admissible P (columnSum y P) :=
    NormalizationBridge.canonical_admissible
      (orbit 196 ((t - 6) - 6)) y P hy
  have hPrefixSame :
      wordPrefix (nextColumns (columnSum y P) P) 5 =
        wordPrefix (columnSum w K) 5 := by
    change
      [nextColumns (columnSum y P) P 0, nextColumns (columnSum y P) P 1,
        nextColumns (columnSum y P) P 2, nextColumns (columnSum y P) P 3,
        nextColumns (columnSum y P) P 4] =
      [columnSum w K 0, columnSum w K 1, columnSum w K 2,
        columnSum w K 3, columnSum w K 4]
    rw [hIToH 0 (by omega), hIToH 1 (by omega), hIToH 2 (by omega),
      hIToH 3 (by omega), hIToH 4 (by omega)]
  have hActual : wordPrefix (columnSum y P) 5 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum w K) 5) := by
    have h := SevenColumnProjection.actual_mem_prefixPredecessors
      (columnSum y P) P 5 hAdmI (by decide) (by omega)
    rw [hPrefixSame] at h
    exact h
  have hHTarget := branch_target_supported
    (wordPrefix (columnSum z M) 5) (wordPrefix (columnSum w K) 5) hPairGH
  have hPairHI := FourEarlierBranchPredecessors.predecessor_supported
    (wordPrefix (columnSum w K) 5) (wordPrefix (columnSum y P) 5)
    hHTarget hActual
  have hIOuter := FourEarlierBranchPredecessors.parent_outer_two_or_thirteen
    (wordPrefix (columnSum w K) 5) (wordPrefix (columnSum y P) 5)
    hHTarget hActual
  change columnSum y P 0 = 2 ∨ columnSum y P 0 = 13 at hIOuter
  have hIPhase :
      (columnSum y P 0 = 2 ∧ carry (columnSum y P) P = 0 ∧ P = K) ∨
      (columnSum y P 0 = 13 ∧ carry (columnSum y P) P = 1 ∧ K = P + 1) := by
    rcases hIOuter with hTwo | hThirteen
    · have hZero : carry (columnSum y P) P = 0 :=
        NormalizationBridge.outer_small_no_overflow
          (columnSum y P) P hAdmI (by omega)
      have hEq : P = K := by
        simpa [nextWidth, hZero] using hWidthI
      exact Or.inl ⟨hTwo, hZero, hEq⟩
    · have hOne : carry (columnSum y P) P = 1 :=
        OverflowNormalizationNine.outer_large_overflow
          (columnSum y P) P hAdmI (by omega)
      have hEq : K = P + 1 := by
        have hEq' : P + 1 = K := by
          simpa [nextWidth, hOne] using hWidthI
        exact hEq'.symm
      exact Or.inr ⟨hThirteen, hOne, hEq⟩
  exact ⟨a, b, V, H, f, N, z, M, w, K, y, P, ha, hb, hFifth, hf, hz,
    hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact,
    hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG,
    hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG,
    hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH,
    hPairHI, hIPhase⟩

#print axioms global_not_nine_fifteen_sixteen_four_third_earlier
end Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdEarlier
