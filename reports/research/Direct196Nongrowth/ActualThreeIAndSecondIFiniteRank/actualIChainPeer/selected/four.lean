import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdFiveCuts
import P196.Direct196Nongrowth.FourEarlierIExclusionCertificate

/-! SOURCE_ONLY_UNCOMPILED. Retain the whole original8 ten-case result and SAME A,E,F,G,H,I witnesses. Apply the new rank-at-most3 actual-time exclusion at the SAME I time and filter the exact correlated pairs to four cases. No new original caller, inverse computation, old rank replay, or native execution. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdFourCases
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
open Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdEarlier
open P196.Direct196Nongrowth.FourEarlierEmptyRankCuts
open P196.Direct196Nongrowth.FourEarlierRankZeroExclusion
open Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdRestricted
open P196.Direct196Nongrowth.FourEarlierSecondRankCuts
open Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdFiveCuts
open P196.Direct196Nongrowth.FourEarlierIExclusionCertificate

def fourRemainingBranchPairs : List (List Nat × List Nat) :=
  rankSurvivingBranchPairs.filter (fun pq => decide
    (pq.2 ∉ P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.excludedI))

def ActualFourFinalThirdEarlierChain (t L : Nat) (p : Nat → Nat) : Prop :=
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
      (columnSum y P 0 = 13 ∧ carry (columnSum y P) P = 1 ∧ K = P + 1)) ∧
    wordPrefix (columnSum y P) 5 ≠ [2,5,17,14,15] ∧
    wordPrefix (columnSum y P) 5 ≠ [13,7,17,2,18] ∧
    wordPrefix (columnSum y P) 5 ≠ [13,16,17,11,18] ∧
    (wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈
      survivingBranchPairs ∧
    wordPrefix (columnSum y P) 5 ≠ [13,7,17,2,9] ∧
    wordPrefix (columnSum y P) 5 ≠ [13,7,17,11,18] ∧
    (wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈
      rankSurvivingBranchPairs ∧
    wordPrefix (columnSum y P) 5 ∉ P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.excludedI ∧
    (wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈
      fourRemainingBranchPairs

theorem global_not_nine_fifteen_sixteen_four_third_four_cases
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
        columnSum p L 4 = 4 → ActualFourThirdEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourRestrictedThirdEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourFiveCutThirdEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourFinalThirdEarlierChain t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, hThirdEarlierBranch, hRestrictedBranch, hFiveCutBranch⟩ :=
    global_not_nine_fifteen_sixteen_four_third_five_cuts
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, hThirdEarlierBranch, hRestrictedBranch, hFiveCutBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  obtain ⟨a, b, V, H, f, N, z, M, w, K, y, P, ha, hb, hFifth, hf, hz, hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact, hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG, hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG, hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH, hPairHI, hIPhase, hNotSmall, hNotEmpty0, hNotEmpty1, hSurvive, hNotRank0, hNotRank1, hRankSurvive⟩ :=
    hFiveCutBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  have hTime : 4 ≤ (t - 6) - 6 := by
    have hTime0 := hCommon.1
    omega
  have hNoExcluded :=
    P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.numeric_after_four_no_excluded_I
      196 ((t - 6) - 6) (by decide) hTime y P hy (by omega)
  have hFourSurvive :
      (wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈
        fourRemainingBranchPairs := by
    unfold fourRemainingBranchPairs
    apply List.mem_filter.mpr
    exact ⟨hRankSurvive, by simp [hNoExcluded]⟩
  exact ⟨a, b, V, H, f, N, z, M, w, K, y, P, ha, hb, hFifth, hf, hz, hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact, hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG, hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG, hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH, hPairHI, hIPhase, hNotSmall, hNotEmpty0, hNotEmpty1, hSurvive, hNotRank0, hNotRank1, hRankSurvive, hNoExcluded, hFourSurvive⟩

#print axioms global_not_nine_fifteen_sixteen_four_third_four_cases
end Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdFourCases
