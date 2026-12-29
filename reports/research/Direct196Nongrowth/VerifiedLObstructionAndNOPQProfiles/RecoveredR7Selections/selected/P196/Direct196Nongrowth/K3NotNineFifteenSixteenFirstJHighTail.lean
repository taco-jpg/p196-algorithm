import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFirstJSixTargets
import P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate

/-! SOURCE_ONLY_UNCOMPILED. Retain the whole original8 first-J six-target result, SAME fourteen witnesses and all fifty-nine prior fields. Apply the new six-column low-tail certificate to the SAME actual J at (t-6)-7 with age derived internally. In the first I/J arm retain exactly J5 in [7,8,9], with correlated six-prefix and all prior free carry phases. No whole-arm exclusion, new inverse, rank proof replay, or native execution. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFirstJHighTail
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
open Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdFourCases
open Direct196Nongrowth.FourEarlierFifteenPredecessors
open Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthEarlier
open P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate
open Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthThreeCases
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJSixTargets

def highFirstJTargets : List (List Nat) :=
  [[6,13,13,10,14,7], [6,13,13,10,14,8], [6,13,13,10,14,9]]

def ActualFirstJHighTailChain (t L : Nat) (p : Nat → Nat) : Prop :=
  ∃ (a b : Nat → Nat) (V H : Nat) (f : Nat → Nat) (N : Nat)
      (z : Nat → Nat) (M : Nat) (w : Nat → Nat) (K : Nat) (y : Nat → Nat) (P : Nat)
      (x : Nat → Nat) (B : Nat),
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
      fourRemainingBranchPairs ∧
    Canonical (orbit 196 ((t - 6) - 7)) x B ∧
    25 ≤ B ∧ nextWidth (columnSum x B) B = P ∧
    (∀ i, i < P →
      nextColumns (columnSum x B) B i = columnSum y P i) ∧
    (wordPrefix (columnSum y P) 5, wordPrefix (columnSum x B) 5) ∈
      fifteenPairs ∧
    (wordPrefix (columnSum y P) 5, wordPrefix (columnSum x B) 5) ∈
      fourFourthPairs ∧
    (columnSum x B 0 = 1 ∨ columnSum x B 0 = 6) ∧
    carry (columnSum x B) B = 0 ∧ B = P ∧
    FourFourthCarryProfile (columnSum x B) B (columnSum y P) ∧
    wordPrefix (columnSum y P) 5 ≠ [13,7,8,11,18] ∧
    (wordPrefix (columnSum y P) 5, wordPrefix (columnSum x B) 5) ∈
      threeFourthPairs ∧
    ThreeFourthCarryProfile (columnSum x B) B (columnSum y P) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      wordPrefix (columnSum x B) 6 ∈ FirstJSixColumnFastPredecessors.frontierTargets) ∧
    wordPrefix (columnSum x B) 6 ∉ FirstJSixColumnLowTailCertificate.excludedJ ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      wordPrefix (columnSum x B) 6 ∈ highFirstJTargets ∧
      columnSum x B 5 ∈ [7,8,9])

private theorem first_high_target (w : List Nat)
    (hTarget : w ∈ FirstJSixColumnFastPredecessors.frontierTargets)
    (hNot : w ∉ FirstJSixColumnLowTailCertificate.excludedJ) :
    w ∈ highFirstJTargets := by
  have hChecked : FirstJSixColumnFastPredecessors.frontierTargets.all
      (fun p => decide (p ∉ FirstJSixColumnLowTailCertificate.excludedJ →
        p ∈ highFirstJTargets)) = true := by decide
  exact (of_decide_eq_true ((List.all_eq_true.mp hChecked) w hTarget)) hNot

private theorem high_six_fifth (q : Nat → Nat)
    (hWord : wordPrefix q 6 ∈ highFirstJTargets) :
    q 5 ∈ [7,8,9] := by
  simp only [highFirstJTargets, List.mem_cons, List.mem_singleton] at hWord
  rcases hWord with h7 | h8 | h9
  · have hColumns : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧
        q 3 = 10 ∧ q 4 = 14 ∧ q 5 = 7 := by
      simpa [wordPrefix, segment] using h7
    have hFifth : q 5 = 7 := hColumns.2.2.2.2.2
    simp [hFifth]
  · have hColumns : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧
        q 3 = 10 ∧ q 4 = 14 ∧ q 5 = 8 := by
      simpa [wordPrefix, segment] using h8
    have hFifth : q 5 = 8 := hColumns.2.2.2.2.2
    simp [hFifth]
  · have hColumns : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧
        q 3 = 10 ∧ q 4 = 14 ∧ q 5 = 9 := by
      simpa [wordPrefix, segment] using h9
    have hFifth : q 5 = 9 := hColumns.2.2.2.2.2
    simp [hFifth]

theorem global_not_nine_fifteen_sixteen_first_j_high_tail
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
        columnSum p L 4 = 4 → ActualFourFinalThirdEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourFourthEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualThreeFourthEarlierChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJSixTargetChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJHighTailChain t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, hThirdEarlierBranch, hRestrictedBranch, hFiveCutBranch, hFourCaseBranch, hFourthEarlierBranch, hThreeCaseBranch, hSixTargetBranch⟩ :=
    global_not_nine_fifteen_sixteen_first_j_six_targets
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, hThirdEarlierBranch, hRestrictedBranch, hFiveCutBranch, hFourCaseBranch, hFourthEarlierBranch, hThreeCaseBranch, hSixTargetBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  obtain ⟨a, b, V, H, f, N, z, M, w, K, y, P, x, B, ha, hb, hFifth, hf, hz, hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact, hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG, hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG, hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH, hPairHI, hIPhase, hNotSmall, hNotEmpty0, hNotEmpty1, hSurvive, hNotRank0, hNotRank1, hRankSurvive, hNoExcluded, hFourSurvive, hx, hBLarge, hWidthJ, hJToI, hPairIJ, hFourPairIJ, hJOuter, hJZero, hBWidth, hJPorts, hNotSecondI, hThreePairIJ, hThreePorts, hSixTargets⟩ :=
    hSixTargetBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  have hTime : 55 ≤ (t - 6) - 7 := by
    have hTime0 := hCommon.1
    omega
  have hNoLowFirstJ :=
    Direct196Nongrowth.FirstJSixColumnLowTailCertificate.numeric196_after55_no_low_first_J
      ((t - 6) - 7) hTime x B hx
  have hFirstHighJ :
      wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
        wordPrefix (columnSum x B) 6 ∈ highFirstJTargets ∧
        columnSum x B 5 ∈ [7,8,9] := by
    intro hFirst
    have hHigh := first_high_target (wordPrefix (columnSum x B) 6)
      (hSixTargets hFirst) hNoLowFirstJ
    exact ⟨hHigh, high_six_fifth (columnSum x B) hHigh⟩
  exact ⟨a, b, V, H, f, N, z, M, w, K, y, P, x, B, ha, hb, hFifth, hf, hz, hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact, hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG, hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG, hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH, hPairHI, hIPhase, hNotSmall, hNotEmpty0, hNotEmpty1, hSurvive, hNotRank0, hNotRank1, hRankSurvive, hNoExcluded, hFourSurvive, hx, hBLarge, hWidthJ, hJToI, hPairIJ, hFourPairIJ, hJOuter, hJZero, hBWidth, hJPorts, hNotSecondI, hThreePairIJ, hThreePorts, hSixTargets, hNoLowFirstJ, hFirstHighJ⟩
#print axioms global_not_nine_fifteen_sixteen_first_j_high_tail
end Direct196Nongrowth.K3NotNineFifteenSixteenFirstJHighTail
