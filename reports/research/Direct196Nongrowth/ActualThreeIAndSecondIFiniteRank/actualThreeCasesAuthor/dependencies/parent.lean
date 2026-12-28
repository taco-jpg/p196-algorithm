import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdFourCases
import P196.Direct196Nongrowth.FourEarlierFifteenPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Retain the whole original8 four-I result and SAME A,E,F,G,H,I witnesses. Attach actual J at (t-6)-7 via canonical successor agreement and the existing Fifteen table. Preserve all four correlated pairs; derive nongrowth, equal width, finite front/reflected carry profiles, and direct fifth-coefficient bounds. No inverse computation, old rank replay, or native execution. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthEarlier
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

def fourFourthPairs : List (List Nat × List Nat) :=
  [([13,7,8,2,9], [6,13,13,10,14]),
   ([13,7,8,11,18], [6,13,13,15,8]),
   ([2,7,1,8,2], [1,3,10,13,10]),
   ([2,7,1,8,4], [1,3,10,13,11])]

def FourFourthCarryProfile (q : Nat → Nat) (N : Nat) (u : Nat → Nat) : Prop :=
  (wordPrefix u 5 = [13,7,8,2,9] ∧ wordPrefix q 5 = [6,13,13,10,14] ∧
    wordPrefix (carry q) 6 = [0,0,1,1,1,1] ∧
    wordPrefix (fun j => carry q (N - j)) 6 = [0,1,1,1,1,0] ∧
    q 5 ≤ 9) ∨
  (wordPrefix u 5 = [13,7,8,11,18] ∧ wordPrefix q 5 = [6,13,13,15,8] ∧
    wordPrefix (carry q) 6 = [0,0,1,1,1,0] ∧
    wordPrefix (fun j => carry q (N - j)) 6 = [0,1,1,1,0,1] ∧
    9 ≤ q 5) ∨
  (wordPrefix u 5 = [2,7,1,8,2] ∧ wordPrefix q 5 = [1,3,10,13,10] ∧
    wordPrefix (carry q) 6 = [0,0,0,1,1,1] ∧
    wordPrefix (fun j => carry q (N - j)) 6 = [0,0,1,1,1,1] ∧
    9 ≤ q 5 ∧ carry q 6 = 1) ∨
  (wordPrefix u 5 = [2,7,1,8,4] ∧ wordPrefix q 5 = [1,3,10,13,11] ∧
    wordPrefix (carry q) 6 = [0,0,0,1,1,1] ∧
    wordPrefix (fun j => carry q (N - j)) 6 = [0,0,1,1,1,1] ∧
    9 ≤ q 5 ∧ carry q 6 = 1)

def ActualFourFourthEarlierChain (t L : Nat) (p : Nat → Nat) : Prop :=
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
    FourFourthCarryProfile (columnSum x B) B (columnSum y P)

private theorem four_target_supported (h i : List Nat)
    (hPair : (h, i) ∈ fourRemainingBranchPairs) : i ∈ fifteenTargets := by
  have hChecked : fourRemainingBranchPairs.all
      (fun pq => decide (pq.2 ∈ fifteenTargets)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hChecked) (h, i) hPair)

private theorem four_pair_supported (h i j : List Nat)
    (hHI : (h, i) ∈ fourRemainingBranchPairs)
    (hIJ : (i, j) ∈ fifteenPairs) : (i, j) ∈ fourFourthPairs := by
  have hChecked : fourRemainingBranchPairs.all (fun hi =>
      fifteenPairs.all (fun ij => decide (hi.2 = ij.1 → ij ∈ fourFourthPairs))) = true := by
    decide
  have hRow := (List.all_eq_true.mp hChecked) (h, i) hHI
  have hMatch := of_decide_eq_true ((List.all_eq_true.mp hRow) (i, j) hIJ)
  exact hMatch rfl

private theorem four_carry_profile (q u : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hRoom : 6 ≤ N) (hZero : carry q N = 0)
    (hMap : ∀ i, i < 5 → nextColumns q N i = u i)
    (hPair : (wordPrefix u 5, wordPrefix q 5) ∈ fourFourthPairs) :
    FourFourthCarryProfile q N u := by
  have hMap0 := hMap 0 (by decide)
  have hEq0 : u 0 + 10 * (carry q 1 + carry q N) =
      2 * q 0 + carry q 0 + carry q (N - 1) := by
    simpa only [hMap0, Nat.sub_zero, Nat.sub_sub] using
      (next_column_no_overflow q N 0 (by omega) hq.2.2.2.1 hZero)
  have hMap1 := hMap 1 (by decide)
  have hEq1 : u 1 + 10 * (carry q 2 + carry q (N - 1)) =
      2 * q 1 + carry q 1 + carry q (N - 2) := by
    simpa only [hMap1, Nat.sub_zero, Nat.sub_sub] using
      (next_column_no_overflow q N 1 (by omega) hq.2.2.2.1 hZero)
  have hMap2 := hMap 2 (by decide)
  have hEq2 : u 2 + 10 * (carry q 3 + carry q (N - 2)) =
      2 * q 2 + carry q 2 + carry q (N - 3) := by
    simpa only [hMap2, Nat.sub_zero, Nat.sub_sub] using
      (next_column_no_overflow q N 2 (by omega) hq.2.2.2.1 hZero)
  have hMap3 := hMap 3 (by decide)
  have hEq3 : u 3 + 10 * (carry q 4 + carry q (N - 3)) =
      2 * q 3 + carry q 3 + carry q (N - 4) := by
    simpa only [hMap3, Nat.sub_zero, Nat.sub_sub] using
      (next_column_no_overflow q N 3 (by omega) hq.2.2.2.1 hZero)
  have hMap4 := hMap 4 (by decide)
  have hEq4 : u 4 + 10 * (carry q 5 + carry q (N - 4)) =
      2 * q 4 + carry q 4 + carry q (N - 5) := by
    simpa only [hMap4, Nat.sub_zero, Nat.sub_sub] using
      (next_column_no_overflow q N 4 (by omega) hq.2.2.2.1 hZero)
  have hMirror : N - 1 - 5 = N - 6 := by omega
  have hMirrorNext : N - 6 + 1 = N - 5 := by omega
  have hSym : q (N - 6) = q 5 := by
    have h := hq.2.2.2.1 5 (by omega)
    rw [hMirror] at h
    exact h.symm
  have hTailEq := column_equation q (N - 6)
  rw [hMirrorNext, hSym] at hTailEq
  have hTailOut := output_bounded q (N - 6)
  have hTailBit := carry_bounded q N hq.2.2.1 (N - 6) (by omega)
  have hTailBound := hq.2.2.1 5 (by omega)
  simp only [fourFourthPairs, List.mem_cons, List.mem_singleton, Prod.mk.injEq] at hPair
  rcases hPair with ⟨hI, hJ⟩ | ⟨hI, hJ⟩ | ⟨hI, hJ⟩ | ⟨hI, hJ⟩
  · have hICols : u 0 = 13 ∧ u 1 = 7 ∧ u 2 = 8 ∧ u 3 = 2 ∧ u 4 = 9 := by
      simpa [wordPrefix, segment] using hI
    have hJCols : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧ q 3 = 10 ∧ q 4 = 14 := by
      simpa [wordPrefix, segment] using hJ
    rcases hICols with ⟨hu0, hu1, hu2, hu3, hu4⟩
    rcases hJCols with ⟨hq0, hq1, hq2, hq3, hq4⟩
    have hl0 : carry q 0 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl1 : carry q 1 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl2 : carry q 2 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl3 : carry q 3 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl4 : carry q 4 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl5 : carry q 5 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hb1 : carry q (N - 1) = 1 := by omega
    have hb2 : carry q (N - 2) = 1 := by omega
    have hb3 : carry q (N - 3) = 1 := by omega
    have hb4 : carry q (N - 4) = 1 := by omega
    have hb5 : carry q (N - 5) = 0 := by omega
    have hLow : wordPrefix (carry q) 6 = [0,0,1,1,1,1] := by
      simp [wordPrefix, segment, hl0, hl1, hl2, hl3, hl4, hl5]
    have hBack : wordPrefix (fun j => carry q (N - j)) 6 = [0,1,1,1,1,0] := by
      simp [wordPrefix, segment, hZero, hb1, hb2, hb3, hb4, hb5]
    have hTail : q 5 ≤ 9 := by omega
    exact Or.inl ⟨hI, hJ, hLow, hBack, hTail⟩
  · have hICols : u 0 = 13 ∧ u 1 = 7 ∧ u 2 = 8 ∧ u 3 = 11 ∧ u 4 = 18 := by
      simpa [wordPrefix, segment] using hI
    have hJCols : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧ q 3 = 15 ∧ q 4 = 8 := by
      simpa [wordPrefix, segment] using hJ
    rcases hICols with ⟨hu0, hu1, hu2, hu3, hu4⟩
    rcases hJCols with ⟨hq0, hq1, hq2, hq3, hq4⟩
    have hl0 : carry q 0 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl1 : carry q 1 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl2 : carry q 2 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl3 : carry q 3 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl4 : carry q 4 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl5 : carry q 5 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hb1 : carry q (N - 1) = 1 := by omega
    have hb2 : carry q (N - 2) = 1 := by omega
    have hb3 : carry q (N - 3) = 1 := by omega
    have hb4 : carry q (N - 4) = 0 := by omega
    have hb5 : carry q (N - 5) = 1 := by omega
    have hLow : wordPrefix (carry q) 6 = [0,0,1,1,1,0] := by
      simp [wordPrefix, segment, hl0, hl1, hl2, hl3, hl4, hl5]
    have hBack : wordPrefix (fun j => carry q (N - j)) 6 = [0,1,1,1,0,1] := by
      simp [wordPrefix, segment, hZero, hb1, hb2, hb3, hb4, hb5]
    have hTail : 9 ≤ q 5 := by omega
    exact Or.inr (Or.inl ⟨hI, hJ, hLow, hBack, hTail⟩)
  · have hICols : u 0 = 2 ∧ u 1 = 7 ∧ u 2 = 1 ∧ u 3 = 8 ∧ u 4 = 2 := by
      simpa [wordPrefix, segment] using hI
    have hJCols : q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 10 ∧ q 3 = 13 ∧ q 4 = 10 := by
      simpa [wordPrefix, segment] using hJ
    rcases hICols with ⟨hu0, hu1, hu2, hu3, hu4⟩
    rcases hJCols with ⟨hq0, hq1, hq2, hq3, hq4⟩
    have hl0 : carry q 0 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl1 : carry q 1 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl2 : carry q 2 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl3 : carry q 3 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl4 : carry q 4 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl5 : carry q 5 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hb1 : carry q (N - 1) = 0 := by omega
    have hb2 : carry q (N - 2) = 1 := by omega
    have hb3 : carry q (N - 3) = 1 := by omega
    have hb4 : carry q (N - 4) = 1 := by omega
    have hb5 : carry q (N - 5) = 1 := by omega
    have hLow : wordPrefix (carry q) 6 = [0,0,0,1,1,1] := by
      simp [wordPrefix, segment, hl0, hl1, hl2, hl3, hl4, hl5]
    have hBack : wordPrefix (fun j => carry q (N - j)) 6 = [0,0,1,1,1,1] := by
      simp [wordPrefix, segment, hZero, hb1, hb2, hb3, hb4, hb5]
    have hTail : 9 ≤ q 5 := by omega
    have hLowSix : carry q 6 = 1 := by
      change (q 5 + carry q 5) / 10 = 1
      rw [hl5]
      omega
    exact Or.inr (Or.inr (Or.inl ⟨hI, hJ, hLow, hBack, hTail, hLowSix⟩))
  · have hICols : u 0 = 2 ∧ u 1 = 7 ∧ u 2 = 1 ∧ u 3 = 8 ∧ u 4 = 4 := by
      simpa [wordPrefix, segment] using hI
    have hJCols : q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 10 ∧ q 3 = 13 ∧ q 4 = 11 := by
      simpa [wordPrefix, segment] using hJ
    rcases hICols with ⟨hu0, hu1, hu2, hu3, hu4⟩
    rcases hJCols with ⟨hq0, hq1, hq2, hq3, hq4⟩
    have hl0 : carry q 0 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl1 : carry q 1 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl2 : carry q 2 = 0 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl3 : carry q 3 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl4 : carry q 4 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hl5 : carry q 5 = 1 := by
      simp [carry, hq0, hq1, hq2, hq3, hq4]
    have hb1 : carry q (N - 1) = 0 := by omega
    have hb2 : carry q (N - 2) = 1 := by omega
    have hb3 : carry q (N - 3) = 1 := by omega
    have hb4 : carry q (N - 4) = 1 := by omega
    have hb5 : carry q (N - 5) = 1 := by omega
    have hLow : wordPrefix (carry q) 6 = [0,0,0,1,1,1] := by
      simp [wordPrefix, segment, hl0, hl1, hl2, hl3, hl4, hl5]
    have hBack : wordPrefix (fun j => carry q (N - j)) 6 = [0,0,1,1,1,1] := by
      simp [wordPrefix, segment, hZero, hb1, hb2, hb3, hb4, hb5]
    have hTail : 9 ≤ q 5 := by omega
    have hLowSix : carry q 6 = 1 := by
      change (q 5 + carry q 5) / 10 = 1
      rw [hl5]
      omega
    exact Or.inr (Or.inr (Or.inr ⟨hI, hJ, hLow, hBack, hTail, hLowSix⟩))

theorem global_not_nine_fifteen_sixteen_four_fourth_earlier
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
        columnSum p L 4 = 4 → ActualFourFourthEarlierChain t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, hThirdEarlierBranch, hRestrictedBranch, hFiveCutBranch, hFourCaseBranch⟩ :=
    global_not_nine_fifteen_sixteen_four_third_four_cases
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch, hNoNineBranch, hFourBranch, hEarlierBranch, hDoubleEarlierBranch, hThirdEarlierBranch, hRestrictedBranch, hFiveCutBranch, hFourCaseBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  obtain ⟨a, b, V, H, f, N, z, M, w, K, y, P, ha, hb, hFifth, hf, hz, hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact, hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG, hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG, hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH, hPairHI, hIPhase, hNotSmall, hNotEmpty0, hNotEmpty1, hSurvive, hNotRank0, hNotRank1, hRankSurvive, hNoExcluded, hFourSurvive⟩ :=
    hFourCaseBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  have hTime : 7 ≤ t - 6 := by
    have hTime0 := hCommon.1
    omega
  obtain ⟨x, B, hx⟩ := DecimalDigits.canonical_exists
    (orbit 196 ((t - 6) - 7))
    (DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - 7))
  have hClock : ((t - 6) - 7) + 1 = (t - 6) - 6 := by omega
  have hStep : step (orbit 196 ((t - 6) - 7)) =
      orbit 196 ((t - 6) - 6) := by
    rw [← hClock]
    rfl
  have hyStep : Canonical (step (orbit 196 ((t - 6) - 7))) y P := by
    rw [hStep]
    exact hy
  obtain ⟨xNext, hNextCanonical, hNextColumns⟩ :=
    representation_next (orbit 196 ((t - 6) - 7)) x (columnSum x B) B
      hx (fun _ _ => rfl)
  obtain ⟨hWidthJ, hSameColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 ((t - 6) - 7))) xNext y
      (nextWidth (columnSum x B) B) P hNextCanonical hyStep
  have hJToI : ∀ i, i < P →
      nextColumns (columnSum x B) B i = columnSum y P i := by
    intro i hi
    exact (hNextColumns i (by omega)).symm.trans
      (hSameColumns i (by omega))
  have hWidthBound : P ≤ B + 1 := by
    rw [← hWidthJ]
    unfold nextWidth
    split <;> omega
  have hBPre : 24 ≤ B := by omega
  have hAdmJ : Admissible B (columnSum x B) :=
    NormalizationBridge.canonical_admissible
      (orbit 196 ((t - 6) - 7)) x B hx
  have hPrefixSame :
      wordPrefix (nextColumns (columnSum x B) B) 5 =
        wordPrefix (columnSum y P) 5 := by
    change
      [nextColumns (columnSum x B) B 0, nextColumns (columnSum x B) B 1,
        nextColumns (columnSum x B) B 2, nextColumns (columnSum x B) B 3,
        nextColumns (columnSum x B) B 4] =
      [columnSum y P 0, columnSum y P 1, columnSum y P 2,
        columnSum y P 3, columnSum y P 4]
    rw [hJToI 0 (by omega), hJToI 1 (by omega), hJToI 2 (by omega),
      hJToI 3 (by omega), hJToI 4 (by omega)]
  have hActual : wordPrefix (columnSum x B) 5 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum y P) 5) := by
    have h := SevenColumnProjection.actual_mem_prefixPredecessors
      (columnSum x B) B 5 hAdmJ (by decide) (by omega)
    rw [hPrefixSame] at h
    exact h
  have hITarget := four_target_supported
    (wordPrefix (columnSum w K) 5) (wordPrefix (columnSum y P) 5) hFourSurvive
  have hPairIJ := FourEarlierFifteenPredecessors.predecessor_supported
    (wordPrefix (columnSum y P) 5) (wordPrefix (columnSum x B) 5)
    hITarget hActual
  have hFourPairIJ := four_pair_supported
    (wordPrefix (columnSum w K) 5) (wordPrefix (columnSum y P) 5)
    (wordPrefix (columnSum x B) 5) hFourSurvive hPairIJ
  have hJOuter := FourEarlierFifteenPredecessors.parent_outer_one_or_six
    (wordPrefix (columnSum y P) 5) (wordPrefix (columnSum x B) 5)
    hITarget hActual
  change columnSum x B 0 = 1 ∨ columnSum x B 0 = 6 at hJOuter
  have hJZero : carry (columnSum x B) B = 0 :=
    NormalizationBridge.outer_small_no_overflow
      (columnSum x B) B hAdmJ (by omega)
  have hBWidth : B = P := by
    simpa [nextWidth, hJZero] using hWidthJ
  have hBLarge : 25 ≤ B := by omega
  have hJPorts := four_carry_profile
    (columnSum x B) (columnSum y P) B hAdmJ (by omega) hJZero
    (by intro i hi; exact hJToI i (by omega)) hFourPairIJ
  exact ⟨a, b, V, H, f, N, z, M, w, K, y, P, x, B, ha, hb, hFifth, hf, hz, hVLarge, hNLarge, hMLarge, hWidthF, hFToA, hPairAF, hAExact, hFWord, hFOuter, hFGrow, hVWidth, hWidthG, hGToF, hPairFG, hGOuter, hGZero, hMWidth, hw, hKLarge, hWidthH, hHToG, hPairGH, hHOuter, hHZero, hKWidth, hy, hPLarge, hWidthI, hIToH, hPairHI, hIPhase, hNotSmall, hNotEmpty0, hNotEmpty1, hSurvive, hNotRank0, hNotRank1, hRankSurvive, hNoExcluded, hFourSurvive, hx, hBLarge, hWidthJ, hJToI, hPairIJ, hFourPairIJ, hJOuter, hJZero, hBWidth, hJPorts⟩
#print axioms global_not_nine_fifteen_sixteen_four_fourth_earlier
end Direct196Nongrowth.K3NotNineFifteenSixteenFourFourthEarlier
