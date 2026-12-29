import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFirstJBCompatibility
import P196.Direct196Nongrowth.NOPQGrowingBCompatibility

/-! SOURCE_ONLY_UNCOMPILED. Additive original8 SAME-witness contraction.
The entire corrected B-compatible parent is retained. The new implication
uses the SAME Q/P/O/N/M witnesses, derives every width/admissibility/phase
from their retained fields, and leaves beta free. No original caller is added. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFirstJGrowingB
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
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJHighTail
open Direct196Nongrowth.K3NotNineFifteenSixteenAllJTailBounds
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJGrowingK
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJNongrowingL
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJGrowingM
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJNongrowingN
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJMixedO
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJMixedP
open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJMixedQ

open Direct196Nongrowth.K3NotNineFifteenSixteenFirstJBCompatibility

def ActualFirstJGrowingBContractedChain (t L : Nat) (p : Nat → Nat) : Prop :=
  ∃ (a b : Nat → Nat) (V H : Nat) (f : Nat → Nat) (N : Nat)
      (z : Nat → Nat) (M : Nat) (w : Nat → Nat) (K : Nat) (y : Nat → Nat) (P : Nat)
      (x : Nat → Nat) (B : Nat),
    ((Canonical (orbit 196 ((t - 6) - 2)) a V ∧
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
      wordPrefix (columnSum x B) 6 ∈ FirstJSixColumnPredecessors.frontierTargets) ∧
    wordPrefix (columnSum x B) 6 ∉ FirstJSixColumnLowTailCertificate.excludedJ ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      wordPrefix (columnSum x B) 6 ∈ highFirstJTargets ∧
      columnSum x B 5 ∈ [7,8,9])
 ∧
    (wordPrefix (columnSum y P) 5 = [2,7,1,8,2] →
      9 ≤ columnSum x B 5 ∧ columnSum x B 5 ≤ 15) ∧
    (wordPrefix (columnSum y P) 5 = [2,7,1,8,4] →
      9 ≤ columnSum x B 5 ∧ columnSum x B 5 ≤ 16) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat)
          (o : Nat → Nat) (G : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F ∧
        Canonical (orbit 196 ((t - 6) - 12)) o G ∧
        6 ≤ G ∧
        nextWidth (columnSum o G) G = F ∧
        (∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i) ∧
        wordPrefix (columnSum o G) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum n F) 6) ∧
        (wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
        ((columnSum o G 0 = 4 ∧ carry (columnSum o G) G = 0 ∧ G = F) ∨
         (columnSum o G 0 = 17 ∧ carry (columnSum o G) G = 1 ∧ G + 1 = F)) ∧
        22 ≤ G) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat)
          (o : Nat → Nat) (G : Nat) (p0 : Nat → Nat) (H0 : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F ∧
        Canonical (orbit 196 ((t - 6) - 12)) o G ∧
        6 ≤ G ∧
        nextWidth (columnSum o G) G = F ∧
        (∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i) ∧
        wordPrefix (columnSum o G) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum n F) 6) ∧
        (wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
        ((columnSum o G 0 = 4 ∧ carry (columnSum o G) G = 0 ∧ G = F) ∨
         (columnSum o G 0 = 17 ∧ carry (columnSum o G) G = 1 ∧ G + 1 = F)) ∧
        22 ≤ G ∧
        Canonical (orbit 196 ((t - 6) - 13)) p0 H0 ∧
        6 ≤ H0 ∧
        nextWidth (columnSum p0 H0) H0 = G ∧
        (∀ i, i < G → nextColumns (columnSum p0 H0) H0 i = columnSum o G i) ∧
        wordPrefix (columnSum p0 H0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum o G) 6) ∧
        (wordPrefix (columnSum o G) 6, wordPrefix (columnSum p0 H0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs ∧
        ((columnSum o G 0 = 4 ∧ columnSum p0 H0 0 = 13 ∧
          carry (columnSum p0 H0) H0 = 1 ∧ H0 + 1 = G) ∨
         (columnSum o G 0 = 17 ∧ columnSum p0 H0 0 = 8 ∧
          carry (columnSum p0 H0) H0 = 0 ∧ H0 = G)) ∧
        H0 + 1 = F ∧
        22 ≤ H0) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat)
          (o : Nat → Nat) (G : Nat) (p0 : Nat → Nat) (H0 : Nat)
          (q0 : Nat → Nat) (I0 : Nat),
        Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F ∧
        Canonical (orbit 196 ((t - 6) - 12)) o G ∧
        6 ≤ G ∧
        nextWidth (columnSum o G) G = F ∧
        (∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i) ∧
        wordPrefix (columnSum o G) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum n F) 6) ∧
        (wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
        ((columnSum o G 0 = 4 ∧ carry (columnSum o G) G = 0 ∧ G = F) ∨
         (columnSum o G 0 = 17 ∧ carry (columnSum o G) G = 1 ∧ G + 1 = F)) ∧
        22 ≤ G ∧
        Canonical (orbit 196 ((t - 6) - 13)) p0 H0 ∧
        6 ≤ H0 ∧
        nextWidth (columnSum p0 H0) H0 = G ∧
        (∀ i, i < G → nextColumns (columnSum p0 H0) H0 i = columnSum o G i) ∧
        wordPrefix (columnSum p0 H0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum o G) 6) ∧
        (wordPrefix (columnSum o G) 6, wordPrefix (columnSum p0 H0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs ∧
        ((columnSum o G 0 = 4 ∧ columnSum p0 H0 0 = 13 ∧
          carry (columnSum p0 H0) H0 = 1 ∧ H0 + 1 = G) ∨
         (columnSum o G 0 = 17 ∧ columnSum p0 H0 0 = 8 ∧
          carry (columnSum p0 H0) H0 = 0 ∧ H0 = G)) ∧
        H0 + 1 = F ∧
        22 ≤ H0 ∧
        Canonical (orbit 196 ((t - 6) - 14)) q0 I0 ∧
        6 ≤ I0 ∧
        nextWidth (columnSum q0 I0) I0 = H0 ∧
        (∀ i, i < H0 → nextColumns (columnSum q0 I0) I0 i = columnSum p0 H0 i) ∧
        wordPrefix (columnSum q0 I0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum p0 H0) 6) ∧
        (wordPrefix (columnSum p0 H0) 6, wordPrefix (columnSum q0 I0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs ∧
        ((columnSum p0 H0 0 = 13 ∧ columnSum q0 I0 0 = 6 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 4 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 17 ∧
          carry (columnSum q0 I0) I0 = 1 ∧ I0 + 1 = H0 ∧
          (wordPrefix (columnSum p0 H0) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2]))) ∧
        21 ≤ I0)) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat)
          (o : Nat → Nat) (G : Nat) (p0 : Nat → Nat) (H0 : Nat)
          (q0 : Nat → Nat) (I0 : Nat),
        (Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F ∧
        Canonical (orbit 196 ((t - 6) - 12)) o G ∧
        6 ≤ G ∧
        nextWidth (columnSum o G) G = F ∧
        (∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i) ∧
        wordPrefix (columnSum o G) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum n F) 6) ∧
        (wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
        ((columnSum o G 0 = 4 ∧ carry (columnSum o G) G = 0 ∧ G = F) ∨
         (columnSum o G 0 = 17 ∧ carry (columnSum o G) G = 1 ∧ G + 1 = F)) ∧
        22 ≤ G ∧
        Canonical (orbit 196 ((t - 6) - 13)) p0 H0 ∧
        6 ≤ H0 ∧
        nextWidth (columnSum p0 H0) H0 = G ∧
        (∀ i, i < G → nextColumns (columnSum p0 H0) H0 i = columnSum o G i) ∧
        wordPrefix (columnSum p0 H0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum o G) 6) ∧
        (wordPrefix (columnSum o G) 6, wordPrefix (columnSum p0 H0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs ∧
        ((columnSum o G 0 = 4 ∧ columnSum p0 H0 0 = 13 ∧
          carry (columnSum p0 H0) H0 = 1 ∧ H0 + 1 = G) ∨
         (columnSum o G 0 = 17 ∧ columnSum p0 H0 0 = 8 ∧
          carry (columnSum p0 H0) H0 = 0 ∧ H0 = G)) ∧
        H0 + 1 = F ∧
        22 ≤ H0 ∧
        Canonical (orbit 196 ((t - 6) - 14)) q0 I0 ∧
        6 ≤ I0 ∧
        nextWidth (columnSum q0 I0) I0 = H0 ∧
        (∀ i, i < H0 → nextColumns (columnSum q0 I0) I0 i = columnSum p0 H0 i) ∧
        wordPrefix (columnSum q0 I0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum p0 H0) 6) ∧
        (wordPrefix (columnSum p0 H0) 6, wordPrefix (columnSum q0 I0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs ∧
        ((columnSum p0 H0 0 = 13 ∧ columnSum q0 I0 0 = 6 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 4 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 17 ∧
          carry (columnSum q0 I0) I0 = 1 ∧ I0 + 1 = H0 ∧
          (wordPrefix (columnSum p0 H0) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2]))) ∧
        21 ≤ I0) ∧
        (wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2] →
          carry (columnSum p0 H0) 7 = 1 ∧
          carry (columnSum o G) (H0 - 6) = carry (columnSum o G) 7 ∧
          P196.Direct196Nongrowth.NOPQMixedSixthProfiles.NineProfiles
            (columnSum p0 H0 6) (columnSum o G 6) (columnSum n F 6)
            (carry (columnSum p0 H0) (H0 - 7)) (carry (columnSum o G) 7)))) ∧
    (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat)
          (o : Nat → Nat) (G : Nat) (p0 : Nat → Nat) (H0 : Nat)
          (q0 : Nat → Nat) (I0 : Nat),
        ((Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F ∧
        Canonical (orbit 196 ((t - 6) - 12)) o G ∧
        6 ≤ G ∧
        nextWidth (columnSum o G) G = F ∧
        (∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i) ∧
        wordPrefix (columnSum o G) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum n F) 6) ∧
        (wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
        ((columnSum o G 0 = 4 ∧ carry (columnSum o G) G = 0 ∧ G = F) ∨
         (columnSum o G 0 = 17 ∧ carry (columnSum o G) G = 1 ∧ G + 1 = F)) ∧
        22 ≤ G ∧
        Canonical (orbit 196 ((t - 6) - 13)) p0 H0 ∧
        6 ≤ H0 ∧
        nextWidth (columnSum p0 H0) H0 = G ∧
        (∀ i, i < G → nextColumns (columnSum p0 H0) H0 i = columnSum o G i) ∧
        wordPrefix (columnSum p0 H0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum o G) 6) ∧
        (wordPrefix (columnSum o G) 6, wordPrefix (columnSum p0 H0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs ∧
        ((columnSum o G 0 = 4 ∧ columnSum p0 H0 0 = 13 ∧
          carry (columnSum p0 H0) H0 = 1 ∧ H0 + 1 = G) ∨
         (columnSum o G 0 = 17 ∧ columnSum p0 H0 0 = 8 ∧
          carry (columnSum p0 H0) H0 = 0 ∧ H0 = G)) ∧
        H0 + 1 = F ∧
        22 ≤ H0 ∧
        Canonical (orbit 196 ((t - 6) - 14)) q0 I0 ∧
        6 ≤ I0 ∧
        nextWidth (columnSum q0 I0) I0 = H0 ∧
        (∀ i, i < H0 → nextColumns (columnSum q0 I0) I0 i = columnSum p0 H0 i) ∧
        wordPrefix (columnSum q0 I0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum p0 H0) 6) ∧
        (wordPrefix (columnSum p0 H0) 6, wordPrefix (columnSum q0 I0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs ∧
        ((columnSum p0 H0 0 = 13 ∧ columnSum q0 I0 0 = 6 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 4 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 17 ∧
          carry (columnSum q0 I0) I0 = 1 ∧ I0 + 1 = H0 ∧
          (wordPrefix (columnSum p0 H0) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2]))) ∧
        21 ≤ I0) ∧
        (wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2] →
          carry (columnSum p0 H0) 7 = 1 ∧
          carry (columnSum o G) (H0 - 6) = carry (columnSum o G) 7 ∧
          P196.Direct196Nongrowth.NOPQMixedSixthProfiles.NineProfiles
            (columnSum p0 H0 6) (columnSum o G 6) (columnSum n F 6)
            (carry (columnSum p0 H0) (H0 - 7)) (carry (columnSum o G) 7))) ∧
        (wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2] →
          carry (columnSum q0 I0) I0 = 1 →
          columnSum q0 I0 5 = 0 ∧ columnSum q0 I0 6 = 9 ∧
          carry (columnSum q0 I0) 6 = 0 ∧ carry (columnSum q0 I0) 7 = 0 ∧
          carry (columnSum q0 I0) (I0 - 5) = 0 ∧
          carry (columnSum q0 I0) (I0 - 6) = 1 ∧
          carry (columnSum q0 I0) (I0 - 7) = 1 ∧
          columnSum p0 H0 6 = 10 ∧ carry (columnSum o G) 7 = 0 ∧
          carry (columnSum o G) (H0 - 6) = 0 ∧
          columnSum o G 6 = carry (columnSum p0 H0) (H0 - 7) ∧
          columnSum n F 6 = 5 + carry (columnSum p0 H0) (H0 - 7)))

theorem actual_chain_growing_B_contraction
    (t L : Nat) (p : Nat → Nat) (hChain : ActualFirstJBCompatibleChain t L p) :
    ActualFirstJBCompatibleChain t L p ∧ ActualFirstJGrowingBContractedChain t L p := by
  have hOriginal := hChain
  obtain ⟨a, b, V, H, f, N, z, M, w, K, y, P, x, B, hAll⟩ := hChain
  have hAllOriginal := hAll
  obtain ⟨hOldOuter, hFirstB⟩ := hAll
  have hNew : (wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      ∃ (k : Nat → Nat) (C : Nat) (l : Nat → Nat) (D : Nat)
          (m : Nat → Nat) (E : Nat) (n : Nat → Nat) (F : Nat)
          (o : Nat → Nat) (G : Nat) (p0 : Nat → Nat) (H0 : Nat)
          (q0 : Nat → Nat) (I0 : Nat),
        ((Canonical (orbit 196 ((t - 6) - 8)) k C ∧
        6 ≤ C ∧ nextWidth (columnSum k C) C = B ∧
        (∀ i, i < B →
          nextColumns (columnSum k C) C i = columnSum x B i) ∧
        wordPrefix (columnSum k C) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum x B) 6) ∧
        (wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈
          Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs ∧
        columnSum k C 0 = 15 ∧ carry (columnSum k C) C = 1 ∧
        C + 1 = B ∧ 24 ≤ C ∧
        Canonical (orbit 196 ((t - 6) - 9)) l D ∧
        6 ≤ D ∧ nextWidth (columnSum l D) D = C ∧
        (∀ i, i < C →
          nextColumns (columnSum l D) D i = columnSum k C i) ∧
        wordPrefix (columnSum l D) 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum k C) 6) ∧
        (wordPrefix (columnSum k C) 6, wordPrefix (columnSum l D) 6) ∈
          Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs ∧
        columnSum l D 0 = 7 ∧ carry (columnSum l D) D = 0 ∧
        D = C ∧ 24 ≤ D ∧
        Canonical (orbit 196 ((t - 6) - 10)) m E ∧
        6 ≤ E ∧
        nextWidth (columnSum m E) E = D ∧
        (∀ i, i < D → nextColumns (columnSum m E) E i = columnSum l D i) ∧
        wordPrefix (columnSum m E) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum l D) 6) ∧
        (wordPrefix (columnSum l D) 6, wordPrefix (columnSum m E) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs ∧
        columnSum m E 0 = 16 ∧
        carry (columnSum m E) E = 1 ∧
        E + 1 = D ∧
        23 ≤ E ∧
        Canonical (orbit 196 ((t - 6) - 11)) n F ∧
        6 ≤ F ∧
        nextWidth (columnSum n F) F = E ∧
        (∀ i, i < E → nextColumns (columnSum n F) F i = columnSum m E i) ∧
        wordPrefix (columnSum n F) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum m E) 6) ∧
        (wordPrefix (columnSum m E) 6, wordPrefix (columnSum n F) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs ∧
        columnSum n F 0 = 8 ∧
        carry (columnSum n F) F = 0 ∧
        F = E ∧
        23 ≤ F ∧
        Canonical (orbit 196 ((t - 6) - 12)) o G ∧
        6 ≤ G ∧
        nextWidth (columnSum o G) G = F ∧
        (∀ i, i < F → nextColumns (columnSum o G) G i = columnSum n F i) ∧
        wordPrefix (columnSum o G) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum n F) 6) ∧
        (wordPrefix (columnSum n F) 6, wordPrefix (columnSum o G) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
        ((columnSum o G 0 = 4 ∧ carry (columnSum o G) G = 0 ∧ G = F) ∨
         (columnSum o G 0 = 17 ∧ carry (columnSum o G) G = 1 ∧ G + 1 = F)) ∧
        22 ≤ G ∧
        Canonical (orbit 196 ((t - 6) - 13)) p0 H0 ∧
        6 ≤ H0 ∧
        nextWidth (columnSum p0 H0) H0 = G ∧
        (∀ i, i < G → nextColumns (columnSum p0 H0) H0 i = columnSum o G i) ∧
        wordPrefix (columnSum p0 H0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum o G) 6) ∧
        (wordPrefix (columnSum o G) 6, wordPrefix (columnSum p0 H0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs ∧
        ((columnSum o G 0 = 4 ∧ columnSum p0 H0 0 = 13 ∧
          carry (columnSum p0 H0) H0 = 1 ∧ H0 + 1 = G) ∨
         (columnSum o G 0 = 17 ∧ columnSum p0 H0 0 = 8 ∧
          carry (columnSum p0 H0) H0 = 0 ∧ H0 = G)) ∧
        H0 + 1 = F ∧
        22 ≤ H0 ∧
        Canonical (orbit 196 ((t - 6) - 14)) q0 I0 ∧
        6 ≤ I0 ∧
        nextWidth (columnSum q0 I0) I0 = H0 ∧
        (∀ i, i < H0 → nextColumns (columnSum q0 I0) I0 i = columnSum p0 H0 i) ∧
        wordPrefix (columnSum q0 I0) 6 ∈ SevenColumn.prefixPredecessors (wordPrefix (columnSum p0 H0) 6) ∧
        (wordPrefix (columnSum p0 H0) 6, wordPrefix (columnSum q0 I0) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs ∧
        ((columnSum p0 H0 0 = 13 ∧ columnSum q0 I0 0 = 6 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 4 ∧
          carry (columnSum q0 I0) I0 = 0 ∧ I0 = H0) ∨
         (columnSum p0 H0 0 = 8 ∧ columnSum q0 I0 0 = 17 ∧
          carry (columnSum q0 I0) I0 = 1 ∧ I0 + 1 = H0 ∧
          (wordPrefix (columnSum p0 H0) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2]))) ∧
        21 ≤ I0) ∧
        (wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2] →
          carry (columnSum p0 H0) 7 = 1 ∧
          carry (columnSum o G) (H0 - 6) = carry (columnSum o G) 7 ∧
          P196.Direct196Nongrowth.NOPQMixedSixthProfiles.NineProfiles
            (columnSum p0 H0 6) (columnSum o G 6) (columnSum n F 6)
            (carry (columnSum p0 H0) (H0 - 7)) (carry (columnSum o G) 7))) ∧
        (wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2] →
          carry (columnSum q0 I0) I0 = 1 →
          columnSum q0 I0 5 = 0 ∧ columnSum q0 I0 6 = 9 ∧
          carry (columnSum q0 I0) 6 = 0 ∧ carry (columnSum q0 I0) 7 = 0 ∧
          carry (columnSum q0 I0) (I0 - 5) = 0 ∧
          carry (columnSum q0 I0) (I0 - 6) = 1 ∧
          carry (columnSum q0 I0) (I0 - 7) = 1 ∧
          columnSum p0 H0 6 = 10 ∧ carry (columnSum o G) 7 = 0 ∧
          carry (columnSum o G) (H0 - 6) = 0 ∧
          columnSum o G 6 = carry (columnSum p0 H0) (H0 - 7) ∧
          columnSum n F 6 = 5 + carry (columnSum p0 H0) (H0 - 7))) := by
    intro hFirst
    obtain ⟨k, C, l, D, m, E, n, F, o, G, p0, H0, q0, I0, hInnerAndProfile⟩ := hFirstB hFirst
    have hInnerOriginal := hInnerAndProfile
    obtain ⟨hInner, hOldProfile⟩ := hInnerAndProfile
    obtain ⟨hk, hC6, hKWidth, hKCols, hKPred, hKPair, hKOuter, hKGrow, hCWidth, hC24, hlAt, hD6, hLWidth, hLCols, hLPred, hLPair, hLOuter, hLZero, hDWidth, hD24, hmAt, hE6, hNewMWidth, hNewMCols, hNewMPred, hNewMPair, hNewMOuter, hNewMGrow, hEWidth, hE23, hnAt, hF6, hNewNWidth, hNewNCols, hNewNPred, hNewNPair, hNewNOuter, hNewNZero, hFWidth, hF23, hoAt, hG6, hNewOWidth, hNewOCols, hNewOPred, hNewOPair, hNewOPhase, hG22, hpAt, hH06, hNewPWidth, hNewPCols, hNewPPred, hNewPPair, hNewPPhase, hH0Width, hH022, hqAt, hI06, hNewQWidth, hNewQCols, hNewQPred, hNewQPair, hNewQPhase, hI021⟩ := hInner
    have hGrowthProfile : wordPrefix (columnSum p0 H0) 6 = [8,14,13,9,4,2] →
          carry (columnSum q0 I0) I0 = 1 →
          columnSum q0 I0 5 = 0 ∧ columnSum q0 I0 6 = 9 ∧
          carry (columnSum q0 I0) 6 = 0 ∧ carry (columnSum q0 I0) 7 = 0 ∧
          carry (columnSum q0 I0) (I0 - 5) = 0 ∧
          carry (columnSum q0 I0) (I0 - 6) = 1 ∧
          carry (columnSum q0 I0) (I0 - 7) = 1 ∧
          columnSum p0 H0 6 = 10 ∧ carry (columnSum o G) 7 = 0 ∧
          carry (columnSum o G) (H0 - 6) = 0 ∧
          columnSum o G 6 = carry (columnSum p0 H0) (H0 - 7) ∧
          columnSum n F 6 = 5 + carry (columnSum p0 H0) (H0 - 7) := by
      intro hB hQGrow
      have hPOuter : columnSum p0 H0 0 = 8 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hB
      have hPhaseP : columnSum o G 0 = 17 ∧
          carry (columnSum p0 H0) H0 = 0 ∧ H0 = G := by
        rcases hNewPPhase with h13 | h8
        · have hP13 := h13.2.1
          omega
        · exact ⟨h8.1, h8.2.2.1, h8.2.2.2⟩
      have hOGrow : carry (columnSum o G) G = 1 := by
        rcases hNewOPhase with h4 | h17
        · have hO4 := h4.1
          have hO17 := hPhaseP.1
          omega
        · exact h17.2.1
      have hQWidth : I0 + 1 = H0 := by
        rcases hNewQPhase with hSix | hFour | hSeventeen
        · have hZero := hSix.2.2.1
          omega
        · have hZero := hFour.2.2.1
          omega
        · exact hSeventeen.2.2.2.1
      have hFExact : I0 + 2 = F := by omega
      have hAdmQ := NormalizationBridge.canonical_admissible (orbit 196 ((t - 6) - 14)) q0 I0 hqAt
      have hAdmP : Admissible (I0 + 1) (columnSum p0 H0) := by
        simpa only [hQWidth] using NormalizationBridge.canonical_admissible (orbit 196 ((t - 6) - 13)) p0 H0 hpAt
      have hAdmO : Admissible (I0 + 1) (columnSum o G) := by
        simpa only [hQWidth, hPhaseP.2.2] using
          NormalizationBridge.canonical_admissible (orbit 196 ((t - 6) - 12)) o G hoAt
      have hAdmN : Admissible (I0 + 2) (columnSum n F) := by
        simpa only [hFExact] using NormalizationBridge.canonical_admissible (orbit 196 ((t - 6) - 11)) n F hnAt
      have hNewProfile :=
        P196.Direct196Nongrowth.NOPQGrowingBCompatibility.retained_B_growing_Q_sixth_profiles
          (columnSum q0 I0) (columnSum p0 H0) (columnSum o G)
          (columnSum n F) (columnSum m E) I0 hAdmQ hAdmP hAdmO hAdmN
          (by omega) hQGrow
          (by simpa only [hQWidth] using hPhaseP.2.1)
          (by simpa only [hQWidth, hPhaseP.2.2] using hOGrow)
          (by simpa only [hFExact] using hNewNZero)
          (by intro i hi; exact hNewQCols i (by omega))
          (by intro i hi; simpa only [hQWidth] using hNewPCols i (by omega))
          (by intro i hi; simpa only [hQWidth, hPhaseP.2.2] using hNewOCols i (by omega))
          (by intro i hi; simpa only [hFExact] using hNewNCols i (by omega))
          hNewQPair hNewPPair hNewOPair hNewNPair hB
      simpa only [hQWidth] using hNewProfile.2

    exact ⟨k, C, l, D, m, E, n, F, o, G, p0, H0, q0, I0, hInnerOriginal, hGrowthProfile⟩
  exact ⟨hOriginal, a, b, V, H, f, N, z, M, w, K, y, P, x, B, hAllOriginal, hNew⟩

theorem global_not_nine_fifteen_sixteen_first_j_growing_B
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)  : ExistingHeadRefinement t ell W d e g ∧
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
        columnSum p L 4 = 4 → ActualFirstJHighTailChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualAllJTailBoundsChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJGrowingKChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJNongrowingLChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJGrowingMChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJNongrowingNChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJMixedOChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFirstJMixedPChain t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ((ActualFirstJMixedQChain t L p ∧ ActualFirstJBCompatibleChain t L p) ∧ ActualFirstJGrowingBContractedChain t L p)) := by
  obtain ⟨hHead, p, L, hAll⟩ :=
    Direct196Nongrowth.K3NotNineFifteenSixteenFirstJBCompatibility.global_not_nine_fifteen_sixteen_first_j_B_compatible
      t ell W d e g hCommon hK3
  obtain ⟨hResult0, hResult1, hResult2, hResult3, hResult4, hResult5, hResult6, hResult7, hResult8, hResult9, hResult10, hResult11, hResult12, hResult13, hResult14, hResult15, hResult16, hResult17, hResult18, hResult19, hResult20, hResult21, hResult22, hResult23, hResult24, hResult25, hResult26, hResult27, hResult28, hResult29, hResult30, hResult31⟩ := hAll
  refine ⟨hHead, p, L, hResult0, hResult1, hResult2, hResult3, hResult4, hResult5, hResult6, hResult7, hResult8, hResult9, hResult10, hResult11, hResult12, hResult13, hResult14, hResult15, hResult16, hResult17, hResult18, hResult19, hResult20, hResult21, hResult22, hResult23, hResult24, hResult25, hResult26, hResult27, hResult28, hResult29, hResult30, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  have hPrevious := hResult31 hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  have hNew := actual_chain_growing_B_contraction t L p hPrevious.2
  exact ⟨hPrevious, hNew.2⟩

end Direct196Nongrowth.K3NotNineFifteenSixteenFirstJGrowingB
