import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdEarlier
import P196.Direct196Nongrowth.FourEarlierEmptyRankCuts

/-! INCOMPLETE_PROOF. Definitions only for the next SAME-row original8 restriction.
No theorem, axiom, or proof placeholder is supplied. The missing dependency is
Verification387's exact small-root exclusion. No native execution. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdRestricted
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

def survivingBranchPairs : List (List Nat × List Nat) :=
  branchPairs.filter (fun pq => decide
    (pq.2 ≠ [2,5,17,14,15] ∧ pq.2 ≠ [13,7,17,2,18] ∧
      pq.2 ≠ [13,16,17,11,18]))

def ActualFourRestrictedThirdEarlierChain (t L : Nat) (p : Nat → Nat) : Prop :=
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
      survivingBranchPairs

end Direct196Nongrowth.K3NotNineFifteenSixteenFourThirdRestricted
