import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNinePhase
import P196.Direct196Nongrowth.ResidualThirdMatchedNineMidpoint

/-!
SOURCE_ONLY_UNCOMPILED. Author construction; independent review pending.
The entire actual24 matched-phase parent and all original callers are retained.
Only its existing group3/F5=6 guard receives the complete reviewed full37
classification. The parent matchedStop is retained and aligned by first-exit
uniqueness; no selected witness, current row, free carry or F5 alternative is replaced.
The independently reviewed all-parity midpoint consequence is applied to that
SAME retained matchedStop, without an additional caller hypothesis.
-/
namespace P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory
open P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail
open P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor
open P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory
open P196.Direct196Nongrowth.ActualElevenOlderThirdSeventhExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Direct196Nongrowth.ActualElevenOlderThirdColumnSeven
open P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier

theorem actual196_older_third_group3_matched_nine_exit
    (t : Nat)
    (c b f a e d : Nat → Nat)
    (C B U V W L r : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hr0 : 5 ≤ r)
    (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    (((((((((((((((((((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ElevenGrandparentGrowth.retainedPairs ∧
      6 ≤ B ∧ U = B ∧ columnSum b B 0 = 9 ∧
      carry (columnSum b B) B = 0 ∧ carry (columnSum b B) (B-1) = 0 ∧
      [carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]) ∧
    (6 ≤ C ∧ 6 ≤ B ∧ U = B ∧ B = C ∧
      carry (columnSum c C) C = 0 ∧ carry (columnSum b B) B = 0 ∧
      columnSum f U 0 = 18 ∧ columnSum b B 0 = 9 ∧ columnSum c C 0 = 4 ∧
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) ∈ ActualElevenRefinedClock00111.retainedTriples) ∧
    L = C+3 ∧
    [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] = [0,0,1,1,1] ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ActualElevenRefinedClock00111.retainedQuadruples) ∧
    (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
      wordPrefix (columnSum c C) 5) ∈ ActualElevenTwoRankRefinedClock00111.retainedTriples ∧
    (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
      wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) ∈ ActualElevenTwoRankRefinedClock00111.retainedQuadruples ∧
    columnSum f U 3 = 5 ∧
    ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) ∨
      (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13))) ∧
    13 ≤ L ∧
    ∃ (j : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t-6)) j J ∧
      ((columnSum f U 1 = 7 ∧ columnSum f U 2 = 4 ∧
        wordPrefix (columnSum c C) 5 = [4,11,15,10,11] ∧
        9 ≤ J ∧ C = J+1 ∧ L = J+4 ∧
        wordPrefix (columnSum j J) 5 ∈ ElevenOlderIncomingBranches.growthSources ∧
        carry (columnSum j J) J = 1 ∧
        [carry (columnSum j J) J,carry (columnSum c C) C,
          carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,1,1]) ∨
      ∃ (g h : Nat → Nat) (G H : Nat),
        Canonical (orbit 196 (t-7)) g G ∧
        Canonical (orbit 196 (t-8)) h H ∧
        columnSum f U 1 = 16 ∧ columnSum f U 2 = 13 ∧
        6 ≤ J ∧ 6 ≤ G ∧ 9 ≤ H ∧ J = C ∧ G = J ∧ G = H+1 ∧ L = H+4 ∧
        ((wordPrefix (columnSum c C) 5 = [4,14,2,16,6] ∧
          wordPrefix (columnSum j J) 5 = [2,7,1,8,3]) ∨
         (wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
          wordPrefix (columnSum j J) 5 = [2,7,1,8,4])) ∧
        wordPrefix (columnSum g G) 5 = [1,3,10,13,11] ∧
        wordPrefix (columnSum h H) 5 ∈ OldestFiveIncomingFork.forkSources ∧
        carry (columnSum h H) H = 1 ∧ carry (columnSum g G) G = 0 ∧
        carry (columnSum j J) J = 0 ∧
        [carry (columnSum h H) H,carry (columnSum g G) G,carry (columnSum j J) J,
          carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1])) ∧
    (columnSum b B 4 = 13 → wordPrefix (columnSum c C) 5 ≠ [4,14,2,16,6])) ∧
    (r = 6 → wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      (carry (columnSum c C) 5 = 0 ∧ backCarry (columnSum c C) C 5 = 1 ∧
        carry (columnSum b B) 5 = 1 ∧ backCarry (columnSum b B) B 5 = 0) ∧
      OlderThirdBranchSixthFrontier.PublicSixthProfile
        (columnSum c C 5) (columnSum b B 5) (columnSum f U 5)
        (carry (columnSum c C) 6) (carry (columnSum b B) 6)
        (backCarry (columnSum c C) C 6) (backCarry (columnSum b B) B 6))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15)))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            (Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R)))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples)) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    ((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0)))))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1))))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    (columnSum f U 5 = 6 →
                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧
                    (((columnSum e W) 6=11 ∨ (columnSum e W) 6=12) ∧
    ((columnSum d L) 6=1 ∨ (columnSum d L) 6=2) ∧
    (columnSum e W) 6=(columnSum d L) 6+10 ∧
    carry (columnSum e W) 6=0 ∧ carry (columnSum e W) 7=1 ∧
    backCarry (columnSum e W) (U+2) 5=1 ∧ backCarry (columnSum e W) (U+2) 6=1 ∧
    (((columnSum f U) 5=15 ∧ (columnSum b B) 6=0 ∧ (columnSum f U) 6=backCarry (columnSum b B) U 7 ∧
       (columnSum f U) 6≤1 ∧ (columnSum a V) 6=(columnSum f U) 6+6 ∧ (columnSum e W) 6=(columnSum f U) 6+11) ∨
     ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1 ∧
       (columnSum f U) 6=9 ∧ (columnSum a V) 6=15+backCarry (columnSum f U) U 6 ∧
       (columnSum e W) 6=11+backCarry (columnSum f U) U 6))))))) ∧
    (r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    (columnSum f U 5 = 6 →
                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧
                    (((columnSum e W) 6=11 ∨ (columnSum e W) 6=12) ∧
    ((columnSum d L) 6=1 ∨ (columnSum d L) 6=2) ∧
    (columnSum e W) 6=(columnSum d L) 6+10 ∧
    carry (columnSum e W) 6=0 ∧ carry (columnSum e W) 7=1 ∧
    backCarry (columnSum e W) (U+2) 5=1 ∧ backCarry (columnSum e W) (U+2) 6=1 ∧
    (((columnSum f U) 5=15 ∧ (columnSum b B) 6=0 ∧ (columnSum f U) 6=backCarry (columnSum b B) U 7 ∧
       (columnSum f U) 6≤1 ∧ (columnSum a V) 6=(columnSum f U) 6+6 ∧ (columnSum e W) 6=(columnSum f U) 6+11) ∨
     ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1 ∧
       (columnSum f U) 6=9 ∧ (columnSum a V) 6=15+backCarry (columnSum f U) U 6 ∧
       (columnSum e W) 6=11+backCarry (columnSum f U) U 6)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 6 →
                    (∃ matchedStop, 7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop → (columnSum k K) matchedColumn=9) ∧
      (∀ matchedCount, 7+matchedCount≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=6) ∧
        (columnSum m N) (6+matchedCount)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount+9*carry (columnSum m N) (7+matchedCount) ∧
        backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)) ∧
      (∀ matchedHalf, N=2*matchedHalf → matchedStop≤matchedHalf)))))) ∧
    ((r = 6 → columnSum d L 5 = 14 →
      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →
      columnSum a V 5 = 14 ∧ columnSum e W 5 = 9 ∧
      ∃ (j k : Nat → Nat) (J K : Nat),
        (Canonical (orbit 196 (t-6)) j J ∧
        Canonical (orbit 196 (t-7)) k K ∧
        J = C ∧ K = J ∧
        wordPrefix (columnSum j J) 5 = [2,7,1,8,4] ∧
        wordPrefix (columnSum k K) 5 = [1,3,10,13,11] ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum k K) K = 0 ∧
        columnSum k K 5 = 12 ∧
        carry (columnSum k K) 6 = 1 ∧ carry (columnSum j J) 6 = 0 ∧
        carry (columnSum c C) 6 = 1 ∧ carry (columnSum b B) 6 = 0 ∧
        backCarry (columnSum j J) J 6 = 1 ∧
        ((columnSum f U 5 = 6 ∧ columnSum j J 5 = 5 ∧
          columnSum c C 5 = 11 ∧ columnSum b B 5 = 2 ∧
          backCarry (columnSum k K) K 6 = 0 ∧
          backCarry (columnSum c C) C 6 = 0 ∧
          backCarry (columnSum b B) B 6 = 1) ∨
         (columnSum f U 5 = 15 ∧ columnSum j J 5 = 6 ∧
          columnSum c C 5 = 13 ∧ columnSum b B 5 = 7 ∧
          backCarry (columnSum k K) K 6 = 1 ∧
          backCarry (columnSum c C) C 6 = 1 ∧
          backCarry (columnSum b B) B 6 = 0))) ∧
        ∃ (m : Nat → Nat) (N : Nat),
          (Canonical (orbit 196 (t-8)) m N ∧
          K = N+1 ∧ L = N+4 ∧ 13 ≤ N ∧ 17 ≤ L ∧
          wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources ∧
          carry (columnSum m N) N = 1 ∧
          (∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i) ∧
          carry (columnSum m N) 5 = backCarry (columnSum m N) N 4 ∧
          columnSum m N 5 = 6 + 9 * backCarry (columnSum m N) N 5 ∧
          carry (columnSum m N) 6 = backCarry (columnSum m N) N 5 ∧
          ((columnSum m N 5 = 6 ∧ carry (columnSum m N) 6 = 0 ∧
            backCarry (columnSum m N) N 5 = 0) ∨
           (columnSum m N 5 = 15 ∧ carry (columnSum m N) 6 = 1 ∧
            backCarry (columnSum m N) N 5 = 1))) ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,6] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,2,17,14,15] ∧
          wordPrefix (columnSum m N) 5 ≠ [10,11,17,14,15] ∧
          (columnSum m N 2 = 17 → columnSum m N 3 = 14 →
            wordPrefix (columnSum m N) 5 = [10,11,17,14,6]) ∧
          ∃ (s : Nat → Nat) (P : Nat),
            ((Canonical (orbit 196 (t-9)) s P ∧ 12 ≤ P ∧
            (∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i) ∧
            wordPrefix (columnSum s P) 6 ∈
              SevenColumn.prefixPredecessors (wordPrefix (columnSum m N) 6) ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,6] ∧
            wordPrefix (columnSum s P) 5 ≠ [9,12,14,18,15] ∧
            ((columnSum s P 0 = 5 ∧ carry (columnSum s P) P = 0 ∧ P = N ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 0) ∨
             (columnSum s P 0 = 9 ∧ carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              carry (columnSum s P) 1 = 0 ∧ backCarry (columnSum s P) P 1 = 1 ∧
              columnSum m N 1 = 2 ∧ columnSum m N 2 = 8 ∧
              ((columnSum m N 3 = 5 ∧ columnSum m N 4 = 6) ∨
               (columnSum m N 3 = 14 ∧ columnSum m N 4 = 15))))) ∧
            (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs ∧
            ((columnSum m N 1 = 2 ∧
              carry (columnSum s P) P = 1 ∧ N = P+1 ∧
              columnSum m N 5 = 15 ∧
              (columnSum s P 5 = 9 ∨ columnSum s P 5 = 18)) ∨
             (columnSum m N 1 = 11 ∧
              carry (columnSum s P) P = 0 ∧ P = N))) ∧
            ∃ (v : Nat → Nat) (R : Nat),
              (Canonical (orbit 196 (t-10)) v R ∧ 11 ≤ R ∧ R ≤ P ∧
              (∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i) ∧
              columnSum s P 5 ≠ 9 ∧
              (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                wordPrefix (columnSum v R) 6) ∈ fiveTriples ∧
              ((columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧
                carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2) ∨
               (columnSum m N 1 = 11 ∧
                carry (columnSum v R) R = 0 ∧ P = R ∧ N = R))) ∧
              ∃ (w : Nat → Nat) (Q : Nat),
                (Canonical (orbit 196 (t-11)) w Q ∧ Q = R ∧
                (∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i) ∧
                carry (columnSum w Q) Q = 0 ∧
                (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6,
                  wordPrefix (columnSum v R) 6, wordPrefix (columnSum w Q) 6) ∈
                  fiveQuadruples) ∧
                (columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5 ∧
                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    survivingPairs ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    ((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 15 →
                    (((columnSum k K) 6=14 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ nextColumns (columnSum c C) (N+1) 6=0 ∧
    backCarry (columnSum k K) (N+1) 7=0 ∧
    backCarry (columnSum j J) (N+1) 7=1 ∧
    backCarry (columnSum c C) (N+1) 7=1 ∧
    (((columnSum m N) 6=8 ∧ backCarry (columnSum m N) N 6=0 ∧ carry (columnSum m N) 7=0) ∨
     ((columnSum m N) 6=17 ∧ backCarry (columnSum m N) N 6=1 ∧ carry (columnSum m N) 7=1))) ∧
                    ((((columnSum x T) 6 = 9 ∨ (columnSum x T) 6 = 11 ∨ (columnSum x T) 6 = 12 ∨ (columnSum x T) 6 = 13 ∨ (columnSum x T) 6 = 14) ∧
    ((columnSum w Q) 6 = 1 ∨ (columnSum w Q) 6 = 2 ∨ (columnSum w Q) 6 = 3 ∨ (columnSum w Q) 6 = 4 ∨ (columnSum w Q) 6 = 9) ∧
    (columnSum m N) 6 ≠ 9 ∧
    ((columnSum m N) 6 = 0 →
      (columnSum x T) 6 = 11 ∧ (columnSum w Q) 6 = 1 ∧ (columnSum v R) 6 = 4 ∧ (columnSum s P) 6 = 9 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧
      (columnSum x T) 7 = 7 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1) ∧
    ((columnSum x T) 6 = 14 →
      (columnSum m N) 6 = 18 ∧ (columnSum x T) 7 = 9 ∧ (columnSum w Q) 7 = 4 ∧
      backCarry (columnSum x T) T 7 = 0 ∧ backCarry (columnSum x T) T 8 = 0 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      (columnSum v R) 7 = 8 + backCarry (columnSum w Q) Q 8 ∧
      (columnSum s P) 7 = 16 + 2 * backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ∧
      (columnSum m N) 7 = 13 + 4 * backCarry (columnSum w Q) Q 8 + 2 * backCarry (columnSum v R) Q 8 + backCarry (columnSum s P) Q 8 ∧
      backCarry (columnSum w Q) Q 8 + backCarry (columnSum v R) Q 8 ≤ 1 ∧ 13 ≤ (columnSum m N) 7 ∧ (columnSum m N) 7 ≤ 18)) ∧
    (((columnSum m N) 6 = 8 ∧ (columnSum x T) 6 = 12 ∧ (columnSum w Q) 6 = 2 ∧ (columnSum v R) 6 = 6 ∧ (columnSum s P) 6 = 13 ∧
      (columnSum w Q) 7 = 9 ∧ (columnSum v R) 7 = 9 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 0 ∧ (columnSum k K) 7 = 8 ∧
      (columnSum x T) 7 = 6 + 9 * backCarry (columnSum x T) T 7 ∧
      carry (columnSum x T) 8 = backCarry (columnSum x T) T 7 ∧
      carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧ carry (columnSum s P) 8 = 1 ∧
      backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧ backCarry (columnSum s P) Q 8 = 1 ∧
      backCarry (columnSum m N) Q 6 = 0 ∧ carry (columnSum m N) 7 = 0 ∧
      backCarry (columnSum m N) Q 7 = 0 ∧ carry (columnSum m N) 8 = 0) ∨
     ((columnSum m N) 6 = 17 ∧ (columnSum x T) 6 = 9 ∧ (columnSum w Q) 6 = 9 ∧ (columnSum v R) 6 = 9 ∧ (columnSum s P) 6 = 18 ∧
      backCarry (columnSum x T) T 7 = 1 ∧ carry (columnSum x T) 7 = 0 ∧
      carry (columnSum w Q) 7 = 1 ∧ carry (columnSum v R) 7 = 0 ∧ carry (columnSum s P) 7 = 1 ∧
      backCarry (columnSum w Q) Q 7 = 0 ∧ backCarry (columnSum v R) Q 7 = 0 ∧ backCarry (columnSum s P) Q 7 = 0 ∧
      backCarry (columnSum m N) Q 6 = 1 ∧ carry (columnSum m N) 7 = 1 ∧
      carry (columnSum x T) 8 = 1 ∧ carry (columnSum w Q) 8 = 0 ∧ carry (columnSum v R) 8 = 0 ∧
      (((columnSum x T) 7 = 10 ∧ (columnSum w Q) 7 = 0 ∧ (columnSum v R) 7 = 2 ∧ (columnSum s P) 7 = 4 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 0 ∧ carry (columnSum s P) 8 = 0 ∧
        (((columnSum m N) 7 = 9 ∧ backCarry (columnSum s P) Q 8 = 0) ∨
         ((columnSum m N) 7 = 10 ∧ backCarry (columnSum s P) Q 8 = 1))) ∨
       ((columnSum x T) 7 = 11 ∧ (columnSum w Q) 7 = 1 ∧ (columnSum v R) 7 = 4 ∧ (columnSum s P) 7 = 9 ∧ (columnSum m N) 7 = 9 ∧
        backCarry (columnSum w Q) Q 8 = 1 ∧ backCarry (columnSum v R) Q 8 = 1 ∧
        backCarry (columnSum s P) Q 8 = 0 ∧ carry (columnSum s P) 8 = 1)) ∧
      ((columnSum m N) 7 = 9 → (columnSum k K) 7 = 7 + backCarry (columnSum m N) Q 8) ∧
      ((columnSum m N) 7 = 10 → (columnSum k K) 7 = 9 ∧ backCarry (columnSum k K) (Q+1) 8 = 0))))) ∧
                    ((columnSum m N) 6 = 8 →
                    (columnSum m N) 8 ≤ 4 ∧
                    ∃ phaseCount : Nat, 8+2*phaseCount < T ∧
                      ((columnSum w Q) (8+2*phaseCount) = 14 ∧ (columnSum v R) (8+2*phaseCount) = 9 ∧ (columnSum s P) (8+2*phaseCount) = 9 ∧ (columnSum m N) (8+2*phaseCount) = 0 ∧
    (columnSum x T) (8+2*phaseCount) = 8 + 9 * backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum x T) ((8+2*phaseCount)+1) = backCarry (columnSum x T) T (8+2*phaseCount) ∧
    carry (columnSum w Q) ((8+2*phaseCount)+1) = 1 ∧ carry (columnSum v R) ((8+2*phaseCount)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum w Q) Q ((8+2*phaseCount)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseCount)+1) = 1 ∧
    backCarry (columnSum s P) Q ((8+2*phaseCount)+1) = 1) ∧
                      ∀ phaseIndex : Nat, phaseIndex < phaseCount →
                        (((columnSum w Q) (8+2*phaseIndex) = 9 ∧ (columnSum v R) (8+2*phaseIndex) = 9 ∧ (columnSum s P) (8+2*phaseIndex) = 9 ∧ (columnSum m N) (8+2*phaseIndex) = 0 ∧
  (columnSum x T) (8+2*phaseIndex) = 3 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum x T) ((8+2*phaseIndex)+1) = backCarry (columnSum x T) T (8+2*phaseIndex) ∧
  carry (columnSum w Q) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex)+1) = 1) ∧
                    ((columnSum w Q) (8+2*phaseIndex+1) = 9 ∧ (columnSum v R) (8+2*phaseIndex+1) = 9 ∧ (columnSum s P) (8+2*phaseIndex+1) = 9 ∧ (columnSum m N) (8+2*phaseIndex+1) = 0 ∧
  (columnSum x T) (8+2*phaseIndex+1) = 6 + 9 * backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum x T) ((8+2*phaseIndex+1)+1) = backCarry (columnSum x T) T (8+2*phaseIndex+1) ∧
  carry (columnSum w Q) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum v R) ((8+2*phaseIndex+1)+1) = 0 ∧ carry (columnSum s P) ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum w Q) Q ((8+2*phaseIndex+1)+1) = 1 ∧ backCarry (columnSum v R) Q ((8+2*phaseIndex+1)+1) = 1 ∧
  backCarry (columnSum s P) Q ((8+2*phaseIndex+1)+1) = 1)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    (columnSum f U 5 = 6 →
                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧
                    (((columnSum e W) 6=11 ∨ (columnSum e W) 6=12) ∧
    ((columnSum d L) 6=1 ∨ (columnSum d L) 6=2) ∧
    (columnSum e W) 6=(columnSum d L) 6+10 ∧
    carry (columnSum e W) 6=0 ∧ carry (columnSum e W) 7=1 ∧
    backCarry (columnSum e W) (U+2) 5=1 ∧ backCarry (columnSum e W) (U+2) 6=1 ∧
    (((columnSum f U) 5=15 ∧ (columnSum b B) 6=0 ∧ (columnSum f U) 6=backCarry (columnSum b B) U 7 ∧
       (columnSum f U) 6≤1 ∧ (columnSum a V) 6=(columnSum f U) 6+6 ∧ (columnSum e W) 6=(columnSum f U) 6+11) ∨
     ((columnSum f U) 5=6 ∧ (columnSum b B) 6=9 ∧ backCarry (columnSum b B) U 6=1 ∧
       (columnSum f U) 6=9 ∧ (columnSum a V) 6=15+backCarry (columnSum f U) U 6 ∧
       (columnSum e W) 6=11+backCarry (columnSum f U) U 6)))) ∧
                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →
                    columnSum f U 5 = 6 →
                    (((columnSum k K) 6=9 ∧ (columnSum j J) 6=9 ∧ (columnSum c C) 6=9 ∧ (columnSum b B) 6=9 ∧ (columnSum f U) 6=9 ∧
      carry (columnSum k K) 7=1 ∧ carry (columnSum j J) 7=0 ∧ carry (columnSum c C) 7=1 ∧ carry (columnSum b B) 7=0 ∧
      backCarry (columnSum k K) (N+1) 7=0 ∧ backCarry (columnSum j J) (N+1) 7=1 ∧
      backCarry (columnSum c C) (N+1) 7=0 ∧ backCarry (columnSum b B) (N+1) 7=1) ∧
    carry (columnSum m N) 8=backCarry (columnSum m N) N 7 ∧
    (((columnSum m N) 7=1+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=4) ∨
     ((columnSum m N) 7=2+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=5) ∨
     ((columnSum m N) 7=3+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=6) ∨
     ((columnSum m N) 7=6+9*carry (columnSum m N) 8 ∧ (columnSum k K) 7=9)) ∧
    (columnSum m N) 7 ≠ 0 ∧ (columnSum m N) 7 ≠ 9 ∧
    ((columnSum k K) 7=9 →
      (columnSum m N) 7=6+9*carry (columnSum m N) 8 ∧ (columnSum j J) 7=9 ∧ (columnSum c C) 7=9 ∧ (columnSum b B) 7=9 ∧ (columnSum f U) 7=9 ∧
      carry (columnSum k K) 8=1 ∧ carry (columnSum j J) 8=0 ∧ carry (columnSum c C) 8=1 ∧ carry (columnSum b B) 8=0 ∧
      backCarry (columnSum k K) (N+1) 8=0 ∧ backCarry (columnSum j J) (N+1) 8=1 ∧
      backCarry (columnSum c C) (N+1) 8=0 ∧ backCarry (columnSum b B) (N+1) 8=1) ∧
                    (∃ matchedStop, 7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop → (columnSum k K) matchedColumn=9) ∧
      (∀ matchedCount, 7+matchedCount≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=6) ∧
        (columnSum m N) (6+matchedCount)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount+9*carry (columnSum m N) (7+matchedCount) ∧
        backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)) ∧
      (∀ matchedHalf, N=2*matchedHalf → matchedStop≤matchedHalf)) ∧
                    (∃ matchedStop, ((7≤matchedStop ∧ matchedStop≤N-5 ∧ (columnSum k K) matchedStop≠9 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop → (columnSum k K) matchedColumn=9) ∧
      (∀ matchedCount, 7+matchedCount≤matchedStop →
        (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=3 ∨ P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount=6) ∧
        (columnSum m N) (6+matchedCount)=P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase matchedCount+9*carry (columnSum m N) (7+matchedCount) ∧
        backCarry (columnSum m N) N (6+matchedCount)=carry (columnSum m N) (7+matchedCount)) ∧
      (∀ matchedHalf, N=2*matchedHalf → matchedStop≤matchedHalf)) ∧
      matchedStop<N-5 ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn≤matchedStop →
        carry (columnSum k K) matchedColumn=1 ∧ carry (columnSum j J) matchedColumn=0 ∧ carry (columnSum c C) matchedColumn=1 ∧ carry (columnSum b B) matchedColumn=0 ∧
  backCarry (columnSum k K) (N+1) matchedColumn=0 ∧ backCarry (columnSum j J) (N+1) matchedColumn=1 ∧
  backCarry (columnSum c C) (N+1) matchedColumn=0 ∧ backCarry (columnSum b B) (N+1) matchedColumn=1) ∧
      (∀ matchedColumn, 7≤matchedColumn → matchedColumn<matchedStop →
        (columnSum k K) matchedColumn=9 ∧ (columnSum j J) matchedColumn=9 ∧ (columnSum c C) matchedColumn=9 ∧ (columnSum b B) matchedColumn=9 ∧ (columnSum f U) matchedColumn=9) ∧
      ((columnSum k K) matchedStop=4 ∨ (columnSum k K) matchedStop=5 ∨ (columnSum k K) matchedStop=6) ∧
      ((((columnSum k K) matchedStop)=4 ∧ ((columnSum j J) matchedStop)=9 ∧ ((columnSum c C) matchedStop)=9 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=0 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=4 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=4 ∧ ((columnSum b B) matchedStop)=10 ∧ ((columnSum f U) matchedStop)=(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=5 ∧ ((columnSum j J) matchedStop)=12 ∧ ((columnSum c C) matchedStop)=5 ∧ ((columnSum b B) matchedStop)=11+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=2+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=13 ∧ ((columnSum c C) matchedStop)=6 ∧ ((columnSum b B) matchedStop)=13+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=6+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=13 ∧ ((columnSum c C) matchedStop)=7 ∧ ((columnSum b B) matchedStop)=15+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=10+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=14 ∧ ((columnSum c C) matchedStop)=8 ∧ ((columnSum b B) matchedStop)=17+(backCarry (columnSum c C) (N+1) (matchedStop+1)) ∧ ((columnSum f U) matchedStop)=14+2*(backCarry (columnSum c C) (N+1) (matchedStop+1))+(backCarry (columnSum b B) (N+1) (matchedStop+1)) ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=0 ∧ (carry (columnSum b B) (matchedStop+1))=1 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=0) ∨
        (((columnSum k K) matchedStop)=6 ∧ ((columnSum j J) matchedStop)=14 ∧ ((columnSum c C) matchedStop)=9 ∧ ((columnSum b B) matchedStop)=9 ∧ ((columnSum f U) matchedStop)=9 ∧
    (carry (columnSum k K) (matchedStop+1))=0 ∧ (carry (columnSum j J) (matchedStop+1))=1 ∧ (carry (columnSum c C) (matchedStop+1))=1 ∧ (carry (columnSum b B) (matchedStop+1))=0 ∧
    (backCarry (columnSum k K) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum j J) (N+1) (matchedStop+1))=1 ∧ (backCarry (columnSum c C) (N+1) (matchedStop+1))=0 ∧ (backCarry (columnSum b B) (N+1) (matchedStop+1))=1)) ∧
      (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3 →
        (((columnSum m N) matchedStop=1+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=4) ∨
     ((columnSum m N) matchedStop=2+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=5) ∨
     ((columnSum m N) matchedStop=3+9*carry (columnSum m N) (matchedStop+1) ∧ (columnSum k K) matchedStop=6)) ∧
    carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop) ∧
      (P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=6 →
        ((columnSum m N) matchedStop=0 ∧ (columnSum k K) matchedStop=6 ∧ backCarry (columnSum m N) N matchedStop=0 ∧ carry (columnSum m N) (matchedStop+1)=0) ∨
    ((columnSum m N) matchedStop=9 ∧ carry (columnSum m N) matchedStop=1 ∧ carry (columnSum m N) (matchedStop+1)=1 ∧
      ((backCarry (columnSum m N) N matchedStop=0 ∧ (columnSum k K) matchedStop=5 ∧ backCarry (columnSum m N) N (matchedStop+1)=0) ∨
       (backCarry (columnSum m N) N matchedStop=1 ∧ (columnSum k K) matchedStop=6 ∧ backCarry (columnSum m N) N (matchedStop+1)=1))))) ∧ 2*matchedStop≤N)))))) := by
  have hCurrent :=
    ActualElevenOlderThirdGroupThreeMatchedNinePhase.actual196_older_third_group3_matched_nine_phase
      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  have hBase := hCurrent.1.1
  have hUB : U = B := hBase.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2.2.2.2.2.2.2.1
  have hBC : B = C := hBase.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2.2.2.1
  have hBZero : carry (columnSum b B) B = 0 := hBase.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hCZero : carry (columnSum c C) C = 0 := hBase.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1.2.2.2.2.1
  refine ⟨hCurrent, ?_⟩
  intro hr6 hD5 hThird
  obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,
    hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,
    w, Q, hWRecord, hExtra⟩ := hCurrent.2 hr6 hD5 hThird
  refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,
    hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,
    w, Q, hWRecord, ?_⟩
  intro hM11
  obtain ⟨x, T, hx, hT12, hXW, hPred, hSix, hFive,
    hPairs, hXGrow, hQT, hClocks, hNT, hLT, hForbidden, hSurvives,
    hUniform, hExistingFifteen, hSeventh, hPhaseExisting⟩ := hExtra hM11
  refine ⟨x, T, hx, hT12, hXW, hPred, hSix, hFive, hPairs, hXGrow,
    hQT, hClocks, hNT, hLT, hForbidden, hSurvives,
    hUniform, hExistingFifteen, hSeventh, ?_⟩
  intro hGroup hF6
  obtain ⟨matchedStop, hMatched⟩ := hPhaseExisting hGroup hF6
  have hM6 : columnSum m N 6 = 3 ∨ columnSum m N 6 = 12 :=
    (hSeventh hGroup).1 hF6
  obtain ⟨hj, hk, hJCWidth, hKJWidth, _hJPrefix, _hKPrefix,
    hJZero, hKZero, hK5, hKLow, hJLow, hCLow, hBLow,
    hJBack, hSixCases⟩ := hRows
  obtain ⟨hm, hKN, hLN, hN13, _hL17, _hOldMPrefix, hMGrow,
    hMK, _hMMatch, hMFive, hMLowMatch, _hMCases⟩ := hM
  have hFutureCuts :
      backCarry (columnSum k K) K 6 = 0 ∧
      backCarry (columnSum c C) C 6 = 0 ∧
      backCarry (columnSum b B) B 6 = 1 := by
    rcases hSixCases with hSix | hFifteen
    · obtain ⟨_hF5, _hJ5, _hC5, _hB5, hKBack, hCBack, hBBack⟩ := hSix
      exact ⟨hKBack, hCBack, hBBack⟩
    · exact False.elim ((by decide : (15 : Nat) ≠ 6)
        (hFifteen.1.symm.trans hF6))
  have hJN : J = N+1 := by omega
  have hCN : C = N+1 := by omega
  have hBN : B = N+1 := by omega
  have hUN : U = N+1 := by omega
  obtain ⟨z, D, hz, _hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  have hLD : L = D :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) d z L D hd hz).1
  have ht27 : 27 ≤ t := by omega
  have hKJMap := same_actual_adjacent_columns t 7 k j K J
    (by omega) (by decide) hk hj
  have hJCMap := same_actual_adjacent_columns t 6 j c J C
    (by omega) (by decide) hj hc
  have hCBMap := same_actual_adjacent_columns t 5 c b C B
    (by omega) (by decide) hc hb
  have hBFMap := same_actual_adjacent_columns t 4 b f B U
    (by omega) (by decide) hb hf
  have hmAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-8)) m N hm
  have hkAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-7)) k K hk
  have hjAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-6)) j J hj
  have hcAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-5)) c C hc
  have hbAdm := NormalizationBridge.canonical_admissible
    (orbit 196 (t-4)) b B hb
  have hkN : Admissible (N+1) (columnSum k K) := by
    simpa only [hKN] using hkAdm
  have hjN : Admissible (N+1) (columnSum j J) := by
    simpa only [hJN] using hjAdm
  have hcN : Admissible (N+1) (columnSum c C) := by
    simpa only [hCN] using hcAdm
  have hbN : Admissible (N+1) (columnSum b B) := by
    simpa only [hBN] using hbAdm
  have hKZeroN : carry (columnSum k K) (N+1) = 0 := by
    simpa only [hKN] using hKZero
  have hJZeroN : carry (columnSum j J) (N+1) = 0 := by
    simpa only [hJN] using hJZero
  have hCZeroN : carry (columnSum c C) (N+1) = 0 := by
    simpa only [hCN] using hCZero
  have hBZeroN : carry (columnSum b B) (N+1) = 0 := by
    simpa only [hBN] using hBZero
  have hMKAt (i : Nat) (hi : i < N+1) :
      nextColumns (columnSum m N) N i = columnSum k K i :=
    hMK i (by omega)
  have hKJAt (i : Nat) (hi : i < N+1) :
      nextColumns (columnSum k K) (N+1) i = columnSum j J i := by
    simpa only [hKN] using hKJMap i (by omega)
  have hJCAt (i : Nat) (hi : i < N+1) :
      nextColumns (columnSum j J) (N+1) i = columnSum c C i := by
    simpa only [hJN] using hJCMap i (by omega)
  have hCBAt (i : Nat) (hi : i < N+1) :
      nextColumns (columnSum c C) (N+1) i = columnSum b B i := by
    simpa only [hCN] using hCBMap i (by omega)
  have hBFAt (i : Nat) (hi : i < N+1) :
      nextColumns (columnSum b B) (N+1) i = columnSum f U i := by
    simpa only [hBN] using hBFMap i (by omega)
  have hKBackN : backCarry (columnSum k K) (N+1) 6 = 0 := by
    simpa only [hKN] using hFutureCuts.1
  have hJBackN : backCarry (columnSum j J) (N+1) 6 = 1 := by
    simpa only [hJN] using hJBack
  have hCBackN : backCarry (columnSum c C) (N+1) 6 = 0 := by
    simpa only [hCN] using hFutureCuts.2.1
  have hBBackN : backCarry (columnSum b B) (N+1) 6 = 1 := by
    simpa only [hBN] using hFutureCuts.2.2
  have hWrapped :=
    ResidualThirdMatchedNineMidpoint.physical_matched_nine_first_exit_midpoint
      (columnSum m N) (columnSum k K) (columnSum j J)
      (columnSum c C) (columnSum b B) (columnSum f U) N
      (backCarry (columnSum m N) N 5)
      hmAdm hkN hjN hcN hbN (by omega)
      hMGrow hKZeroN hJZeroN hCZeroN hBZeroN
      hMKAt hKJAt hJCAt hCBAt hBFAt
      hMFive hMLowMatch hKLow hJLow hCLow hBLow
      hKBackN hJBackN hCBackN hBBackN hM6 hN13 hK5
  have hRich := hWrapped.1
  obtain ⟨cut, hCut, hExit⟩ := hRich.2.2
  have hSame : cut = matchedStop := by
    by_cases hEarlier : cut < matchedStop
    · exact False.elim
        (hCut.2.2.1 (hMatched.2.2.2.1 cut hCut.1 hEarlier))
    · by_cases hLater : matchedStop < cut
      · exact False.elim
          (hMatched.2.2.1 (hCut.2.2.2.1 matchedStop hMatched.1 hLater))
      · omega
  subst cut
  have hMid : 2*matchedStop ≤ N :=
    hWrapped.2 matchedStop hExit.1 hMatched.2.2.1 hMatched.2.2.2.1
  exact ⟨hRich.1, ⟨matchedStop, hMatched⟩, matchedStop, ⟨hMatched, hExit⟩, hMid⟩

#print axioms actual196_older_third_group3_matched_nine_exit
end P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit
