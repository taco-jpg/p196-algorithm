import P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory
import P196.Direct196Nongrowth.Actual196NineColumnImageExclusion

/-!
SOURCE_ONLY_UNCOMPILED.
This preserves the complete original24 caller and every retained SAME J/K/M/S/V/W/X record.
Only the existing t-12 X record is strengthened, using its already-retained canonical
witness and width12. The actual196 forbidden-nine supplier is reused without a
new predecessor construction, caller premise, finite census or history proof.
-/
namespace P196.Direct196Nongrowth.ActualElevenOlderThirdNinePrefixExclusion
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory
open P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail
open P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory

theorem actual196_older_third_nine_prefix_excluded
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
    ((((((((((((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
                  (Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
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
                  N = T+1 ∧ L = T+5) ∧
                  [columnSum x T 0,columnSum x T 1,columnSum x T 2,columnSum x T 3,columnSum x T 4,columnSum x T 5,columnSum x T 6,columnSum x T 7,columnSum x T 8] ≠ [10,5,12,11,4,9,13,5,0] ∧
                  ([columnSum x T 0,columnSum x T 1,columnSum x T 2,columnSum x T 3,columnSum x T 4,columnSum x T 5,columnSum x T 6,columnSum x T 7] = [10,5,12,11,4,9,13,5] → 0 < columnSum x T 8))) := by
  have hParent :=
    P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history
      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  refine ⟨hParent.1, ?_⟩
  intro hr6 hD5 hThird
  obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,
    hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,
    w, Q, hWRecord, hX⟩ := hParent.2 hr6 hD5 hThird
  refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM,
    hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,
    w, Q, hWRecord, ?_⟩
  intro hM11
  obtain ⟨x, T, hXRecord⟩ := hX hM11
  have hNo :=
    P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded
      (t-12) x T hXRecord.1 (by
        have hT12 : 12 ≤ T := hXRecord.2.1
        omega)
  refine ⟨x, T, hXRecord, hNo, ?_⟩
  intro hEight
  rcases List.cons.inj hEight with ⟨h0, hEight⟩
  rcases List.cons.inj hEight with ⟨h1, hEight⟩
  rcases List.cons.inj hEight with ⟨h2, hEight⟩
  rcases List.cons.inj hEight with ⟨h3, hEight⟩
  rcases List.cons.inj hEight with ⟨h4, hEight⟩
  rcases List.cons.inj hEight with ⟨h5, hEight⟩
  rcases List.cons.inj hEight with ⟨h6, hEight⟩
  have h7 := (List.cons.inj hEight).1
  have hNe : columnSum x T 8 ≠ 0 := by
    intro hZero
    apply hNo
    rw [h0,h1,h2,h3,h4,h5,h6,h7,hZero]
  omega

#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdNinePrefixExclusion.actual196_older_third_nine_prefix_excluded
end P196.Direct196Nongrowth.ActualElevenOlderThirdNinePrefixExclusion
