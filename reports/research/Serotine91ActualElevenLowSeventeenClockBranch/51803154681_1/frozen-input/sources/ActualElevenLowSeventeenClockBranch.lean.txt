import P196.Direct196Nongrowth.ActualElevenLowFifteenClockBranch
import P196.Direct196Nongrowth.ElevenLowThirteenBranchNextFork

/-!
Preserve the full fifteen-bit branch and SAME ten earlier witnesses.
Two additional actual rows retain a two-source outer-sixteen growth fork.
No new public age, first-hit, predecessor, or fifth-column premise.
-/
namespace P196.Direct196Nongrowth.ActualElevenLowSeventeenClockBranch
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_low_seventeen_clock_branch
    (t : Nat) (c b f a e d : Nat → Nat) (C B U V W L r : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :


    ((((((((((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
    (columnSum f U 1 = 7 →
      14 ≤ L ∧
      ∃ (j : Nat → Nat) (J : Nat),
        Canonical (orbit 196 (t-6)) j J ∧
        10 ≤ J ∧ C = J+1 ∧ L = J+4 ∧
        wordPrefix (columnSum j J) 5 = [13,7,8,2,9] ∧
        carry (columnSum j J) J = 1 ∧
        [carry (columnSum j J) J,carry (columnSum c C) C,
          carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,1,1])) ∧
    (columnSum f U 1 = 7 →
      15 ≤ L ∧
      ∃ (p k j : Nat → Nat) (P K J : Nat),
        Canonical (orbit 196 (t-8)) p P ∧
        Canonical (orbit 196 (t-7)) k K ∧
        Canonical (orbit 196 (t-6)) j J ∧
        10 ≤ P ∧ 10 ≤ K ∧ 10 ≤ J ∧ J = K ∧ K = P+1 ∧ L = P+5 ∧
        wordPrefix (columnSum p P) 5 = [15,7,6,4,9] ∧
        wordPrefix (columnSum k K) 5 = [6,13,13,10,14] ∧
        wordPrefix (columnSum j J) 5 = [13,7,8,2,9] ∧
        carry (columnSum p P) P = 1 ∧ carry (columnSum k K) K = 0 ∧
        carry (columnSum j J) J = 1 ∧
        [carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
          carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,1,0,0,1,1,1])) ∧
    (columnSum f U 1 = 7 →
      ∃ (z y p k j : Nat → Nat) (Z Y P K J : Nat),
        Canonical (orbit 196 (t-10)) z Z ∧
        Canonical (orbit 196 (t-9)) y Y ∧
        Canonical (orbit 196 (t-8)) p P ∧
        Canonical (orbit 196 (t-7)) k K ∧
        Canonical (orbit 196 (t-6)) j J ∧
        9 ≤ Z ∧ 10 ≤ Y ∧ 10 ≤ P ∧ 10 ≤ K ∧ 10 ≤ J ∧
        P = Y ∧ Y = Z+1 ∧ J = K ∧ K = P+1 ∧ L = Z+6 ∧
        wordPrefix (columnSum z Z) 5 ∈ ElevenLowThirdGrowthHistory.growthSources ∧
        wordPrefix (columnSum y Y) 5 = [7,13,12,11,14] ∧
        wordPrefix (columnSum p P) 5 = [15,7,6,4,9] ∧
        wordPrefix (columnSum k K) 5 = [6,13,13,10,14] ∧
        wordPrefix (columnSum j J) 5 = [13,7,8,2,9] ∧
        carry (columnSum z Z) Z = 1 ∧ carry (columnSum y Y) Y = 0 ∧
        carry (columnSum p P) P = 1 ∧ carry (columnSum k K) K = 0 ∧
        carry (columnSum j J) J = 1 ∧
        [carry (columnSum z Z) Z,carry (columnSum y Y) Y,
          carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
          carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,1,0,1,0,0,1,1,1] ∧
        (columnSum z Z 4 = 9 → 10 ≤ Z ∧ 16 ≤ L))) ∧
    (columnSum f U 1 = 7 →
      ∃ (q x z y p k j : Nat → Nat) (Q X Z Y P K J : Nat),
        Canonical (orbit 196 (t-12)) q Q ∧
        Canonical (orbit 196 (t-11)) x X ∧
        Canonical (orbit 196 (t-10)) z Z ∧
        Canonical (orbit 196 (t-9)) y Y ∧
        Canonical (orbit 196 (t-8)) p P ∧
        Canonical (orbit 196 (t-7)) k K ∧
        Canonical (orbit 196 (t-6)) j J ∧
        8 ≤ Q ∧ 9 ≤ X ∧ 9 ≤ Z ∧ 10 ≤ Y ∧ 10 ≤ P ∧ 10 ≤ K ∧ 10 ≤ J ∧
        X = Z ∧ P = Y ∧ Y = Z+1 ∧ J = K ∧ K = P+1 ∧ L = X+6 ∧
        (wordPrefix (columnSum z Z) 5,wordPrefix (columnSum x X) 5) ∈
          ElevenLowFourthForkHistory.firstPairs ∧
        (wordPrefix (columnSum x X) 5,wordPrefix (columnSum q Q) 5) ∈
          ElevenLowFourthForkHistory.secondPairs ∧
        wordPrefix (columnSum y Y) 5 = [7,13,12,11,14] ∧
        wordPrefix (columnSum p P) 5 = [15,7,6,4,9] ∧
        wordPrefix (columnSum k K) 5 = [6,13,13,10,14] ∧
        wordPrefix (columnSum j J) 5 = [13,7,8,2,9] ∧
        carry (columnSum x X) X = 0 ∧ carry (columnSum z Z) Z = 1 ∧
        carry (columnSum y Y) Y = 0 ∧ carry (columnSum p P) P = 1 ∧
        carry (columnSum k K) K = 0 ∧ carry (columnSum j J) J = 1 ∧
        ((columnSum q Q 0 = 4 ∧ carry (columnSum q Q) Q = 0 ∧
          X = Q ∧ L = Q+6 ∧
          [carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] =
            [0,0,1,0,1,0,1,0,0,1,1,1]) ∨
         (columnSum q Q 0 = 17 ∧ carry (columnSum q Q) Q = 1 ∧
          X = Q+1 ∧ L = Q+7 ∧
          [carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] =
            [1,0,1,0,1,0,1,0,0,1,1,1])))) ∧
    (columnSum f U 1 = 7 →
      ∃ (m q x z y p k j : Nat → Nat) (M Q X Z Y P K J : Nat),
        Canonical (orbit 196 (t-13)) m M ∧
        Canonical (orbit 196 (t-12)) q Q ∧
        Canonical (orbit 196 (t-11)) x X ∧
        Canonical (orbit 196 (t-10)) z Z ∧
        Canonical (orbit 196 (t-9)) y Y ∧
        Canonical (orbit 196 (t-8)) p P ∧
        Canonical (orbit 196 (t-7)) k K ∧
        Canonical (orbit 196 (t-6)) j J ∧
        8 ≤ M ∧ L = M+7 ∧
        (wordPrefix (columnSum q Q) 5,wordPrefix (columnSum m M) 5) ∈
          ElevenLowFifthForkHistory.remainingPairs ∧
        carry (columnSum m M) M + carry (columnSum q Q) Q = 1 ∧
        ((columnSum q Q 0 = 4 ∧ columnSum m M 0 = 13 ∧
          carry (columnSum m M) M = 1 ∧ carry (columnSum q Q) Q = 0 ∧
          [carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,0,1,0,1,0,0,1,1,1]) ∨
         (columnSum q Q 0 = 17 ∧ columnSum m M 0 = 8 ∧
          carry (columnSum m M) M = 0 ∧ carry (columnSum q Q) Q = 1 ∧
          [carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,0,1,0,1,0,1,0,0,1,1,1])))) ∧
    (columnSum f U 1 = 7 →
      ∃ (m q x z y p k j : Nat → Nat) (M Q X Z Y P K J : Nat),
        Canonical (orbit 196 (t-13)) m M ∧
        Canonical (orbit 196 (t-12)) q Q ∧
        Canonical (orbit 196 (t-11)) x X ∧
        Canonical (orbit 196 (t-10)) z Z ∧
        Canonical (orbit 196 (t-9)) y Y ∧
        Canonical (orbit 196 (t-8)) p P ∧
        Canonical (orbit 196 (t-7)) k K ∧
        Canonical (orbit 196 (t-6)) j J ∧
        8 ≤ M ∧ L = M+7 ∧
        (wordPrefix (columnSum q Q) 5,wordPrefix (columnSum m M) 5) ∈
          ElevenLowFifthForkHistory.remainingPairs ∧
        carry (columnSum m M) M + carry (columnSum q Q) Q = 1 ∧
        ((columnSum q Q 0 = 4 ∧ columnSum m M 0 = 13 ∧
          carry (columnSum m M) M = 1 ∧ carry (columnSum q Q) Q = 0 ∧
          [carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,0,1,0,1,0,0,1,1,1]) ∨
         (columnSum q Q 0 = 17 ∧ columnSum m M 0 = 8 ∧
          carry (columnSum m M) M = 0 ∧ carry (columnSum q Q) Q = 1 ∧
          [carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,0,1,0,1,0,1,0,0,1,1,1])) ∧
        (columnSum q Q 0 = 4 →
          18 ≤ L ∧
          ∃ (v u : Nat → Nat) (F E : Nat),
            Canonical (orbit 196 (t-15)) v F ∧
            Canonical (orbit 196 (t-14)) u E ∧
            10 ≤ F ∧ 11 ≤ E ∧ 11 ≤ M ∧ E = F+1 ∧ M = E ∧ L = F+8 ∧
            wordPrefix (columnSum v F) 5 = [15,8,14,17,9] ∧
            wordPrefix (columnSum u E) 5 = [6,14,13,13,7] ∧
            carry (columnSum v F) F = 1 ∧ carry (columnSum u E) E = 0 ∧
            [carry (columnSum v F) F,carry (columnSum u E) E,
              carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
              carry (columnSum z Z) Z,carry (columnSum y Y) Y,
              carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
              carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
              carry (columnSum a V) V,carry (columnSum e W) W] =
              [1,0,1,0,0,1,0,1,0,1,0,0,1,1,1]))) ∧
    (columnSum f U 1 = 7 →
      ∃ (m q x z y p k j : Nat → Nat) (M Q X Z Y P K J : Nat),
        Canonical (orbit 196 (t-13)) m M ∧
        Canonical (orbit 196 (t-12)) q Q ∧
        Canonical (orbit 196 (t-11)) x X ∧
        Canonical (orbit 196 (t-10)) z Z ∧
        Canonical (orbit 196 (t-9)) y Y ∧
        Canonical (orbit 196 (t-8)) p P ∧
        Canonical (orbit 196 (t-7)) k K ∧
        Canonical (orbit 196 (t-6)) j J ∧
        8 ≤ M ∧ L = M+7 ∧
        (wordPrefix (columnSum q Q) 5,wordPrefix (columnSum m M) 5) ∈
          ElevenLowFifthForkHistory.remainingPairs ∧
        carry (columnSum m M) M + carry (columnSum q Q) Q = 1 ∧
        ((columnSum q Q 0 = 4 ∧ columnSum m M 0 = 13 ∧
          carry (columnSum m M) M = 1 ∧ carry (columnSum q Q) Q = 0 ∧
          [carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,0,1,0,1,0,0,1,1,1]) ∨
         (columnSum q Q 0 = 17 ∧ columnSum m M 0 = 8 ∧
          carry (columnSum m M) M = 0 ∧ carry (columnSum q Q) Q = 1 ∧
          [carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
            carry (columnSum z Z) Z,carry (columnSum y Y) Y,
            carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
            carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
            carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,0,1,0,1,0,1,0,0,1,1,1])) ∧
        (columnSum q Q 0 = 4 →
          18 ≤ L ∧
          ∃ (v u : Nat → Nat) (F E : Nat),
            Canonical (orbit 196 (t-15)) v F ∧
            Canonical (orbit 196 (t-14)) u E ∧
            10 ≤ F ∧ 11 ≤ E ∧ 11 ≤ M ∧ E = F+1 ∧ M = E ∧ L = F+8 ∧
            wordPrefix (columnSum v F) 5 = [15,8,14,17,9] ∧
            wordPrefix (columnSum u E) 5 = [6,14,13,13,7] ∧
            carry (columnSum v F) F = 1 ∧ carry (columnSum u E) E = 0 ∧
            [carry (columnSum v F) F,carry (columnSum u E) E,
              carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
              carry (columnSum z Z) Z,carry (columnSum y Y) Y,
              carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
              carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
              carry (columnSum a V) V,carry (columnSum e W) W] =
              [1,0,1,0,0,1,0,1,0,1,0,0,1,1,1] ∧
            ∃ (n o : Nat → Nat) (N O : Nat),
              Canonical (orbit 196 (t-17)) n N ∧
              Canonical (orbit 196 (t-16)) o O ∧
              9 ≤ N ∧ 10 ≤ O ∧ O = N+1 ∧ F = O ∧ L = N+9 ∧
              wordPrefix (columnSum o O) 5 = [7,14,6,18,14] ∧
              wordPrefix (columnSum n N) 5 ∈ ElevenLowThirteenBranchNextFork.growthSources ∧
              carry (columnSum n N) N = 1 ∧ carry (columnSum o O) O = 0 ∧
              [carry (columnSum n N) N,carry (columnSum o O) O,
                carry (columnSum v F) F,carry (columnSum u E) E,
                carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
                carry (columnSum z Z) Z,carry (columnSum y Y) Y,
                carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
                carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
                carry (columnSum a V) V,carry (columnSum e W) W] =
                [1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,1,1])) := by
  have hparent := ActualElevenLowFifteenClockBranch.actual196_low_fifteen_clock_branch
    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  refine ⟨hparent,?_⟩
  intro hf7
  obtain ⟨m,q,x,z,y,p,k,j,M,Q,X,Z,Y,P,K,J,hm,hq,hx,hz,hy,hp,hk,hj,
    hM8,hLM,hpair,hsum,hcases,hbranch⟩ := hparent.2 hf7
  refine ⟨m,q,x,z,y,p,k,j,M,Q,X,Z,Y,P,K,J,hm,hq,hx,hz,hy,hp,hk,hj,
    hM8,hLM,hpair,hsum,hcases,?_⟩
  intro hq4
  obtain ⟨hL18,v,u,F,E,hv,hu,hF10,hE11,hM11,hEF,hME,hLF,hvp,hup,hv1,hu0,hclock15⟩ :=
    hbranch hq4
  refine ⟨hL18,v,u,F,E,hv,hu,hF10,hE11,hM11,hEF,hME,hLF,hvp,hup,hv1,hu0,hclock15,?_⟩
  obtain ⟨boundDigits,R,hbound,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLR : L = R :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) d boundDigits L R hd hbound).1
  have ht29 : 29 ≤ t := by omega
  obtain ⟨o,O,ho⟩ := canonical_exists (orbit 196 (t-16)) (orbit_positive 196 (by decide) _)
  have hot : Canonical (orbit 196 ((t-15)-1)) o O := by
    simpa only [show (t-15)-1 = t-16 by omega] using ho
  obtain ⟨_hO6,hop,ho0,hFO⟩ :=
    ElevenLowThirteenBranchNextFork.numeric_first_nongrowth
      196 (t-15) (by omega) o v O F hot hv (by omega) hvp
  have hO10 : 10 ≤ O := by omega
  obtain ⟨n,N,hn⟩ := canonical_exists (orbit 196 (t-17)) (orbit_positive 196 (by decide) _)
  have hnt : Canonical (orbit 196 ((t-16)-1)) n N := by
    simpa only [show (t-16)-1 = t-17 by omega] using hn
  obtain ⟨_hN6,hnp,hn1,hON⟩ :=
    ElevenLowThirteenBranchNextFork.numeric_second_growth
      196 (t-16) (by omega) n o N O hnt ho (by omega) hop
  refine ⟨n,o,N,O,hn,ho,by omega,hO10,hON,hFO,by omega,hop,hnp,hn1,ho0,?_⟩
  change carry (columnSum n N) N :: carry (columnSum o O) O ::
    [carry (columnSum v F) F,carry (columnSum u E) E,
      carry (columnSum m M) M,carry (columnSum q Q) Q,carry (columnSum x X) X,
      carry (columnSum z Z) Z,carry (columnSum y Y) Y,
      carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
      carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
      carry (columnSum a V) V,carry (columnSum e W) W] =
      [1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,1,1]
  rw [hn1,ho0,hclock15]

#print axioms actual196_low_seventeen_clock_branch

end P196.Direct196Nongrowth.ActualElevenLowSeventeenClockBranch
