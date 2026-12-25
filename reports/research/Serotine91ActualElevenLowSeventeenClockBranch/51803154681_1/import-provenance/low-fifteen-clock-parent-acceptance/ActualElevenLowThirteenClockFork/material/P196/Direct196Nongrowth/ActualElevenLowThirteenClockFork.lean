import P196.Direct196Nongrowth.ActualElevenLowTwelveClockFork
import P196.Direct196Nongrowth.ElevenLowFifthForkHistory

/-!
Extend the SAME twelve-bit fork by one earlier canonical row.
Complementary complete carries make total width M+7 in both branches.
The entire parent conclusion and both thirteen-bit alternatives remain.
-/
namespace P196.Direct196Nongrowth.ActualElevenLowThirteenClockFork
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem checked_previous_targets :
    ElevenLowFourthForkHistory.secondPairs.all
      (fun p => decide (p.2 ∈ ElevenLowFifthForkHistory.targets)) = true := by
  decide

theorem actual196_low_thirteen_clock_fork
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

    ((((((((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
            carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,0,1,0,1,0,1,0,0,1,1,1]))) := by
  have hparent := ActualElevenLowTwelveClockFork.actual196_low_twelve_clock_fork
    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  refine ⟨hparent,?_⟩
  intro hf7
  obtain ⟨q,x,z,y,p,k,j,Q,X,Z,Y,P,K,J,hq,hx,hz,hy,hp,hk,hj,
    hQ8,hX9,_hZ9,_hY10,_hP10,_hK10,_hJ10,_hXZ,_hPY,_hYZ,_hJK,_hKP,hLX,
    _hfirst,hsecond,_hyp,_hpp,_hkp,_hjp,_hx0,_hz1,_hy0,_hp1,_hk0,_hj1,hfork⟩ :=
    hparent.2 hf7
  obtain ⟨boundDigits,N,hbound,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) d boundDigits L N hd hbound).1
  have ht23 : 23 ≤ t := by omega
  obtain ⟨m,M,hm⟩ := canonical_exists (orbit 196 (t-13)) (orbit_positive 196 (by decide) _)
  have hmt : Canonical (orbit 196 ((t-12)-1)) m M := by
    simpa only [show (t-12)-1 = t-13 by omega] using hm
  have hqtarget : wordPrefix (columnSum q Q) 5 ∈ ElevenLowFifthForkHistory.targets :=
    of_decide_eq_true ((List.all_eq_true.mp checked_previous_targets)
      (wordPrefix (columnSum x X) 5,wordPrefix (columnSum q Q) 5) hsecond)
  obtain ⟨_hM6,hpair,hsum,hQM,hnewcases⟩ :=
    ElevenLowFifthForkHistory.numeric_complementary_carries
      196 (t-12) (by decide) (by omega) m q M Q hmt hq (by omega) hqtarget
  have hLQ : L = Q+6+carry (columnSum q Q) Q := by
    rcases hfork with ⟨_,hc0,_,hLQ,_⟩ | ⟨_,hc1,_,hLQ,_⟩ <;> omega
  have hLM : L = M+7 := by omega
  have hM8 : 8 ≤ M := by omega
  refine ⟨m,q,x,z,y,p,k,j,M,Q,X,Z,Y,P,K,J,hm,hq,hx,hz,hy,hp,hk,hj,
    hM8,hLM,hpair,hsum,?_⟩
  rcases hfork with ⟨hq4,hq0,_hXQ,_hLQ,hclock12⟩ | ⟨hq17,hq1,_hXQ,_hLQ,hclock12⟩
  · have hm1 : carry (columnSum m M) M = 1 := by omega
    have hm13 : columnSum m M 0 = 13 := by
      rcases hnewcases with ⟨_,hhead,_,_,_⟩ | ⟨hbad,_,_,_,_⟩
      · exact hhead
      · omega
    refine Or.inl ⟨hq4,hm13,hm1,hq0,?_⟩
    change carry (columnSum m M) M ::
      [carry (columnSum q Q) Q,carry (columnSum x X) X,
        carry (columnSum z Z) Z,carry (columnSum y Y) Y,
        carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
        carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,0,1,0,1,0,0,1,1,1]
    rw [hm1,hclock12]
  · have hm0 : carry (columnSum m M) M = 0 := by omega
    have hm8 : columnSum m M 0 = 8 := by
      rcases hnewcases with ⟨hbad,_,_,_,_⟩ | ⟨_,hhead,_,_,_⟩
      · omega
      · exact hhead
    refine Or.inr ⟨hq17,hm8,hm0,hq1,?_⟩
    change carry (columnSum m M) M ::
      [carry (columnSum q Q) Q,carry (columnSum x X) X,
        carry (columnSum z Z) Z,carry (columnSum y Y) Y,
        carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
        carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,0,1,0,1,0,1,0,0,1,1,1]
    rw [hm0,hclock12]

#print axioms actual196_low_thirteen_clock_fork

end P196.Direct196Nongrowth.ActualElevenLowThirteenClockFork
