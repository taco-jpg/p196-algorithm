import P196.Direct196Nongrowth.ActualElevenUniqueLowGrowth
import P196.Direct196Nongrowth.ElevenLowForcedGrowthHistory

/-!
The complete unique-low history remains the first conjunct.
Two constructed SAME earlier canonical rows force clock10100111 in its low branch.
No age or additional predecessor hypothesis is added.
-/
namespace P196.Direct196Nongrowth.ActualElevenLowClock10100111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem odd_fifth_width_ten (q : Nat → Nat) (P : Nat)
    (ha : Admissible P q) (hP : 9 ≤ P) (h4 : q 4 = 9) : 10 ≤ P := by
  by_cases h : P = 9
  · have heven := ha.2.2.2.2 4 (by omega) (by omega)
    rw [h4] at heven
    omega
  · omega


theorem actual196_low_clock10100111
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

    (((((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,1,0,0,1,1,1]) := by
  have hparent := ActualElevenUniqueLowGrowth.actual196_unique_low_growth
    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  refine ⟨hparent,?_⟩
  intro hf7
  obtain ⟨_hL14,j,J,hj,hJ10,_hCJ,hLJ,hjp,hj1,hclock6⟩ := hparent.2 hf7
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-6)
  have hJN : J = N :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-6)) j z J N hj hz).1
  have ht19 : 19 ≤ t := by omega
  obtain ⟨k,K,hk⟩ := canonical_exists (orbit 196 (t-7)) (orbit_positive 196 (by decide) _)
  have hkt : Canonical (orbit 196 ((t-6)-1)) k K := by
    simpa only [show (t-6)-1 = t-7 by omega] using hk
  obtain ⟨_hK6,hkp,hk0,hJK⟩ := ElevenLowForcedGrowthHistory.numeric_first_nongrowth
    196 (t-6) (by omega) k j K J hkt hj (by omega) hjp
  have hK10 : 10 ≤ K := by omega
  obtain ⟨p,P,hp⟩ := canonical_exists (orbit 196 (t-8)) (orbit_positive 196 (by decide) _)
  have hpt : Canonical (orbit 196 ((t-7)-1)) p P := by
    simpa only [show (t-7)-1 = t-8 by omega] using hp
  obtain ⟨_hP6,hpp,hp1,hKP⟩ := ElevenLowForcedGrowthHistory.numeric_second_growth
    196 (t-7) (by decide) (by omega) p k P K hpt hk (by omega) hkp
  have hP9 : 9 ≤ P := by omega
  have hp4 : columnSum p P 4 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 4 0) hpp
    change columnSum p P 4 = 9 at hx
    exact hx
  have hP10 := odd_fifth_width_ten (columnSum p P) P
    (NormalizationBridge.canonical_admissible (orbit 196 (t-8)) p P hp) hP9 hp4
  have hLP : L = P+5 := by omega
  have hclock8 :
      [carry (columnSum p P) P,carry (columnSum k K) K,carry (columnSum j J) J,
        carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
        carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,1,0,0,1,1,1] := by
    change carry (columnSum p P) P :: carry (columnSum k K) K ::
      [carry (columnSum j J) J,carry (columnSum c C) C,carry (columnSum b B) B,
        carry (columnSum f U) U,carry (columnSum a V) V,carry (columnSum e W) W] =
      [1,0,1,0,0,1,1,1]
    rw [hp1,hk0,hclock6]
  exact ⟨by omega,p,k,j,P,K,J,hp,hk,hj,hP10,hK10,hJ10,hJK,hKP,hLP,
    hpp,hkp,hjp,hp1,hk0,hj1,hclock8⟩

#print axioms actual196_low_clock10100111

end P196.Direct196Nongrowth.ActualElevenLowClock10100111
