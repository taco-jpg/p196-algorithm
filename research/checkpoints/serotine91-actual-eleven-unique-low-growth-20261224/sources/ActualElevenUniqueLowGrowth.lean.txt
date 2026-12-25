import P196.Direct196Nongrowth.ActualElevenOlderIncomingForks
import P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts

/-!
The existing complete incoming-fork conclusion is preserved verbatim.
The SAME low-branch predecessor is reduced to its unique remaining prefix.
Both new parent originals are required before this draft can be accepted.
-/
namespace P196.Direct196Nongrowth.ActualElevenUniqueLowGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem checked_growth_partition :
    ElevenOlderIncomingBranches.growthSources.all (fun w =>
      decide (w = [13,7,8,2,9] ∨ w ∈ ElevenOlderLowGrowthRankCuts.cutRoots)) = true := by
  decide

private theorem low_source_width_ten (q : Nat → Nat) (J : Nat)
    (ha : Admissible J q) (hJ : 9 ≤ J)
    (hp : wordPrefix q 5 = [13,7,8,2,9]) : 10 ≤ J := by
  have hq4 : q 4 = 9 := by
    have hx := congrArg (fun w : List Nat => w.getD 4 0) hp
    change q 4 = 9 at hx
    exact hx
  by_cases h : J = 9
  · have heven := ha.2.2.2.2 4 (by omega) (by omega)
    rw [hq4] at heven
    omega
  · omega


theorem actual196_unique_low_growth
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

    ((((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,1,1]) := by
  have hparent := ActualElevenOlderIncomingForks.actual196_older_incoming_forks
    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  refine ⟨hparent,?_⟩
  intro hf7
  obtain ⟨j,J,hj,hbranch⟩ := hparent.2.2
  rcases hbranch with hlow | hhigh
  · obtain ⟨_hf7,_hf4,_hcp,hJ9,hCJ,hLJ,hjp,hj1,hclock⟩ := hlow
    have hchoice := of_decide_eq_true
      ((List.all_eq_true.mp checked_growth_partition) (wordPrefix (columnSum j J) 5) hjp)
    have hprefix : wordPrefix (columnSum j J) 5 = [13,7,8,2,9] := by
      rcases hchoice with hsingle | hcut
      · exact hsingle
      · exact False.elim
          ((ElevenOlderLowGrowthRankCuts.actual196_no_cut_prefix
            (t-6) j J hj (by omega)) hcut)
    have hJ10 := low_source_width_ten (columnSum j J) J
      (NormalizationBridge.canonical_admissible (orbit 196 (t-6)) j J hj) hJ9 hprefix
    exact ⟨by omega,j,J,hj,hJ10,hCJ,hLJ,hprefix,hj1,hclock⟩
  · obtain ⟨g,h,G,H,_hg,_hh,hf16,_rest⟩ := hhigh
    omega

#print axioms actual196_unique_low_growth

end P196.Direct196Nongrowth.ActualElevenUniqueLowGrowth
