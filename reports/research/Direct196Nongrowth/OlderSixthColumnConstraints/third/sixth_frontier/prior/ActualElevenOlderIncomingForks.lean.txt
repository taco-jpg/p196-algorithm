import P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111
import P196.Direct196Nongrowth.ElevenOlderIncomingBranches

/-!
Complete older incoming alternatives for current prefix[1,7,15,11,r],5<=r<=8.
The complete SAME six-row parent is preserved. Earlier rows are constructed,
not assumed. The two branches give clock100111 or clock10000111, respectively,
and both force current width at least13. Existing rank and fork proofs are reused.
This draft is contingent on the new parent originals and its own strict gate.
-/
namespace P196.Direct196Nongrowth.ActualElevenOlderIncomingForks
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem low_prefix_width_ten
    (q : Nat → Nat) (C : Nat) (ha : Admissible C q) (hC : 6 ≤ C)
    (hp : wordPrefix q 5 = [4,11,15,10,11]) : 10 ≤ C := by
  have h2 := congrArg (fun w : Word => w[2]!) hp
  have h3 := congrArg (fun w : Word => w[3]!) hp
  have h4 := congrArg (fun w : Word => w[4]!) hp
  change q 2 = 15 at h2
  change q 3 = 10 at h3
  change q 4 = 11 at h4
  by_cases hw : 10 ≤ C
  · exact hw
  · have hc : C = 6 ∨ C = 7 ∨ C = 8 ∨ C = 9 := by omega
    rcases hc with h6 | h7 | h8 | h9
    · have hs := ha.2.2.2.1 2 (by omega)
      have heq : q 2 = q 3 := by simpa only [h6] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have heq : q 2 = q 4 := by simpa only [h7] using hs
      omega
    · have hs := ha.2.2.2.1 3 (by omega)
      have heq : q 3 = q 4 := by simpa only [h8] using hs
      omega
    · have heven := ha.2.2.2.2 4 (by omega) (by omega)
      omega

private theorem checked_branch_rows :
    ActualElevenTwoRankRefinedClock00111.retainedTriples.all (fun p => decide
      ((p.1.getD 1 0 = 7 ∧ p.1.getD 2 0 = 4 ∧ p.2.2 = [4,11,15,10,11]) ∨
       (p.1.getD 1 0 = 16 ∧ p.1.getD 2 0 = 13 ∧
         (p.2.2 = [4,14,2,16,6] ∨ p.2.2 = [4,14,2,16,8])))) = true := by
  decide

theorem actual196_older_incoming_forks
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
    (((ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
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
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1]) := by
  have hparent :=
    ActualElevenTwoRankRefinedClock00111.actual196_incoming_clock00111_two_rank_refined
      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  have ⟨_hclock,holder,hLC,hclock5,_hquad⟩ := hparent.1
  have ⟨hC6,_hB6,_hUB,_hBC,_hc0,_hb0,_hf18,_hb9,_hc4,_holdTriple⟩ := holder
  have htriple := hparent.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-5)
  have hCN : C = N :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t-5)) c z C N hc hz).1
  have ht10 : 10 ≤ t := by omega
  obtain ⟨j,J,hj⟩ := canonical_exists (orbit 196 (t-6)) (orbit_positive 196 (by decide) _)
  have hjt : Canonical (orbit 196 ((t-5)-1)) j J := by
    simpa only [show (t-5)-1 = t-6 by omega] using hj
  have hbranch := of_decide_eq_true
    ((List.all_eq_true.mp checked_branch_rows)
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) htriple)
  change
    (columnSum f U 1 = 7 ∧ columnSum f U 2 = 4 ∧
      wordPrefix (columnSum c C) 5 = [4,11,15,10,11]) ∨
    (columnSum f U 1 = 16 ∧ columnSum f U 2 = 13 ∧
      (wordPrefix (columnSum c C) 5 = [4,14,2,16,6] ∨
       wordPrefix (columnSum c C) 5 = [4,14,2,16,8])) at hbranch
  rcases hbranch with ⟨hf1,hf2,hcp⟩ | ⟨hf1,hf2,hcp⟩
  · obtain ⟨_hJ6,hjp,hj1,hCJ⟩ := ElevenOlderIncomingBranches.numeric_after_three_growth
      196 (t-5) (by decide) (by omega) j c J C hjt hc hC6 hcp
    have hC10 := low_prefix_width_ten (columnSum c C) C
      (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc) hC6 hcp
    have hJ9 : 9 ≤ J := by omega
    have hLJ : L = J+4 := by omega
    have hclock6 :
        [carry (columnSum j J) J,carry (columnSum c C) C,
          carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,1,1] := by
      change carry (columnSum j J) J ::
        [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,1,1,1]
      rw [hj1,hclock5]
    exact ⟨hparent,by omega,j,J,hj,
      Or.inl ⟨hf1,hf2,hcp,hJ9,hCJ,hLJ,hjp,hj1,hclock6⟩⟩
  · obtain ⟨g,G,hg⟩ := canonical_exists (orbit 196 (t-7)) (orbit_positive 196 (by decide) _)
    obtain ⟨h,H,hh⟩ := canonical_exists (orbit 196 (t-8)) (orbit_positive 196 (by decide) _)
    have hgt : Canonical (orbit 196 ((t-6)-1)) g G := by
      simpa only [show (t-6)-1 = t-7 by omega] using hg
    have hht : Canonical (orbit 196 ((t-7)-1)) h H := by
      simpa only [show (t-7)-1 = t-8 by omega] using hh
    have hsteps :
        6 ≤ J ∧ 6 ≤ G ∧ C = J ∧ J = G ∧
        carry (columnSum j J) J = 0 ∧ carry (columnSum g G) G = 0 ∧
        wordPrefix (columnSum g G) 5 = [1,3,10,13,11] ∧
        ((wordPrefix (columnSum c C) 5 = [4,14,2,16,6] ∧
          wordPrefix (columnSum j J) 5 = [2,7,1,8,3]) ∨
         (wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
          wordPrefix (columnSum j J) 5 = [2,7,1,8,4])) := by
      rcases hcp with h6 | h8
      · obtain ⟨hJ6,hjp,hj0,hCJ⟩ := ElevenOlderIncomingBranches.numeric_forced_nongrowth
          196 (t-5) (by omega) j c J C hjt hc hC6
          [4,14,2,16,6] [2,7,1,8,3] (by decide) h6
        obtain ⟨hG6,hgp,hg0,hJG⟩ := ElevenOlderIncomingBranches.numeric_forced_nongrowth
          196 (t-6) (by omega) g j G J hgt hj hJ6
          [2,7,1,8,3] [1,3,10,13,11] (by decide) hjp
        exact ⟨hJ6,hG6,hCJ,hJG,hj0,hg0,hgp,Or.inl ⟨h6,hjp⟩⟩
      · obtain ⟨hJ6,hjp,hj0,hCJ⟩ := OlderFiveForcedHistory.numeric_forced_nongrowth
          196 (t-5) (by omega) j c J C hjt hc hC6
          [4,14,2,16,8] [2,7,1,8,4] (by decide) h8
        obtain ⟨hG6,hgp,hg0,hJG⟩ := OlderFiveForcedHistory.numeric_forced_nongrowth
          196 (t-6) (by omega) g j G J hgt hj hJ6
          [2,7,1,8,4] [1,3,10,13,11] (by decide) hjp
        exact ⟨hJ6,hG6,hCJ,hJG,hj0,hg0,hgp,Or.inr ⟨h8,hjp⟩⟩
    obtain ⟨hJ6,hG6,hCJ,hJG,hj0,hg0,hgp,hcoupled⟩ := hsteps
    obtain ⟨hH9,hhp,hh1,hGH⟩ := OldestFiveIncomingFork.numeric_predecessor
      196 (t-7) (by omega) h g H G hht hg hG6 hgp
    have hLH : L = H+4 := by omega
    have hclock8 :
        [carry (columnSum h H) H,carry (columnSum g G) G,carry (columnSum j J) J,
          carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1] := by
      change carry (columnSum h H) H :: carry (columnSum g G) G ::
        carry (columnSum j J) J ::
        [carry (columnSum c C) C,carry (columnSum b B) B,carry (columnSum f U) U,
          carry (columnSum a V) V,carry (columnSum e W) W] = [1,0,0,0,0,1,1,1]
      rw [hh1,hg0,hj0,hclock5]
    exact ⟨hparent,by omega,j,J,hj,Or.inr
      ⟨g,h,G,H,hg,hh,hf1,hf2,hJ6,hG6,hH9,hCJ.symm,hJG.symm,hGH,hLH,
        hcoupled,hgp,hhp,hh1,hg0,hj0,hclock8⟩⟩

#print axioms actual196_older_incoming_forks

end P196.Direct196Nongrowth.ActualElevenOlderIncomingForks
