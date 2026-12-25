import P196.Direct196Nongrowth.ActualElevenOlderIncomingForks
import P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111

/-!
A high incoming branch cannot have the same c fifth coefficient equal to six.
One physical growth and four nongrowth transitions force the same f fifth
coefficient to ten, contradicting the accepted correlated incoming table.
The actual196 endpoint keeps the full accepted two-rank parent conclusion,
uses the six supplied canonical rows, and adds no public age or future premise.
This source is uncompiled until its original strict verification completes.
-/
namespace P196.Direct196Nongrowth.ElevenHighFifthCoupling
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem five_coordinates (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hx := congrArg (fun w : List Nat => w.getD 0 0) h
    change q 0 = a at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 1 0) h
    change q 1 = b at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 2 0) h
    change q 2 = c at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 3 0) h
    change q 3 = d at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 4 0) h
    change q 4 = e at hx
    exact hx

private theorem four_coordinates (q : Nat → Nat) (a b c d : Nat)
    (h : wordPrefix q 4 = [a,b,c,d]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d := by
  refine ⟨?_,?_,?_,?_⟩
  · have hx := congrArg (fun w : List Nat => w.getD 0 0) h
    change q 0 = a at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 1 0) h
    change q 1 = b at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 2 0) h
    change q 2 = c at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 3 0) h
    change q 3 = d at hx
    exact hx

theorem physical_high_six_excluded
    (h g j c b f : Nat → Nat) (H G : Nat)
    (hh : Admissible H h)
    (hg : Admissible G g) (hj : Admissible G j)
    (hc : Admissible G c) (hb : Admissible G b)
    (hH : 6 ≤ H) (hGH : G = H+1)
    (hh1 : carry h H = 1)
    (hg0 : carry g G = 0) (hj0 : carry j G = 0)
    (hc0 : carry c G = 0) (hb0 : carry b G = 0)
    (hhg : ∀ i, i < G → nextColumns h H i = g i)
    (hgj : ∀ i, i < G → nextColumns g G i = j i)
    (hjc : ∀ i, i < G → nextColumns j G i = c i)
    (hcb : ∀ i, i < G → nextColumns c G i = b i)
    (hbf : ∀ i, i < G → nextColumns b G i = f i)
    (hh4 : h 4 = 6 ∨ h 4 = 15)
    (hgp : wordPrefix g 5 = [1,3,10,13,11])
    (hjp : wordPrefix j 5 = [2,7,1,8,3])
    (hcp : wordPrefix c 5 = [4,14,2,16,6])
    (hbp : wordPrefix b 4 = [9,8,6,12])
    (hf4 : f 4 ≤ 9) : False := by
  obtain ⟨gv0,gv1,gv2,gv3,gv4⟩ := five_coordinates g 1 3 10 13 11 hgp
  obtain ⟨jv0,jv1,jv2,jv3,jv4⟩ := five_coordinates j 2 7 1 8 3 hjp
  obtain ⟨cv0,cv1,cv2,cv3,cv4⟩ := five_coordinates c 4 14 2 16 6 hcp
  obtain ⟨bv0,bv1,bv2,bv3⟩ := four_coordinates b 9 8 6 12 hbp
  have iG4 : G-1-4 = G-5 := by omega
  have iG5 : G-1-5 = G-6 := by omega
  have hb5le := carry_bounded h H hh.2.2.1 (H-5) (Nat.sub_le H 5)
  have hb4eq := (folded_carry_transition h H 4 (by omega) hh.2.2.2.1).2
  have iH4 : H-1-4 = H-5 := by omega
  rw [iH4] at hb4eq
  have h5 := next_column_overflow_interior h H 5
    (by decide) (by omega) hh.2.2.2.1 hh1
  have iH5 : H-5+1 = H-4 := by omega
  rw [hhg 5 (by omega),iH5] at h5
  have hcol5 := column_equation h 5
  have gfiveLower : 5 ≤ g 5 := by
    rcases hh4 with hv4 | hv4
    · rw [hv4] at hb4eq h5
      have hb4 : carry h (H-4) = 0 := by omega
      rw [hb4] at h5
      omega
    · rw [hv4] at hb4eq h5
      have hb4 : carry h (H-4) = 1 := by omega
      rw [hb4] at h5
      omega
  have gl4 : carry g 4 = 1 := by simp [carry,gv0,gv1,gv2,gv3]
  have gl5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    rw [gv4,gl4]
  have gb5le := carry_bounded g G hg.2.2.1 (G-5) (Nat.sub_le G 5)
  have gb6le := carry_bounded g G hg.2.2.1 (G-6) (Nat.sub_le G 6)
  have gb4eq := (folded_carry_transition g G 4 (by omega) hg.2.2.2.1).2
  rw [iG4,gv4] at gb4eq
  have gb4 : carry g (G-4) = 1 := by omega
  have g4 := next_column_no_overflow g G 4 (by omega) hg.2.2.2.1 hg0
  rw [hgj 4 (by omega),jv4,gv4,gl4,gl5,gb4,iG4] at g4
  have gb5 : carry g (G-5) = 0 := by omega
  have gb5eq := (folded_carry_transition g G 5 (by omega) hg.2.2.2.1).2
  rw [iG5,gb5] at gb5eq
  have gfive : g 5 + carry g (G-6) ≤ 9 := by omega
  have jl4 : carry j 4 = 0 := by simp [carry,jv0,jv1,jv2,jv3]
  have jl5 : carry j 5 = 0 := by
    change (j 4 + carry j 4) / 10 = 0
    rw [jv4,jl4]
  have jb5le := carry_bounded j G hj.2.2.1 (G-5) (Nat.sub_le G 5)
  have jb6le := carry_bounded j G hj.2.2.1 (G-6) (Nat.sub_le G 6)
  have jb4eq := (folded_carry_transition j G 4 (by omega) hj.2.2.2.1).2
  rw [iG4,jv4] at jb4eq
  have jb4 : carry j (G-4) = 0 := by omega
  have j4 := next_column_no_overflow j G 4 (by omega) hj.2.2.2.1 hj0
  rw [hjc 4 (by omega),cv4,jv4,jl4,jl5,jb4,iG4] at j4
  have jb5 : carry j (G-5) = 0 := by omega
  have jb5eq := (folded_carry_transition j G 5 (by omega) hj.2.2.2.1).2
  rw [iG5,jb5] at jb5eq
  have jfive : j 5 + carry j (G-6) ≤ 9 := by omega
  have g5 := next_column_no_overflow g G 5 (by omega) hg.2.2.2.1 hg0
  rw [hgj 5 (by omega),gl5,gb5,iG5] at g5
  have gv5 : g 5 = 9 := by
    by_cases hsmall : g 5 ≤ 8
    · have gl6 : carry g 6 = 0 := by
        change (g 5 + carry g 5) / 10 = 0
        rw [gl5]
        omega
      rw [gl6] at g5
      omega
    · omega
  have gb6 : carry g (G-6) = 0 := by omega
  have gl6 : carry g 6 = 1 := by
    change (g 5 + carry g 5) / 10 = 1
    rw [gv5,gl5]
  rw [gv5,gb6,gl6] at g5
  have jv5 : j 5 = 9 := by omega
  have jb6 : carry j (G-6) = 0 := by omega
  have jl6 : carry j 6 = 0 := by
    change (j 5 + carry j 5) / 10 = 0
    rw [jv5,jl5]
  have j5 := next_column_no_overflow j G 5 (by omega) hj.2.2.2.1 hj0
  rw [hjc 5 (by omega),jv5,jl5,jl6,jb5,iG5,jb6] at j5
  have cv5 : c 5 = 18 := by omega
  have cl4 : carry c 4 = 1 := by simp [carry,cv0,cv1,cv2,cv3]
  have cl5 : carry c 5 = 0 := by
    change (c 4 + carry c 4) / 10 = 0
    rw [cv4,cl4]
  have cl6 : carry c 6 = 1 := by
    change (c 5 + carry c 5) / 10 = 1
    rw [cv5,cl5]
  have cb6le := carry_bounded c G hc.2.2.1 (G-6) (Nat.sub_le G 6)
  have cb5eq := (folded_carry_transition c G 5 (by omega) hc.2.2.2.1).2
  rw [iG5,cv5] at cb5eq
  have cb5 : carry c (G-5) = 1 := by omega
  have cb4eq := (folded_carry_transition c G 4 (by omega) hc.2.2.2.1).2
  rw [iG4,cv4,cb5] at cb4eq
  have cb4 : carry c (G-4) = 0 := by omega
  have c4 := next_column_no_overflow c G 4 (by omega) hc.2.2.2.1 hc0
  rw [hcb 4 (by omega),cv4,cl4,cl5,cb4,iG4,cb5] at c4
  have bv4 : b 4 = 14 := by omega
  have c5 := next_column_no_overflow c G 5 (by omega) hc.2.2.2.1 hc0
  rw [hcb 5 (by omega),cv5,cl5,cl6,cb5,iG5] at c5
  have bfive : 16 ≤ b 5 := by omega
  have bfivele := hb.2.2.1 5 (by omega)
  have bl4 : carry b 4 = 1 := by simp [carry,bv0,bv1,bv2,bv3]
  have bl5 : carry b 5 = 1 := by
    change (b 4 + carry b 4) / 10 = 1
    rw [bv4,bl4]
  have bb6le := carry_bounded b G hb.2.2.1 (G-6) (Nat.sub_le G 6)
  have bb5eq := (folded_carry_transition b G 5 (by omega) hb.2.2.2.1).2
  rw [iG5] at bb5eq
  have bb5 : carry b (G-5) = 1 := by omega
  have bb4eq := (folded_carry_transition b G 4 (by omega) hb.2.2.2.1).2
  rw [iG4,bv4,bb5] at bb4eq
  have bb4 : carry b (G-4) = 1 := by omega
  have b4 := next_column_no_overflow b G 4 (by omega) hb.2.2.2.1 hb0
  rw [hbf 4 (by omega),bv4,bl4,bl5,bb4,iG4,bb5] at b4
  omega

private theorem checked_oldest_fifth :
    OldestFiveIncomingFork.forkSources.all
      (fun w => decide (w.getD 4 0 = 6 ∨ w.getD 4 0 = 15)) = true := by
  decide

private theorem checked_six_branch :
    ActualElevenTwoRankRefinedClock00111.retainedTriples.all
      (fun p => decide (p.2.2.getD 4 0 = 6 →
        [p.2.1.getD 0 0,p.2.1.getD 1 0,p.2.1.getD 2 0,p.2.1.getD 3 0] =
          [9,8,6,12] ∧ p.1.getD 4 0 ≤ 9)) = true := by
  decide

private theorem checked_eight_upper :
    ActualElevenTwoRankRefinedClock00111.retainedQuadruples.all
      (fun p => decide (p.2.2.2.getD 4 0 = 8 → p.1.getD 4 0 ≤ 14)) = true := by
  decide

theorem actual196_high_fifth_restriction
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
    (columnSum f U 1 = 16 → columnSum c C 4 = 8 ∧ r ≤ 7) ∧
    (r = 8 → columnSum f U 1 = 7 ∧ columnSum f U 2 = 4) := by
  have hfork := ActualElevenOlderIncomingForks.actual196_older_incoming_forks
    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  have hparent := hfork.1
  have ⟨hfirst,holder,_hLC,_hclock5,_hquadOld⟩ := hparent.1
  have ⟨_hC6,_hB6,hUB,hBC,hc0,hb0,_hf18,_hb9,_hc4,_htripleOld⟩ := holder
  have htriple := hparent.2.1
  have hquad := hparent.2.2.1
  have hhigh : columnSum f U 1 = 16 → columnSum c C 4 = 8 ∧ r ≤ 7 := by
    intro hf16
    have hL13 := hfork.2.1
    obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
    have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) d z L N hd hz).1
    have ht19 : 19 ≤ t := by omega
    obtain ⟨j,J,hj,hforkCases⟩ := hfork.2.2
    rcases hforkCases with hlow | hhighFork
    · have hf7 := hlow.1
      exact False.elim (by omega)
    · obtain ⟨g,h,G,H,hg,hh,_hf16,_hf13,_hJ6,_hG6,hH9,
        hJC,hGJ,hGH,_hLH,hCJ,hgp,hhp,hh1,hg0,hj0,_hclock8⟩ := hhighFork
      have hJG : J = G := hGJ.symm
      have hCG : C = G := by omega
      have hBG : B = G := by omega
      have hUG : U = G := by omega
      have hc8 : columnSum c C 4 = 8 := by
        rcases hCJ with ⟨hcp,hjp⟩ | ⟨hcp,_hjp⟩
        · have hc6 : columnSum c C 4 = 6 :=
            (five_coordinates (columnSum c C) 4 14 2 16 6 hcp).2.2.2.2
          have hbranch := of_decide_eq_true
            ((List.all_eq_true.mp checked_six_branch)
              (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
                wordPrefix (columnSum c C) 5) htriple)
          change columnSum c C 4 = 6 →
            wordPrefix (columnSum b B) 4 = [9,8,6,12] ∧ columnSum f U 4 ≤ 9 at hbranch
          obtain ⟨hbp,hf4⟩ := hbranch hc6
          have hh4 := of_decide_eq_true
            ((List.all_eq_true.mp checked_oldest_fifth)
              (wordPrefix (columnSum h H) 5) hhp)
          change columnSum h H 4 = 6 ∨ columnSum h H 4 = 15 at hh4
          have hjG : Canonical (orbit 196 (t-6)) j G := by
            simpa only [hJG] using hj
          have hcG : Canonical (orbit 196 (t-5)) c G := by
            simpa only [hCG] using hc
          have hbG : Canonical (orbit 196 (t-4)) b G := by
            simpa only [hBG] using hb
          have hfG : Canonical (orbit 196 (t-3)) f G := by
            simpa only [hUG] using hf
          have hgStep : Canonical (step (orbit 196 (t-8))) g G := by
            change Canonical (orbit 196 (t-8+1)) g G
            simpa only [show t-8+1 = t-7 by omega] using hg
          have hjStep : Canonical (step (orbit 196 (t-7))) j G := by
            change Canonical (orbit 196 (t-7+1)) j G
            simpa only [show t-7+1 = t-6 by omega] using hjG
          have hcStep : Canonical (step (orbit 196 (t-6))) c G := by
            change Canonical (orbit 196 (t-6+1)) c G
            simpa only [show t-6+1 = t-5 by omega] using hcG
          have hbStep : Canonical (step (orbit 196 (t-5))) b G := by
            change Canonical (orbit 196 (t-5+1)) b G
            simpa only [show t-5+1 = t-4 by omega] using hbG
          have hfStep : Canonical (step (orbit 196 (t-4))) f G := by
            change Canonical (orbit 196 (t-4+1)) f G
            simpa only [show t-4+1 = t-3 by omega] using hfG
          have hhg := (next_agrees (orbit 196 (t-8)) h g H G hh hgStep).2
          have hgj := (next_agrees (orbit 196 (t-7)) g j G G hg hjStep).2
          have hjc := (next_agrees (orbit 196 (t-6)) j c G G hjG hcStep).2
          have hcb := (next_agrees (orbit 196 (t-5)) c b G G hcG hbStep).2
          have hbf := (next_agrees (orbit 196 (t-4)) b f G G hbG hfStep).2
          have hj0G : carry (columnSum j G) G = 0 := by
            simpa only [hJG] using hj0
          have hc0G : carry (columnSum c G) G = 0 := by
            simpa only [hCG] using hc0
          have hb0G : carry (columnSum b G) G = 0 := by
            simpa only [hBG] using hb0
          have hjpG : wordPrefix (columnSum j G) 5 = [2,7,1,8,3] := by
            simpa only [hJG] using hjp
          have hcpG : wordPrefix (columnSum c G) 5 = [4,14,2,16,6] := by
            simpa only [hCG] using hcp
          have hbpG : wordPrefix (columnSum b G) 4 = [9,8,6,12] := by
            simpa only [hBG] using hbp
          have hf4G : columnSum f G 4 ≤ 9 := by
            simpa only [hUG] using hf4
          exact False.elim (physical_high_six_excluded
            (columnSum h H) (columnSum g G) (columnSum j G)
            (columnSum c G) (columnSum b G) (columnSum f G) H G
            (NormalizationBridge.canonical_admissible (orbit 196 (t-8)) h H hh)
            (NormalizationBridge.canonical_admissible (orbit 196 (t-7)) g G hg)
            (NormalizationBridge.canonical_admissible (orbit 196 (t-6)) j G hjG)
            (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c G hcG)
            (NormalizationBridge.canonical_admissible (orbit 196 (t-4)) b G hbG)
            (by omega) hGH hh1 hg0 hj0G hc0G hb0G
            hhg hgj hjc hcb hbf hh4 hgp hjpG hcpG hbpG hf4G)
        · exact (five_coordinates (columnSum c C) 4 14 2 16 8 hcp).2.2.2.2
      have hupper := of_decide_eq_true
        ((List.all_eq_true.mp checked_eight_upper)
          (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
            wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) hquad)
      change columnSum c C 4 = 8 → columnSum a V 4 ≤ 14 at hupper
      have ha4le := hupper hc8
      have ha4 : columnSum a V 4 = r+7 :=
        (five_coordinates (columnSum a V) 9 16 11 9 (r+7) hfirst.2.1).2.2.2.2
      exact ⟨hc8,by omega⟩
  refine ⟨hparent,hhigh,?_⟩
  intro hr8
  rcases hparent.2.2.2.2 with hlow | hhighPair
  · exact hlow
  · have hupper := (hhigh hhighPair.1).2
    exact False.elim (by omega)

#print axioms physical_high_six_excluded
#print axioms actual196_high_fifth_restriction

end P196.Direct196Nongrowth.ElevenHighFifthCoupling
