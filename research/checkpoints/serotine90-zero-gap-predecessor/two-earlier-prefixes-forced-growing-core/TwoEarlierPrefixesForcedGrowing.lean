import P196.Foundations.LychrelDigitSums
import P196.Agent104P620Witness.ActualPrefix
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate
import P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate
import P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase

/-! SOURCE_ONLY_UNCOMPILED. The three rank-one alternatives are excluded
at the actual predecessor age. All finite inverse rows and ranks are reused.
The same canonical predecessor supplies the growing row and reflected seam;
no occurrence assertion or global196 conclusion is made. -/
namespace P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open OverflowCarryNormalization SevenColumn SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem clock_succ (t : Nat) (ht : 3 ≤ t) :
    t - 1 + 1 = t := by omega

private theorem age_not_one (t : Nat) (ht : 3 ≤ t) (h : t - 1 ≤ 1) :
    False := by omega

private theorem next_width_room (q : Nat → Nat) (M K : Nat)
    (hM : 6 ≤ M) (hw : nextWidth q M = K) : M ≤ K ∧ 6 ≤ K := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem prefix_five_fields (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  change [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e] at h
  obtain ⟨h0,h⟩ := List.cons.inj h
  obtain ⟨h1,h⟩ := List.cons.inj h
  obtain ⟨h2,h⟩ := List.cons.inj h
  obtain ⟨h3,h⟩ := List.cons.inj h
  exact ⟨h0,h1,h2,h3,(List.cons.inj h).1⟩

private theorem rank_one_impossible
    (tree : RankTree) (hrows : CheckedRows tree prefixPredecessors)
    (hwidths : tree.All (fun w _r => w.length = 5 ∧
      EarlierFiveAncestryCuts.shortWidthConflict w = true))
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (c : Nat → Nat) (M : Nat) (hc : Canonical (orbit n (t - 1)) c M)
    (hM : 5 ≤ M)
    (hr : lookup tree (wordPrefix (columnSum c M) 5) = some 1) : False :=
  age_not_one t ht
    (EarlierFiveAncestryCuts.numeric_time_le_rank tree hrows hwidths
      n hn (t - 1) c M 1 hc hM hr)

theorem two_earlier_prefixes_forced_growing
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (c b : Nat → Nat) (M K : Nat)
    (hc : Canonical (orbit n (t - 1)) c M)
    (hb : Canonical (orbit n t) b K) (hM : 6 ≤ M)
    (hWord : wordPrefix (columnSum b K) 5 = [5,7,12,9,4] ∨
      wordPrefix (columnSum b K) 5 = [5,7,12,9,9]) :
    carry (columnSum c M) M = 1 ∧ K = M + 1 ∧
    (∀ i, i < K → nextColumns (columnSum c M) M i = columnSum b K i) ∧
    columnSum c M 0 = 14 ∧ columnSum c M 1 = 2 ∧
    columnSum c M 2 = 9 ∧ columnSum c M 3 = 9 ∧
    ((columnSum b K 4 = 4 ∧ columnSum c M 4 = 14) ∨
      (columnSum b K 4 = 9 ∧ columnSum c M 4 = 9)) ∧
    carry (columnSum c M) 3 = 0 ∧ backCarry (columnSum c M) M 3 = 1 ∧
    backCarry (columnSum b K) K 3 = 0 ∧
    nextColumns (columnSum b K) K 3 ≠ 0 := by
  let q : Nat → Nat := columnSum c M
  let k : Nat → Nat := columnSum b K
  have hq : Admissible M q :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) c M hc
  have hk : Admissible K k :=
    NormalizationBridge.canonical_admissible (orbit n t) b K hb
  have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 6) hM
  have hM4 : 4 ≤ M := Nat.le_trans (by decide : 4 ≤ 6) hM
  have hbBefore : Canonical (orbit n ((t - 1) + 1)) b K := by
    rw [clock_succ t ht]
    exact hb
  have hbStep : Canonical (step (orbit n (t - 1))) b K := hbBefore
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t - 1)) c q M hc
    (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t - 1))) f b (nextWidth q M) K hf hbStep
  obtain ⟨hMK,hK6⟩ := next_width_room q M K hM hw
  have hMap (i : Nat) (hi : i < K) : nextColumns q M i = k i :=
    (hrep i (by rw [hw]; exact hi)).symm.trans
      (hcols i (by rw [hw]; exact hi))
  have h0K : 0 < K := Nat.lt_of_lt_of_le (by decide : 0 < 6) hK6
  have h1K : 1 < K := Nat.lt_of_lt_of_le (by decide : 1 < 6) hK6
  have h2K : 2 < K := Nat.lt_of_lt_of_le (by decide : 2 < 6) hK6
  have h3K : 3 < K := Nat.lt_of_lt_of_le (by decide : 3 < 6) hK6
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 6) hK6
  have hPrefix : wordPrefix (nextColumns q M) 5 = wordPrefix k 5 := by
    change [nextColumns q M 0,nextColumns q M 1,nextColumns q M 2,
      nextColumns q M 3,nextColumns q M 4] = [k 0,k 1,k 2,k 3,k 4]
    rw [hMap 0 h0K,hMap 1 h1K,hMap 2 h2K,hMap 3 h3K,hMap 4 h4K]
  have hMem : wordPrefix q 5 ∈ prefixPredecessors (wordPrefix k 5) := by
    rw [← hPrefix]
    exact actual_mem_prefixPredecessors q M 5 hq (by decide) hM5
  have hSelected :
      (wordPrefix q 5 = [14,2,9,9,14] ∧ wordPrefix k 5 = [5,7,12,9,4]) ∨
      (wordPrefix q 5 = [14,2,9,9,9] ∧ wordPrefix k 5 = [5,7,12,9,9]) := by
    rcases hWord with hFour | hNine
    · change wordPrefix k 5 = [5,7,12,9,4] at hFour
      rw [hFour] at hMem
      change wordPrefix q 5 ∈
        prefixPredecessors FourthEarlierPrefixPhaseExitCertificate.root at hMem
      rw [FourthEarlierPrefixPhaseExitCertificate.exact_root_predecessors] at hMem
      have hCases : wordPrefix q 5 =
          FourthEarlierPrefixPhaseExitCertificate.finiteParent ∨
          wordPrefix q 5 = FourthEarlierPrefixPhaseExitCertificate.growingParent := by
        simpa only [List.mem_cons,List.mem_singleton] using hMem
      rcases hCases with hFinite | hGrowing
      · have hr : lookup FourthEarlierPrefixPhaseExitCertificate.rankTree
            (wordPrefix q 5) = some 1 := by
          rw [hFinite]
          exact FourthEarlierPrefixPhaseExitCertificate.parent_rank
        exact False.elim (rank_one_impossible
          FourthEarlierPrefixPhaseExitCertificate.rankTree
          FourthEarlierPrefixPhaseExitCertificate.checked_rows
          FourthEarlierPrefixPhaseExitCertificate.checked_widths
          n t hn ht c M hc hM5 hr)
      · exact Or.inl ⟨hGrowing,hFour⟩
    · change wordPrefix k 5 = [5,7,12,9,9] at hNine
      rw [hNine] at hMem
      change wordPrefix q 5 ∈
        prefixPredecessors FiveEarlierCyclePhaseExitCertificate.root at hMem
      rw [FiveEarlierCyclePhaseExitCertificate.exact_root_predecessors] at hMem
      change wordPrefix q 5 ∈
        [[2,13,15,14,4],[2,13,15,14,9],[14,2,9,9,9]] at hMem
      have hCases : wordPrefix q 5 = [2,13,15,14,4] ∨
          wordPrefix q 5 = [2,13,15,14,9] ∨
          wordPrefix q 5 = [14,2,9,9,9] := by
        simpa only [List.mem_cons,List.mem_singleton] using hMem
      have hRanks := FiveEarlierCyclePhaseExitCertificate.parent_ranks
      change [lookup FiveEarlierCyclePhaseExitCertificate.rankTree [2,13,15,14,4],
        lookup FiveEarlierCyclePhaseExitCertificate.rankTree [2,13,15,14,9]] =
        [some 1,some 1] at hRanks
      have hr0 := (List.cons.inj hRanks).1
      have hr1 := (List.cons.inj (List.cons.inj hRanks).2).1
      rcases hCases with hFinite0 | hFinite1 | hGrowing
      · have hr : lookup FiveEarlierCyclePhaseExitCertificate.rankTree
            (wordPrefix q 5) = some 1 := by rw [hFinite0]; exact hr0
        exact False.elim (rank_one_impossible
          FiveEarlierCyclePhaseExitCertificate.rankTree
          FiveEarlierCyclePhaseExitCertificate.checked_rows
          FiveEarlierCyclePhaseExitCertificate.checked_widths
          n t hn ht c M hc hM5 hr)
      · have hr : lookup FiveEarlierCyclePhaseExitCertificate.rankTree
            (wordPrefix q 5) = some 1 := by rw [hFinite1]; exact hr1
        exact False.elim (rank_one_impossible
          FiveEarlierCyclePhaseExitCertificate.rankTree
          FiveEarlierCyclePhaseExitCertificate.checked_rows
          FiveEarlierCyclePhaseExitCertificate.checked_widths
          n t hn ht c M hc hM5 hr)
      · exact Or.inr ⟨hGrowing,hNine⟩
  have hFields : q 0 = 14 ∧ q 1 = 2 ∧ q 2 = 9 ∧ q 3 = 9 ∧
      k 0 = 5 ∧ k 1 = 7 ∧ k 2 = 12 ∧ k 3 = 9 ∧
      ((k 4 = 4 ∧ q 4 = 14) ∨ (k 4 = 9 ∧ q 4 = 9)) := by
    rcases hSelected with ⟨hC,hB⟩ | ⟨hC,hB⟩
    · obtain ⟨hc0,hc1,hc2,hc3,hc4⟩ := prefix_five_fields q 14 2 9 9 14 hC
      obtain ⟨hb0,hb1,hb2,hb3,hb4⟩ := prefix_five_fields k 5 7 12 9 4 hB
      exact ⟨hc0,hc1,hc2,hc3,hb0,hb1,hb2,hb3,Or.inl ⟨hb4,hc4⟩⟩
    · obtain ⟨hc0,hc1,hc2,hc3,hc4⟩ := prefix_five_fields q 14 2 9 9 9 hC
      obtain ⟨hb0,hb1,hb2,hb3,hb4⟩ := prefix_five_fields k 5 7 12 9 9 hB
      exact ⟨hc0,hc1,hc2,hc3,hb0,hb1,hb2,hb3,Or.inr ⟨hb4,hc4⟩⟩
  obtain ⟨hc0,hc1,hc2,hc3,hb0,hb1,hb2,hb3,hLast⟩ := hFields
  have hGrow : carry q M = 1 :=
    OverflowNormalizationNine.outer_large_overflow q M hq (by rw [hc0]; decide)
  have hK : K = M + 1 := hw.symm.trans (by
    simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])
  have hkNext : Admissible (M + 1) k := by rw [← hK]; exact hk
  have hShort (i : Nat) (hi : i < M) : nextColumns q M i = k i :=
    hMap i (Nat.lt_of_lt_of_le hi hMK)
  have hPhase := FiveEarlierCycleCarryPhase.growing_fourteen_child_back_zero
    q k M hq hkNext hM4 hc0 hc1 hc2 hc3 hb1 hb2 hb3 hShort
  have hBack : backCarry k K 3 = 0 :=
    (congrArg (fun w => backCarry k w 3) hK).trans hPhase.2.2.2
  have hNoClosing : nextColumns k K 3 ≠ 0 := by
    intro hOut
    have hOutNext : nextColumns k (M + 1) 3 = 0 :=
      (congrArg (fun w => nextColumns k w 3) hK).symm.trans hOut
    exact FiveEarlierCycleCarryPhase.repeated_cycle_seam_impossible
      q k M hq hkNext hM4 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 hShort hOutNext
  exact ⟨hGrow,hK,hMap,hc0,hc1,hc2,hc3,hLast,
    hPhase.2.1,hPhase.2.2.1,hBack,hNoClosing⟩

#print axioms two_earlier_prefixes_forced_growing
end P196.Direct196Nongrowth.TwoEarlierPrefixesForcedGrowing
