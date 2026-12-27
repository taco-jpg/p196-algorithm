import P196.Direct196Nongrowth.OldestFiveIncomingFork
import P196.Direct196Nongrowth.OlderFiveForcedHistory

/-!
Missing incoming branches for the retained Eleven five-column ancestors.
The accepted rank-zero leaf[1,2,18,16,17] and the existing older fork
are reused. Four saved inverse nodes are checked; no new census is performed.
This source remains uncompiled until its original strict verification.
-/
namespace P196.Direct196Nongrowth.ElevenOlderIncomingBranches
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def growthSources : List Word := [[13,7,8,2,9],[13,7,8,2,18],[13,7,8,11,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]]

def forcedRows : List (Word × Word) :=
  [([4,14,2,16,6],[2,7,1,8,3]),([2,7,1,8,3],[1,3,10,13,11])]

def knownRankZero (w : Word) : Bool :=
  decide (lookup EarlierFiveAncestryCuts.rankTree w = some 0)

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict


theorem checked_rows :
    (SevenColumn.prefixPredecessors [2,5,17,14,15]).all knownRankZero = true ∧
    (SevenColumn.prefixPredecessors [4,11,15,10,11]).all
      (fun w => decide (w = [2,5,17,14,15] ∨ w ∈ growthSources)) = true ∧
    growthSources.all (fun w => decide (w.length = 5 ∧ w[0]! = 13)) = true ∧
    forcedRows.all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
      item.1.length = 5 ∧ item.2.length = 5 ∧
      item.2[0]! ≠ item.2[4]! ∧ (10 < item.1[0]! ∨ item.2[0]! ≤ 8))) = true := by
  exact ⟨by decide,by decide,by decide,by decide⟩

private theorem forced_row_spec (p s : Word)
    (hp : (p,s) ∈ forcedRows) :
    SevenColumn.prefixPredecessors p = [s] ∧
      p.length = 5 ∧ s.length = 5 ∧
      s[0]! ≠ s[4]! ∧ (10 < p[0]! ∨ s[0]! ≤ 8) := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked_rows.2.2.2) (p,s) hp)

private theorem known_time_zero
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hk : knownRankZero (wordPrefix (columnSum d L) 5) = true) :
    t ≤ 0 := by
  have hl : lookup EarlierFiveAncestryCuts.rankTree
      (wordPrefix (columnSum d L) 5) = some 0 := of_decide_eq_true hk
  exact EarlierFiveAncestryCuts.numeric_time_le_rank
    EarlierFiveAncestryCuts.rankTree EarlierFiveAncestryCuts.checked_rows
    EarlierFiveAncestryCuts.checked_widths n hn t d L 0 hd hL hl


private theorem conflict_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hconf : shortWidthConflict (wordPrefix q 5) = true) : 7 ≤ L := by
  change decide
    ((q 0 ≠ q 4 ∨ q 1 ≠ q 3 ∨ q 2 % 2 ≠ 0) ∧
      (q 1 ≠ q 4 ∨ q 2 ≠ q 3)) = true at hconf
  have hc := of_decide_eq_true hconf
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hcases : L = 5 ∨ L = 6 := by omega
    rcases hcases with hfive | hsix
    · have hs0 := ha.2.2.2.1 0 (by omega)
      have hs1 := ha.2.2.2.1 1 (by omega)
      have he0 : q 0 = q 4 := by simpa only [hfive] using hs0
      have he1 : q 1 = q 3 := by simpa only [hfive] using hs1
      have he2 : q 2 % 2 = 0 :=
        ha.2.2.2.2 2 (by omega) (by omega)
      rcases hc.1 with h | h | h
      · exact False.elim (h he0)
      · exact False.elim (h he1)
      · exact False.elim (h he2)
    · have hs1 := ha.2.2.2.1 1 (by omega)
      have hs2 := ha.2.2.2.1 2 (by omega)
      have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
      have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
      rcases hc.2 with h | h
      · exact False.elim (h he1)
      · exact False.elim (h he2)

private theorem same_predecessor_mem
    (n t : Nat) (ht : 1 ≤ t) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true) :
    6 ≤ W ∧ nextWidth (columnSum e W) W = L ∧
      wordPrefix (columnSum e W) 5 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit n t) d L hd) hL hconf
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q W he
    (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hW6 : 6 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
  have hmem : wordPrefix q 5 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
    rw [← hprefix]
    exact actual_mem_prefixPredecessors q W 5
      (NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he)
      (by decide) (by omega)
  exact ⟨hW6,hw,hmem⟩

private theorem bad_child_time_one
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [2,5,17,14,15]) :
    t ≤ 1 := by
  by_cases hz : t = 0
  · omega
  · have hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true := by
      rw [hcurrent]
      decide
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨hW,_hw,hmem⟩ :=
      same_predecessor_mem n t (by omega) e d W L he hd hL hconf
    have htarg : wordPrefix (columnSum e W) 5 ∈
        SevenColumn.prefixPredecessors [2,5,17,14,15] := by
      simpa only [hcurrent] using hmem
    have hk := (List.all_eq_true.mp checked_rows.1)
      (wordPrefix (columnSum e W) 5) htarg
    have htime := known_time_zero n (t-1) hn e W he (by omega) hk
    omega


theorem numeric_after_three_growth
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [4,11,15,10,11]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ growthSources ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true := by
    rw [hcurrent]
    decide
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd (by omega) hconf
  have htarg : wordPrefix (columnSum e W) 5 ∈
      SevenColumn.prefixPredecessors [4,11,15,10,11] := by
    simpa only [hcurrent] using hmem
  have hchoice : wordPrefix (columnSum e W) 5 = [2,5,17,14,15] ∨
      wordPrefix (columnSum e W) 5 ∈ growthSources :=
    of_decide_eq_true ((List.all_eq_true.mp checked_rows.2.1)
      (wordPrefix (columnSum e W) 5) htarg)
  have hsource : wordPrefix (columnSum e W) 5 ∈ growthSources := by
    rcases hchoice with hbad | hgood
    · have htime := bad_child_time_one n (t-1) hn e W he (by omega) hbad
      omega
    · exact hgood
  have hshape := of_decide_eq_true
    ((List.all_eq_true.mp checked_rows.2.2.1) (wordPrefix (columnSum e W) 5) hsource)
  have h0 : columnSum e W 0 = 13 := hshape.2
  have ha := NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hg := OverflowNormalizationNine.outer_large_overflow (columnSum e W) W ha (by omega)
  have hLW : L = W+1 := by simpa [nextWidth,hg] using hw.symm
  exact ⟨hW,hsource,hg,hLW⟩


private theorem source_outer_test_nongrowth
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (htest : 10 < nextColumns q W 0 ∨ q 0 ≤ 8) :
    carry q W = 0 := by
  have hq := ha.2.2.1 0 ha.1
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hb := carry_bounded q W ha.2.2.1 (W-1) (Nat.sub_le W 1)
  have hone : carry q 1 = q 0 / 10 := rfl
  by_cases hz : carry q W = 0
  · exact hz
  · have hg : carry q W = 1 := by omega
    rcases htest with hlarge | hsmall
    · have houter := next_column_overflow_outer q W ha.1 hg
      omega
    · have hhigh := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
      simp only [Nat.sub_zero] at hhigh
      omega

theorem numeric_forced_nongrowth
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (hp : (p,s) ∈ forcedRows)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = s ∧
      carry (columnSum e W) W = 0 ∧ L = W := by
  obtain ⟨hrow,_hp5,_hs5,hne,htest⟩ := forced_row_spec p s hp
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  obtain ⟨f,hf,hrep⟩ := representation_next
    (orbit n (t-1)) e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hW5 : 5 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
      nextColumns q W 3,nextColumns q W 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
  have hmem : wordPrefix q 5 ∈ SevenColumn.prefixPredecessors p := by
    rw [← hcurrent,← hprefix]
    exact actual_mem_prefixPredecessors q W 5 ha (by decide) hW5
  have hsource : wordPrefix q 5 = s := by
    simpa only [hrow,List.mem_singleton] using hmem
  have hs0 := congrArg (fun w : Word => w[0]!) hsource
  have hs4 := congrArg (fun w : Word => w[4]!) hsource
  change q 0 = s[0]! at hs0
  change q 4 = s[4]! at hs4
  have hW6 : 6 ≤ W := by
    by_cases hwide : 6 ≤ W
    · exact hwide
    · have hW : W = 5 := by omega
      have hsym := ha.2.2.2.1 0 ha.1
      have h04 : q 0 = q 4 := by simpa only [hW] using hsym
      exact False.elim (hne (hs0.symm.trans (h04.trans hs4)))
  have hc0 := congrArg (fun w : Word => w[0]!) hcurrent
  change columnSum d L 0 = p[0]! at hc0
  have hout : nextColumns q W 0 = p[0]! :=
    (hagree 0 (by omega)).trans hc0
  have htestActual : 10 < nextColumns q W 0 ∨ q 0 ≤ 8 := by
    rcases htest with hlarge | hsmall
    · exact Or.inl (by simpa only [hout] using hlarge)
    · exact Or.inr (by simpa only [hs0] using hsmall)
  have hz := source_outer_test_nongrowth q W ha htestActual
  have hLW : L = W := by simpa [nextWidth,hz] using hw.symm
  exact ⟨hW6,hsource,hz,hLW⟩

#print axioms checked_rows
#print axioms numeric_after_three_growth
#print axioms numeric_forced_nongrowth

end P196.Direct196Nongrowth.ElevenOlderIncomingBranches
