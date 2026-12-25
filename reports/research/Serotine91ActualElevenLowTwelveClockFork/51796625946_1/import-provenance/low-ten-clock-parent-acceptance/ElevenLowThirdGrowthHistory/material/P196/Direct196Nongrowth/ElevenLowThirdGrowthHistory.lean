import P196.Direct196Nongrowth.ElevenLowThirdRankCuts

/-!
Two further SAME predecessor transports from existing saved rows739 and824.
The third-fork rank theorem excludes ten alternatives at positive age>=12.
Only the three correlated outer16 sources remain; no whole-orbit verdict.
-/
namespace P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def growthSources : List Word := [[16,15,15,5,9],[16,15,15,5,18],[16,15,15,14,18]]

theorem checked_rows :
    SevenColumn.prefixPredecessors [15,7,6,4,9] = [[7,13,12,11,14]] ∧
    (SevenColumn.prefixPredecessors [7,13,12,11,14]).all (fun w =>
      decide (w ∈ growthSources ∨ w ∈ ElevenLowThirdRankCuts.cutRoots)) = true ∧
    growthSources.all (fun w => decide (w.length = 5 ∧ w.getD 0 0 = 16)) = true := by
  refine ⟨?_,?_,?_⟩ <;> decide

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

theorem numeric_first_nongrowth
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [15,7,6,4,9]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = [7,13,12,11,14] ∧
      carry (columnSum e W) W = 0 ∧ L = W := by
  have hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true := by
    rw [hcurrent]
    decide
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t ht e d W L he hd (by omega) hconf
  have htarg : wordPrefix (columnSum e W) 5 ∈
      SevenColumn.prefixPredecessors [15,7,6,4,9] := by
    simpa only [hcurrent] using hmem
  have hsource : wordPrefix (columnSum e W) 5 = [7,13,12,11,14] := by
    simpa only [checked_rows.1,List.mem_singleton] using htarg
  have h0 : columnSum e W 0 = 7 := by
    have hx := congrArg (fun w : List Nat => w.getD 0 0) hsource
    change columnSum e W 0 = 7 at hx
    exact hx
  have ha := NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hz := source_outer_test_nongrowth (columnSum e W) W ha (Or.inr (by omega))
  have hLW : L = W := by simpa [nextWidth,hz] using hw.symm
  exact ⟨hW,hsource,hz,hLW⟩

theorem numeric_second_growth
    (n t : Nat) (hn : 0 < n) (ht : 13 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [7,13,12,11,14]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ growthSources ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true := by
    rw [hcurrent]
    decide
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd (by omega) hconf
  have htarg : wordPrefix (columnSum e W) 5 ∈
      SevenColumn.prefixPredecessors [7,13,12,11,14] := by
    simpa only [hcurrent] using hmem
  have hchoice := of_decide_eq_true
    ((List.all_eq_true.mp checked_rows.2.1) (wordPrefix (columnSum e W) 5) htarg)
  have hsource : wordPrefix (columnSum e W) 5 ∈ growthSources := by
    rcases hchoice with hgood | hbad
    · exact hgood
    · exact False.elim
        ((ElevenLowThirdRankCuts.numeric_after_twelve_no_cut_prefix
          n (t-1) hn (by omega) e W he (by omega)) hbad)
  have hshape := of_decide_eq_true
    ((List.all_eq_true.mp checked_rows.2.2) (wordPrefix (columnSum e W) 5) hsource)
  have h0 : columnSum e W 0 = 16 := hshape.2
  have ha := NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hg := OverflowNormalizationNine.outer_large_overflow (columnSum e W) W ha (by omega)
  have hLW : L = W+1 := by simpa [nextWidth,hg] using hw.symm
  exact ⟨hW,hsource,hg,hLW⟩

#print axioms checked_rows
#print axioms numeric_first_nongrowth
#print axioms numeric_second_growth

end P196.Direct196Nongrowth.ElevenLowThirdGrowthHistory
