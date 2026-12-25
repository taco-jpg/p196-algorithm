import P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts

/-!
Three saved rows force the outer-thirteen branch through one nongrowth
predecessor and one growth predecessor. SAME supplied rows are retained.
-/
namespace P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def firstTargets : List Word := [[13,9,8,7,16],[13,9,8,7,15]]

theorem checked_rows :
    firstTargets.all (fun p => (SevenColumn.prefixPredecessors p).all (fun w =>
      decide (w = [6,14,13,13,7] ∨ w ∈ ElevenLowThirteenBranchRankCuts.cutRoots))) = true ∧
    (SevenColumn.prefixPredecessors [6,14,13,13,7]).all (fun w =>
      decide (w = [15,8,14,17,9] ∨ w ∈ ElevenLowThirteenBranchRankCuts.cutRoots)) = true := by
  constructor <;> decide

private theorem checked_first_shapes :
    firstTargets.all shortWidthConflict = true := by decide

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

private def tenConflict (w : Word) : Bool :=
  decide (w.getD 1 0 ≠ w.getD 4 0 ∧ w.getD 2 0 ≠ w.getD 4 0 ∧
    w.getD 3 0 ≠ w.getD 4 0 ∧ w.getD 4 0 % 2 ≠ 0)

private theorem conflict_width_ten (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hW : 6 ≤ W)
    (hconf : tenConflict (wordPrefix q 5) = true) : 10 ≤ W := by
  change decide (q 1 ≠ q 4 ∧ q 2 ≠ q 4 ∧ q 3 ≠ q 4 ∧ q 4 % 2 ≠ 0) = true at hconf
  rcases of_decide_eq_true hconf with ⟨h1,h2,h3,h4⟩
  by_cases hwide : 10 ≤ W
  · exact hwide
  · have hc : W = 6 ∨ W = 7 ∨ W = 8 ∨ W = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1 = q 4 at hs
      exact False.elim (h1 hs)
    · have hs := ha.2.2.2.1 2 (by decide)
      change q 2 = q 4 at hs
      exact False.elim (h2 hs)
    · have hs := ha.2.2.2.1 3 (by decide)
      change q 3 = q 4 at hs
      exact False.elim (h3 hs)
    · have hs := ha.2.2.2.2 4 (by decide) (by decide)
      exact False.elim (h4 hs)

theorem numeric_first_nongrowth
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ firstTargets) :
    10 ≤ W ∧ wordPrefix (columnSum e W) 5 = [6,14,13,13,7] ∧
      carry (columnSum e W) W = 0 ∧ L = W := by
  have hconf := (List.all_eq_true.mp checked_first_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd (by omega) hconf
  have hrow := (List.all_eq_true.mp checked_rows.1)
    (wordPrefix (columnSum d L) 5) hcurrent
  have hchoice := of_decide_eq_true
    ((List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem)
  have hsource : wordPrefix (columnSum e W) 5 = [6,14,13,13,7] := by
    rcases hchoice with hgood | hbad
    · exact hgood
    · exact False.elim
        ((ElevenLowThirteenBranchRankCuts.numeric_after_four_no_cut_prefix
          n (t-1) hn (by omega) e W he (by omega)) hbad)
  have h0 : columnSum e W 0 = 6 := by
    have hx := congrArg (fun w : List Nat => w.getD 0 0) hsource
    change columnSum e W 0 = 6 at hx
    exact hx
  have ha := NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hz := source_outer_test_nongrowth (columnSum e W) W ha (Or.inr (by omega))
  have hLW : L = W := by simpa [nextWidth,hz] using hw.symm
  have hshape : tenConflict (wordPrefix (columnSum e W) 5) = true := by
    rw [hsource]
    decide
  have hW10 := conflict_width_ten (columnSum e W) W ha hW hshape
  exact ⟨hW10,hsource,hz,hLW⟩

theorem numeric_second_growth
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [6,14,13,13,7]) :
    10 ≤ W ∧ wordPrefix (columnSum e W) 5 = [15,8,14,17,9] ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true := by
    rw [hcurrent]
    decide
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd (by omega) hconf
  have htarg : wordPrefix (columnSum e W) 5 ∈
      SevenColumn.prefixPredecessors [6,14,13,13,7] := by
    simpa only [hcurrent] using hmem
  have hchoice := of_decide_eq_true
    ((List.all_eq_true.mp checked_rows.2) (wordPrefix (columnSum e W) 5) htarg)
  have hsource : wordPrefix (columnSum e W) 5 = [15,8,14,17,9] := by
    rcases hchoice with hgood | hbad
    · exact hgood
    · exact False.elim
        ((ElevenLowThirteenBranchRankCuts.numeric_after_four_no_cut_prefix
          n (t-1) hn (by omega) e W he (by omega)) hbad)
  have h0 : columnSum e W 0 = 15 := by
    have hx := congrArg (fun w : List Nat => w.getD 0 0) hsource
    change columnSum e W 0 = 15 at hx
    exact hx
  have ha := NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hg := OverflowNormalizationNine.outer_large_overflow (columnSum e W) W ha (by omega)
  have hLW : L = W+1 := by simpa [nextWidth,hg] using hw.symm
  have hshape : tenConflict (wordPrefix (columnSum e W) 5) = true := by
    rw [hsource]
    decide
  have hW10 := conflict_width_ten (columnSum e W) W ha hW hshape
  exact ⟨hW10,hsource,hg,hLW⟩

#print axioms checked_rows
#print axioms numeric_first_nongrowth
#print axioms numeric_second_growth

end P196.Direct196Nongrowth.ElevenLowThirteenBranchHistory
