import P196.Direct196Nongrowth.ElevenLowFifthRankCuts

/-!
Thirteen saved rows retain22 correlated predecessor pairs after ten cuts.
The current and preceding complete carries sum to one; their SAME widths
satisfy L+currentCarry=W+1. Both existing branches remain represented.
-/
namespace P196.Direct196Nongrowth.ElevenLowFifthForkHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def targets : List Word := [[17,9,7,14,9],[4,3,18,15,14],[17,9,7,5,4],[17,9,7,5,13],[17,9,7,14,4],[17,9,7,14,13],[4,3,18,15,13],[17,9,7,5,3],[17,9,7,5,12],[17,9,7,14,3],[17,9,7,14,12],[17,9,7,9,9],[17,9,7,18,18]]
def remainingPairs : List (Word × Word) := [([17,9,7,14,9],[8,9,13,16,14]),([17,9,7,14,9],[8,14,13,6,9]),([17,9,7,14,9],[8,14,13,6,14]),([4,3,18,15,14],[13,9,8,7,16]),([17,9,7,5,4],[8,9,13,12,1]),([17,9,7,5,13],[8,9,13,12,6]),([17,9,7,14,4],[8,9,13,16,11]),([17,9,7,14,4],[8,14,13,6,12]),([17,9,7,14,13],[8,9,13,16,16]),([17,9,7,14,13],[8,14,13,6,16]),([4,3,18,15,13],[13,9,8,7,15]),([17,9,7,5,3],[8,9,13,12,1]),([17,9,7,5,12],[8,9,13,12,5]),([17,9,7,14,3],[8,9,13,16,11]),([17,9,7,14,3],[8,14,13,6,11]),([17,9,7,14,12],[8,9,13,16,15]),([17,9,7,14,12],[8,14,13,6,16]),([17,9,7,9,9],[8,9,13,14,4]),([17,9,7,9,9],[8,9,13,14,9]),([17,9,7,9,9],[8,14,13,9,4]),([17,9,7,9,9],[8,14,13,9,9]),([17,9,7,18,18],[8,9,13,18,18])]

theorem checked_rows :
    targets.all (fun w => decide
      (shortWidthConflict w = true ∧
        (SevenColumn.prefixPredecessors w).all
          (fun u => decide ((w,u) ∈ remainingPairs ∨
            u ∈ ElevenLowFifthRankCuts.cutRoots)) = true)) = true ∧
    remainingPairs.all (fun p => decide
      ((p.1.getD 0 0 = 4 ∧ p.2.getD 0 0 = 13) ∨
       (p.1.getD 0 0 = 17 ∧ p.2.getD 0 0 = 8))) = true := by
  refine ⟨?_,?_⟩ <;> decide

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

theorem numeric_complementary_carries
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ targets) :
    6 ≤ W ∧
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ remainingPairs ∧
      carry (columnSum e W) W + carry (columnSum d L) L = 1 ∧
      L + carry (columnSum d L) L = W+1 ∧
      ((columnSum d L 0 = 4 ∧ columnSum e W 0 = 13 ∧
        carry (columnSum d L) L = 0 ∧ carry (columnSum e W) W = 1 ∧ L = W+1) ∨
       (columnSum d L 0 = 17 ∧ columnSum e W 0 = 8 ∧
        carry (columnSum d L) L = 1 ∧ carry (columnSum e W) W = 0 ∧ L = W)) := by
  have hrow := of_decide_eq_true
    ((List.all_eq_true.mp checked_rows.1) (wordPrefix (columnSum d L) 5) hcurrent)
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd (by omega) hrow.1
  have hchoice := of_decide_eq_true
    ((List.all_eq_true.mp hrow.2) (wordPrefix (columnSum e W) 5) hmem)
  have hpair :
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ remainingPairs := by
    rcases hchoice with hgood | hbad
    · exact hgood
    · exact False.elim
        ((ElevenLowFifthRankCuts.numeric_after_four_no_cut_prefix
          n (t-1) hn (by omega) e W he (by omega)) hbad)
  have hshape := of_decide_eq_true
    ((List.all_eq_true.mp checked_rows.2)
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) hpair)
  have h0 :
      (columnSum d L 0 = 4 ∧ columnSum e W 0 = 13) ∨
      (columnSum d L 0 = 17 ∧ columnSum e W 0 = 8) := hshape
  have ha := NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hb := NormalizationBridge.canonical_admissible (orbit n t) d L hd
  rcases h0 with ⟨hd4,he13⟩ | ⟨hd17,he8⟩
  · have hd0 := source_outer_test_nongrowth (columnSum d L) L hb (Or.inr (by omega))
    have he1 := OverflowNormalizationNine.outer_large_overflow (columnSum e W) W ha (by omega)
    have hLW : L = W+1 := by simpa [nextWidth,he1] using hw.symm
    exact ⟨hW,hpair,by omega,by omega,Or.inl ⟨hd4,he13,hd0,he1,hLW⟩⟩
  · have hd1 := OverflowNormalizationNine.outer_large_overflow (columnSum d L) L hb (by omega)
    have he0 := source_outer_test_nongrowth (columnSum e W) W ha (Or.inr (by omega))
    have hLW : L = W := by simpa [nextWidth,he0] using hw.symm
    exact ⟨hW,hpair,by omega,by omega,Or.inr ⟨hd17,he8,hd1,he0,hLW⟩⟩

#print axioms checked_rows
#print axioms numeric_complementary_carries

end P196.Direct196Nongrowth.ElevenLowFifthForkHistory
