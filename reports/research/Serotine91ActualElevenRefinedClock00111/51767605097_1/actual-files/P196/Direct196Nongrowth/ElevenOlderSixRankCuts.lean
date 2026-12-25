import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Six additional exclusions from the already saved five-column ancestry graph.
Each new row reaches only accepted EarlierFive ranks at most one.
The original inverse graph is not recomputed and accepted rank proofs are imported.
This source is uncompiled until its original strict/object/full-type gate passes.
-/
namespace P196.Direct196Nongrowth.ElevenOlderSixRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def cutRoots : List Word := [[4,11,17,15,11],[4,11,17,17,16],[4,14,2,18,11],[4,11,15,10,14],[4,11,17,15,14],[4,14,0,11,4]]

def knownRankLeOne (w : Word) : Bool :=
  match lookup EarlierFiveAncestryCuts.rankTree w with
  | none => false
  | some r => decide (r ≤ 1)

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

private theorem row_000 :
    (SevenColumn.prefixPredecessors [4,11,17,15,11]).all knownRankLeOne = true := by
  decide

private theorem row_001 :
    (SevenColumn.prefixPredecessors [4,11,17,17,16]).all knownRankLeOne = true := by
  decide

private theorem row_002 :
    (SevenColumn.prefixPredecessors [4,14,2,18,11]).all knownRankLeOne = true := by
  decide

private theorem row_003 :
    (SevenColumn.prefixPredecessors [4,11,15,10,14]).all knownRankLeOne = true := by
  decide

private theorem row_004 :
    (SevenColumn.prefixPredecessors [4,11,17,15,14]).all knownRankLeOne = true := by
  decide

private theorem row_005 :
    (SevenColumn.prefixPredecessors [4,14,0,11,4]).all knownRankLeOne = true := by
  decide

theorem checked_rows :
    cutRoots.all (fun p => (SevenColumn.prefixPredecessors p).all knownRankLeOne) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cutRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_000
  · exact row_001
  · exact row_002
  · exact row_003
  · exact row_004
  · exact row_005

private theorem checked_shapes :
    cutRoots.all shortWidthConflict = true := by decide

private theorem known_time_le_one
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hk : knownRankLeOne (wordPrefix (columnSum d L) 5) = true) :
    t ≤ 1 := by
  unfold knownRankLeOne at hk
  cases hl : lookup EarlierFiveAncestryCuts.rankTree
      (wordPrefix (columnSum d L) 5) with
  | none =>
    have hfalse : false = true := by simpa only [hl] using hk
    cases hfalse
  | some r =>
    have hrb : decide (r ≤ 1) = true := by simpa only [hl] using hk
    have hr : r ≤ 1 := of_decide_eq_true hrb
    exact Nat.le_trans
      (EarlierFiveAncestryCuts.numeric_time_le_rank
        EarlierFiveAncestryCuts.rankTree
        EarlierFiveAncestryCuts.checked_rows EarlierFiveAncestryCuts.checked_widths
        n hn t d L r hd hL hl) hr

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

theorem numeric_after_three_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hconf := (List.all_eq_true.mp checked_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  obtain ⟨hW,_hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd hL hconf
  have hrow := (List.all_eq_true.mp checked_rows)
    (wordPrefix (columnSum d L) 5) hcurrent
  have hk := (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
  have htime := known_time_le_one n (t-1) hn e W he (by omega) hk
  omega

theorem actual196_no_cut_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hconf := (List.all_eq_true.mp checked_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd) hL hconf
  obtain ⟨f,N,hf,_hl,hh⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d f L N hd hf).1
  have ht : 3 ≤ t := by omega
  exact (numeric_after_three_no_cut_prefix 196 t (by decide) ht d L hd hL) hcurrent

#print axioms checked_rows
#print axioms numeric_after_three_no_cut_prefix
#print axioms actual196_no_cut_prefix

end P196.Direct196Nongrowth.ElevenOlderSixRankCuts
