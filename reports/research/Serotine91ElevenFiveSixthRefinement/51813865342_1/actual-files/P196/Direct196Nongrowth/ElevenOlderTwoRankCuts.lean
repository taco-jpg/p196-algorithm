import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Two further exclusions from saved five-column ancestry rows.
Only five previously unaccepted rows are checked here. Existing EarlierFive
rank-zero/rank-one results are imported, not recomputed.
This draft remains uncompiled until its original strict verification passes.
-/
namespace P196.Direct196Nongrowth.ElevenOlderTwoRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def leafRoots : List Word := [[1,3,10,2,4]]
def middleRoots : List Word := [[2,7,0,5,9],[2,7,0,6,17]]
def cutRoots : List Word := [[4,14,0,11,9],[4,14,0,13,14]]

def knownRankAtMost (k : Nat) (w : Word) : Bool :=
  match lookup EarlierFiveAncestryCuts.rankTree w with
  | none => false
  | some r => decide (r ≤ k)

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

private theorem row_000 :
    (SevenColumn.prefixPredecessors [1,3,10,2,4]).all (fun _ => false) = true := by
  decide

private theorem row_001 :
    (SevenColumn.prefixPredecessors [2,7,0,5,9]).all
      (fun w => decide (w ∈ leafRoots) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_002 :
    (SevenColumn.prefixPredecessors [2,7,0,6,17]).all
      (fun w => decide (w ∈ leafRoots) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_003 :
    (SevenColumn.prefixPredecessors [4,14,0,11,9]).all
      (fun w => decide (w ∈ middleRoots) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_004 :
    (SevenColumn.prefixPredecessors [4,14,0,13,14]).all
      (fun w => decide (w ∈ middleRoots) || knownRankAtMost 1 w) = true := by
  decide


theorem checked_rows :
    leafRoots.all (fun p =>
      (SevenColumn.prefixPredecessors p).all (fun _ => false)) = true ∧
    middleRoots.all (fun p => (SevenColumn.prefixPredecessors p).all
      (fun w => decide (w ∈ leafRoots) || knownRankAtMost 0 w)) = true ∧
    cutRoots.all (fun p => (SevenColumn.prefixPredecessors p).all
      (fun w => decide (w ∈ middleRoots) || knownRankAtMost 1 w)) = true := by
  refine ⟨?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [leafRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    exact row_000
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [middleRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact row_001
    · exact row_002
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [cutRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact row_003
    · exact row_004

private theorem checked_leaf_shapes :
    leafRoots.all shortWidthConflict = true := by decide

private theorem checked_middle_shapes :
    middleRoots.all shortWidthConflict = true := by decide

private theorem checked_root_shapes :
    cutRoots.all shortWidthConflict = true := by decide

private theorem known_time_le
    (n t k : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hk : knownRankAtMost k (wordPrefix (columnSum d L) 5) = true) :
    t ≤ k := by
  unfold knownRankAtMost at hk
  cases hl : lookup EarlierFiveAncestryCuts.rankTree
      (wordPrefix (columnSum d L) 5) with
  | none =>
    have hfalse : false = true := by simpa only [hl] using hk
    cases hfalse
  | some r =>
    have hrb : decide (r ≤ k) = true := by simpa only [hl] using hk
    have hr : r ≤ k := of_decide_eq_true hrb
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

private theorem leaf_time_zero
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ leafRoots) :
    t ≤ 0 := by
  by_cases hz : t = 0
  · omega
  · have ht : 1 ≤ t := by omega
    have hconf := (List.all_eq_true.mp checked_leaf_shapes)
      (wordPrefix (columnSum d L) 5) hcurrent
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨_hW,_hw,hmem⟩ :=
      same_predecessor_mem n t ht e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.1)
      (wordPrefix (columnSum d L) 5) hcurrent
    have hfalse : false = true :=
      (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
    cases hfalse

private theorem middle_time_one
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ middleRoots) :
    t ≤ 1 := by
  by_cases hz : t = 0
  · omega
  · have ht : 1 ≤ t := by omega
    have hconf := (List.all_eq_true.mp checked_middle_shapes)
      (wordPrefix (columnSum d L) 5) hcurrent
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨hW,_hw,hmem⟩ :=
      same_predecessor_mem n t ht e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.2.1)
      (wordPrefix (columnSum d L) 5) hcurrent
    have hk := (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
    rcases Bool.or_eq_true_iff.mp hk with hleaf | hold
    · have hp : wordPrefix (columnSum e W) 5 ∈ leafRoots := of_decide_eq_true hleaf
      have htime := leaf_time_zero n (t-1) hn e W he (by omega) hp
      omega
    · have htime := known_time_le n (t-1) 0 hn e W he (by omega) hold
      omega


theorem numeric_after_three_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hconf := (List.all_eq_true.mp checked_root_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  obtain ⟨hW,_hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd hL hconf
  have hrow := (List.all_eq_true.mp checked_rows.2.2)
    (wordPrefix (columnSum d L) 5) hcurrent
  have hk := (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
  rcases Bool.or_eq_true_iff.mp hk with hmiddle | hold
  · have hp : wordPrefix (columnSum e W) 5 ∈ middleRoots := of_decide_eq_true hmiddle
    have htime := middle_time_one n (t-1) hn e W he (by omega) hp
    omega
  · have htime := known_time_le n (t-1) 1 hn e W he (by omega) hold
    omega


theorem actual196_no_cut_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hconf := (List.all_eq_true.mp checked_root_shapes)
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

end P196.Direct196Nongrowth.ElevenOlderTwoRankCuts
