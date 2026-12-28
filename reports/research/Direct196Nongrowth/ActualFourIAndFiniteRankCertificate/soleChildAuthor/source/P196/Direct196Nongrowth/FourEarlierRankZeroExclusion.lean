import P196.Direct196Nongrowth.FourEarlierFifteenPredecessors
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
SOURCE_ONLY_UNCOMPILED.
The saved current prefix has one predecessor, already present at rank zero in
EarlierFiveAncestryCuts. This adapter reuses both saved certificates and the
existing actual-time theorem. All canonical witnesses lie on the SAME orbit.
No inverse scan, rank certificate replay, or actual occurrence is asserted.
-/
namespace P196.Direct196Nongrowth.FourEarlierRankZeroExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem saved_complete_row :
    SevenColumn.prefixPredecessors [2,5,17,14,15] = [[1,2,18,16,17]] := by
  have hmember :
      ([2,5,17,14,15], [[1,2,18,16,17]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows := by
    decide
  exact of_decide_eq_true
    ((List.all_eq_true.mp
      _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows)
      ([2,5,17,14,15], [[1,2,18,16,17]]) hmember)

private theorem saved_rank_zero :
    lookup EarlierFiveAncestryCuts.rankTree [1,2,18,16,17] = some 0 := rfl

private theorem current_width (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hroot : wordPrefix q 5 = [2,5,17,14,15]) : 7 ≤ L := by
  have h1 : q 1 = 5 := congrArg (fun xs : List Nat => xs.getD 1 0) hroot
  have h3 : q 3 = 14 := congrArg (fun xs : List Nat => xs.getD 3 0) hroot
  have h4 : q 4 = 15 := congrArg (fun xs : List Nat => xs.getD 4 0) hroot
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hs := ha.2.2.2.1 1 (by omega)
    have hwidths : L = 5 ∨ L = 6 := by omega
    rcases hwidths with hfive | hsix
    · have heq : q 1 = q 3 := by simpa only [hfive] using hs
      omega
    · have heq : q 1 = q 4 := by simpa only [hsix] using hs
      omega

theorem numeric_after_two_ne_two_five_seventeen_fourteen_fifteen
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ≠ [2,5,17,14,15] := by
  intro hroot
  have hAdm := NormalizationBridge.canonical_admissible (orbit n t) d L hd
  have hL7 := current_width (columnSum d L) L hAdm hL hroot
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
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
  rw [hroot, saved_complete_row] at hmem
  have hchild : wordPrefix q 5 = [1,2,18,16,17] := List.mem_singleton.mp hmem
  have hRank :
      lookup EarlierFiveAncestryCuts.rankTree
        (wordPrefix (columnSum e W) 5) = some 0 := by
    change lookup EarlierFiveAncestryCuts.rankTree (wordPrefix q 5) = some 0
    rw [hchild]
    exact saved_rank_zero
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    EarlierFiveAncestryCuts.rankTree EarlierFiveAncestryCuts.checked_rows
    EarlierFiveAncestryCuts.checked_widths n hn (t-1) e W 0 he (by omega) hRank
  omega

#print axioms numeric_after_two_ne_two_five_seventeen_fourteen_fifteen
end P196.Direct196Nongrowth.FourEarlierRankZeroExclusion
