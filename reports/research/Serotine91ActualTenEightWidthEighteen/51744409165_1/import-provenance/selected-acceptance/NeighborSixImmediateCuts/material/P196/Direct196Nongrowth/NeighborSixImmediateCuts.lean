import P196.Agent104P620Witness.PrefixCertificate
import P196.Agent104P620Witness.ActualPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
Three new immediate predecessor cuts from the already-saved six-column graph.
The five stored nodes have ranks at most one. None projects into the accepted
194-node five-column certificate. Each row is checked against the complete
existing inverse; no saved edge list is used as a proof premise.

The private orbit transport follows accepted NeighborFiveActualAncestry:
one same canonical predecessor, actual carry normalization, and preserved
width at every induction step. No inverse implementation is added.
Complete excluded source; native verification has not been performed.
-/
namespace P196.Direct196Nongrowth.NeighborSixImmediateCuts

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 72651212 [10,6,9,1,17,0] 0
  (RankTree.node 59848763 [5,3,4,11,0,17] 0
  (RankTree.node 59848762 [5,3,4,11,0,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72651302 [10,6,9,2,2,14] 1
  (RankTree.node 72651301 [10,6,9,2,2,13] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))

/-- Complete inverse closure of the five new six-column nodes. -/
theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  unfold CheckedRows
  decide

/-- The three immediate alternatives have ranks zero, one, and one. -/
theorem initial_ranks :
    lookup rankTree [10,6,9,1,17,0] = some 0 ∧
    lookup rankTree [10,6,9,2,2,13] = some 1 ∧
    lookup rankTree [10,6,9,2,2,14] = some 1 := by
  decide

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 6 ∧ w[0]! ≠ w[5]!) := by
  decide

private theorem stored_width_seven (q : Nat → Nat) (L r : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hr : lookup rankTree (wordPrefix q 6) = some r) : 7 ≤ L := by
  have hstored := lookup_all checked_widths hr
  have hconf := hstored.2
  change q 0 ≠ q 5 at hconf
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hsix : L = 6 := by omega
    have hs := ha.2.2.2.1 0 (by omega)
    have he : q 0 = q 5 := by simpa only [hsix] using hs
    exact False.elim (hconf he)

/-- The same actual predecessor at each step bounds orbit age by stored rank. -/
private theorem orbit_time_le_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      lookup rankTree (wordPrefix (columnSum d L) 6) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
      have hL7 := stored_width_seven (columnSum d L) L r haTarget hL hr
      obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
      let q : Nat → Nat := columnSum e W
      have ha : Admissible W q :=
        NormalizationBridge.canonical_admissible (orbit n t) e W he
      obtain ⟨f,hf,hrep⟩ := representation_next (orbit n t) e q W he
        (fun _ _ => rfl)
      have hdStep : Canonical (step (orbit n t)) d L := hd
      obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
        (step (orbit n t)) f d (nextWidth q W) L hf hdStep
      have hW6 : 6 ≤ W := by
        unfold nextWidth at hw
        split at hw <;> omega
      have hagree (i : Nat) (hi : i < L) :
          nextColumns q W i = columnSum d L i :=
        (hrep i (by omega)).symm.trans (hcols i (by omega))
      have hprefix :
          wordPrefix (nextColumns q W) 6 = wordPrefix (columnSum d L) 6 := by
        change [nextColumns q W 0, nextColumns q W 1, nextColumns q W 2,
            nextColumns q W 3, nextColumns q W 4, nextColumns q W 5] =
          [columnSum d L 0, columnSum d L 1, columnSum d L 2,
            columnSum d L 3, columnSum d L 4, columnSum d L 5]
        rw [hagree 0 (by omega), hagree 1 (by omega), hagree 2 (by omega),
          hagree 3 (by omega), hagree 4 (by omega), hagree 5 (by omega)]
      have hmem : wordPrefix q 6 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
        rw [← hprefix]
        exact actual_mem_prefixPredecessors q W 6 ha (by decide) (by omega)
      obtain ⟨s,hs,hsr⟩ := checkedRows_closed checked_rows hr hmem
      have htime : t ≤ s := ih e W s he (by omega) hs
      omega

/-- After two positive ordinary steps, none of these three immediate
alternatives can occur. The five focused roots themselves are not excluded. -/
theorem numeric_after_two_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 6 = [10,6,9,1,17,0] ∨
       wordPrefix (columnSum d L) 6 = [10,6,9,2,2,13] ∨
       wordPrefix (columnSum d L) 6 = [10,6,9,2,2,14]) := by
  intro hbad
  have hbound : ∃ r, lookup rankTree (wordPrefix (columnSum d L) 6) = some r ∧
      r ≤ 1 := by
    rcases hbad with h | h | h
    · refine ⟨0, ?_, by decide⟩
      rw [h]
      exact initial_ranks.1
    · refine ⟨1, ?_, by decide⟩
      rw [h]
      exact initial_ranks.2.1
    · refine ⟨1, ?_, by decide⟩
      rw [h]
      exact initial_ranks.2.2
  obtain ⟨r,hr,hr1⟩ := hbound
  have htime := orbit_time_le_rank n hn t d L r hd hL hr
  omega

#print axioms checked_rows
#print axioms initial_ranks
#print axioms numeric_after_two_no_cut_prefix

end P196.Direct196Nongrowth.NeighborSixImmediateCuts
