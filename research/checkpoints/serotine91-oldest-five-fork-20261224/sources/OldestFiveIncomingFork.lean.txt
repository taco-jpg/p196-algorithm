import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.NeighborFiveRankCertificate

/-! The saved sixteen-source fork before [1,3,10,13,11].
The existing accepted five-rank/cut families remove no listed source.
The numerical interface retains the SAME supplied canonical predecessor.
No full ancestry realization or ordinary196 exclusion is asserted. -/
namespace P196.Direct196Nongrowth.OldestFiveIncomingFork
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def forkSources : List Word := [[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]]

theorem checked_fork_rows :
    (SevenColumn.prefixPredecessors [1,3,10,13,11]).all
      (fun w => decide (w ∈ forkSources)) = true ∧
    forkSources.all (fun w => decide
      (w.length = 5 ∧ w[0]! = 10 ∧
      w[0]! ≠ w[4]! ∧ w[1]! ≠ w[4]! ∧
      w[2]! ≠ w[4]! ∧ w[3]! ≠ w[4]! ∧
      lookup NeighborFiveRankCertificate.rankTree w = none ∧
      lookup EarlierFiveAncestryCuts.rankTree w = none ∧
      w ∉ GrandparentNongrowthFiveCuts.cutRoots)) = true := by
  decide

private theorem source_spec (w : Word) (hw : w ∈ forkSources) :
    w.length = 5 ∧ w[0]! = 10 ∧
      w[0]! ≠ w[4]! ∧ w[1]! ≠ w[4]! ∧
      w[2]! ≠ w[4]! ∧ w[3]! ≠ w[4]! ∧
      lookup NeighborFiveRankCertificate.rankTree w = none ∧
      lookup EarlierFiveAncestryCuts.rankTree w = none ∧
      w ∉ GrandparentNongrowthFiveCuts.cutRoots := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked_fork_rows.2) w hw)

theorem numeric_predecessor
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [1,3,10,13,11]) :
    9 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ forkSources ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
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
  have hWmin : 5 ≤ W := by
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
  have hactual := actual_mem_prefixPredecessors q W 5 ha (by decide) hWmin
  have htarget : wordPrefix q 5 ∈ SevenColumn.prefixPredecessors [1,3,10,13,11] := by
    simpa only [hprefix,hcurrent] using hactual
  have hsource : wordPrefix q 5 ∈ forkSources :=
    of_decide_eq_true ((List.all_eq_true.mp checked_fork_rows.1) (wordPrefix q 5) htarget)
  obtain ⟨_hlen,h0,h04,h14,h24,h34,_hold,_hearly,_hgrowth⟩ :=
    source_spec (wordPrefix q 5) hsource
  change q 0 = 10 at h0
  change q 0 ≠ q 4 at h04
  change q 1 ≠ q 4 at h14
  change q 2 ≠ q 4 at h24
  change q 3 ≠ q 4 at h34
  have hW9 : 9 ≤ W := by
    by_cases hwide : 9 ≤ W
    · exact hwide
    · have hcases : W = 5 ∨ W = 6 ∨ W = 7 ∨ W = 8 := by omega
      rcases hcases with h5 | h6 | h7 | h8
      · have hs := ha.2.2.2.1 0 ha.1
        have heq : q 0 = q 4 := by simpa only [h5] using hs
        exact False.elim (h04 heq)
      · have hs := ha.2.2.2.1 1 (by omega)
        have heq : q 1 = q 4 := by simpa only [h6] using hs
        exact False.elim (h14 heq)
      · have hs := ha.2.2.2.1 2 (by omega)
        have heq : q 2 = q 4 := by simpa only [h7] using hs
        exact False.elim (h24 heq)
      · have hs := ha.2.2.2.1 3 (by omega)
        have heq : q 3 = q 4 := by simpa only [h8] using hs
        exact False.elim (h34 heq)
  have hg := OverflowNormalizationNine.outer_large_overflow q W ha (by omega)
  have hLW : L = W+1 := by simpa [nextWidth,hg] using hw.symm
  exact ⟨hW9,hsource,hg,hLW⟩

#print axioms checked_fork_rows
#print axioms numeric_predecessor
end P196.Direct196Nongrowth.OldestFiveIncomingFork
