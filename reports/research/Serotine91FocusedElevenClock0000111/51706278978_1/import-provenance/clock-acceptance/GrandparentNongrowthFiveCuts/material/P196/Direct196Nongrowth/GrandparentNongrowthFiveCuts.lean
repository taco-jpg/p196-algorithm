import P196.Agent104P620Witness.PrefixCertificate
import P196.Agent104P620Witness.ActualPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Two five-prefix ancestry obstructions and their SAME-source growth consequence.
The complete five inverse rows are extracted from the existing e3b/eea cache.
The canonical width/age transport follows accepted rank ancestry and is applied
only to this new five-node certificate. No previous certificate is recomputed.
Complete excluded source; all six endpoints require original native acceptance. -/
namespace P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 2799429 [2,9,2,12,7] 1
  (RankTree.node 2799428 [2,9,2,12,6] 1
  (RankTree.node 2637935 [1,4,11,5,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3122741 [4,18,5,4,15] 2
  (RankTree.node 3122739 [4,18,5,4,13] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))

def cutRoots : List Word := [[4,18,5,4,13],[4,18,5,4,15]]

def growthTargets : List Word := [[9,16,11,9,7],[9,16,11,9,11]]

def shortWidthConflict (w : Word) : Bool := decide
  ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧
    (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  unfold CheckedRows
  decide

theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by
  decide

theorem checked_initials : cutRoots.all (checkInitial rankTree 2) = true := by
  decide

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

private theorem five_orbit_time_le_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 5 ≤ L →
      lookup rankTree (wordPrefix (columnSum d L) 5) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
      have hL7 := conflict_width_seven (columnSum d L) L haTarget hL (lookup_all checked_widths hr).2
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
          wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
        change [nextColumns q W 0, nextColumns q W 1, nextColumns q W 2,
            nextColumns q W 3, nextColumns q W 4] =
          [columnSum d L 0, columnSum d L 1, columnSum d L 2,
            columnSum d L 3, columnSum d L 4]
        rw [hagree 0 (by omega), hagree 1 (by omega), hagree 2 (by omega),
          hagree 3 (by omega), hagree 4 (by omega)]
      have hmem : wordPrefix q 5 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
        rw [← hprefix]
        exact actual_mem_prefixPredecessors q W 5 ha (by decide) (by omega)
      obtain ⟨s,hs,hsr⟩ := checkedRows_closed checked_rows hr hmem
      have htime : t ≤ s := ih e W s he (by omega) hs
      omega

theorem numeric_after_three_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr2⟩ := checkInitial_sound hc
  have htime := five_orbit_time_le_rank n hn t d L r hd hL hr
  omega

theorem checked_incoming_rows :
    growthTargets.all (fun p => (SevenColumn.prefixPredecessors p).all
      (fun q => decide (q ∈ cutRoots ∨ q[0]! = 18))) = true := by
  decide

private theorem incoming_row (p q : Word) (hp : p ∈ growthTargets)
    (hq : q ∈ SevenColumn.prefixPredecessors p) :
    q ∈ cutRoots ∨ q[0]! = 18 := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_incoming_rows) p hp)) q hq)

private theorem target_width (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hp : wordPrefix q 5 ∈ growthTargets) :
    7 ≤ L := by
  have checked : growthTargets.all shortWidthConflict = true := by decide
  exact conflict_width_seven q L ha hL ((List.all_eq_true.mp checked) (wordPrefix q 5) hp)

/-- A late actual row with either target five-prefix has a growing SAME predecessor. -/
theorem numeric_after_four_growth
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ growthTargets) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧ carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have hL7 := target_width (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit n t) d L hd) hL hcurrent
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
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q W he (fun _ _ => rfl)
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
    exact actual_mem_prefixPredecessors q W 5 ha (by decide) (by omega)
  have hcut := numeric_after_three_no_cut_prefix n (t-1) hn (by omega) e W he (by omega)
  have hq0 : q 0 = 18 := by
    have hcases := incoming_row (wordPrefix (columnSum d L) 5) (wordPrefix q 5) hcurrent hmem
    rcases hcases with hbad | hgood
    · exact False.elim (hcut hbad)
    · exact hgood
  have hback := carry_bounded q W ha.2.2.1 (W-1) (Nat.sub_le W 1)
  have hlast := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hlast
  have hg : carry q W = 1 := by omega
  have hwidth : nextWidth q W = W+1 := by simp [nextWidth,hg]
  exact ⟨hW6,hq0,hg,hw.symm.trans hwidth⟩

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_three_no_cut_prefix
#print axioms checked_incoming_rows
#print axioms numeric_after_four_growth
end P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts
