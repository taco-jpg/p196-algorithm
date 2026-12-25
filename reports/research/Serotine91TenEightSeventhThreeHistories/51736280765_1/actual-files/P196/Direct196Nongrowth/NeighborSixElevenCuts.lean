import P196.Direct196Nongrowth.NeighborFiveRankCertificate
import P196.Direct196Nongrowth.NeighborSixImmediateCuts

/-!
Eleven additional six-prefix ancestry cuts from saved closure0de136c0.
Exactly31 new six rows are checked against the complete existing inverse.
The twelve accepted five-prefix projections and one accepted six-prefix leaf
are reused through their original checked_rows theorems, never re-enumerated.
All ordinary-orbit transports keep one actual canonical predecessor.
Complete excluded source; UNCOMPILED until the strict native verification gate.
-/
namespace P196.Direct196Nongrowth.NeighborSixElevenCuts

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.NeighborFiveRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def cutRoots : List Word :=
  [[10,6,9,1,8,0],[10,6,9,1,8,1],[10,6,9,1,8,10],[10,6,9,1,17,1],[10,6,9,2,2,12],[10,6,9,2,11,3],[10,6,9,2,11,12],[10,6,9,2,11,4],[10,6,9,2,11,13],[10,6,9,2,11,5],[10,6,9,2,11,14]]

def oldLeaf : Word := [5,3,4,11,0,16]

def newRankTree : RankTree :=
  (RankTree.node 59848843 [5,3,4,11,5,2] 2
  (RankTree.node 59299674 [4,18,0,10,0,9] 2
  (RankTree.node 53512464 [2,11,11,14,18,9] 1
  (RankTree.node 53172780 [2,9,0,5,0,7] 1
  (RankTree.node 53172777 [2,9,0,5,0,4] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53188298 [2,9,2,10,0,2] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53512513 [2,11,11,15,2,1] 1
  (RankTree.node 53512512 [2,11,11,15,2,0] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53512515 [2,11,11,15,2,3] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 59848642 [5,3,4,10,13,10] 2
  (RankTree.node 59330373 [4,18,5,0,1,4] 2
  (RankTree.node 59299679 [4,18,0,10,0,14] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59848641 [5,3,4,10,13,9] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59848727 [5,3,4,10,18,0] 2
  (RankTree.node 59848646 [5,3,4,10,13,14] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59848842 [5,3,4,11,5,1] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 72651213 [10,6,9,1,17,1] 3
  (RankTree.node 71491404 [9,16,11,0,2,9] 3
  (RankTree.node 59848848 [5,3,4,11,5,7] 2
  (RankTree.node 59848847 [5,3,4,11,5,6] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71429673 [9,16,2,0,2,9] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72651042 [10,6,9,1,8,1] 3
  (RankTree.node 72651041 [10,6,9,1,8,0] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72651051 [10,6,9,1,8,10] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 72651464 [10,6,9,2,11,5] 3
  (RankTree.node 72651462 [10,6,9,2,11,3] 3
  (RankTree.node 72651300 [10,6,9,2,2,12] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72651463 [10,6,9,2,11,4] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72651472 [10,6,9,2,11,13] 3
  (RankTree.node 72651471 [10,6,9,2,11,12] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72651473 [10,6,9,2,11,14] 3
  RankTree.empty
  RankTree.empty)))))

def mixedLookup (w : Word) : Option Nat :=
  match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree (w.take 5) with
  | some r => some r
  | none => if w = oldLeaf then some 0 else lookup newRankTree w

def mixedBelow (r : Nat) (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some s => decide (s < r)

def checkNewRow (p : Word) (r : Nat) : Bool :=
  (SevenColumn.prefixPredecessors p).all (mixedBelow r)

private theorem checked_row_00 :
    checkNewRow [2,9,0,5,0,4] 1 = true := by
  decide

private theorem checked_row_01 :
    checkNewRow [2,9,0,5,0,7] 1 = true := by
  decide

private theorem checked_row_02 :
    checkNewRow [2,9,2,10,0,2] 1 = true := by
  decide

private theorem checked_row_03 :
    checkNewRow [2,11,11,14,18,9] 1 = true := by
  decide

private theorem checked_row_04 :
    checkNewRow [2,11,11,15,2,0] 1 = true := by
  decide

private theorem checked_row_05 :
    checkNewRow [2,11,11,15,2,1] 1 = true := by
  decide

private theorem checked_row_06 :
    checkNewRow [2,11,11,15,2,3] 1 = true := by
  decide

private theorem checked_row_07 :
    checkNewRow [4,18,0,10,0,9] 2 = true := by
  decide

private theorem checked_row_08 :
    checkNewRow [4,18,0,10,0,14] 2 = true := by
  decide

private theorem checked_row_09 :
    checkNewRow [4,18,5,0,1,4] 2 = true := by
  decide

private theorem checked_row_10 :
    checkNewRow [5,3,4,10,13,9] 2 = true := by
  decide

private theorem checked_row_11 :
    checkNewRow [5,3,4,10,13,10] 2 = true := by
  decide

private theorem checked_row_12 :
    checkNewRow [5,3,4,10,13,14] 2 = true := by
  decide

private theorem checked_row_13 :
    checkNewRow [5,3,4,10,18,0] 2 = true := by
  decide

private theorem checked_row_14 :
    checkNewRow [5,3,4,11,5,1] 2 = true := by
  decide

private theorem checked_row_15 :
    checkNewRow [5,3,4,11,5,2] 2 = true := by
  decide

private theorem checked_row_16 :
    checkNewRow [5,3,4,11,5,6] 2 = true := by
  decide

private theorem checked_row_17 :
    checkNewRow [5,3,4,11,5,7] 2 = true := by
  decide

private theorem checked_row_18 :
    checkNewRow [9,16,2,0,2,9] 3 = true := by
  decide

private theorem checked_row_19 :
    checkNewRow [9,16,11,0,2,9] 3 = true := by
  decide

private theorem checked_row_20 :
    checkNewRow [10,6,9,1,8,0] 3 = true := by
  decide

private theorem checked_row_21 :
    checkNewRow [10,6,9,1,8,1] 3 = true := by
  decide

private theorem checked_row_22 :
    checkNewRow [10,6,9,1,8,10] 3 = true := by
  decide

private theorem checked_row_23 :
    checkNewRow [10,6,9,1,17,1] 3 = true := by
  decide

private theorem checked_row_24 :
    checkNewRow [10,6,9,2,2,12] 4 = true := by
  decide

private theorem checked_row_25 :
    checkNewRow [10,6,9,2,11,3] 3 = true := by
  decide

private theorem checked_row_26 :
    checkNewRow [10,6,9,2,11,4] 3 = true := by
  decide

private theorem checked_row_27 :
    checkNewRow [10,6,9,2,11,5] 3 = true := by
  decide

private theorem checked_row_28 :
    checkNewRow [10,6,9,2,11,12] 3 = true := by
  decide

private theorem checked_row_29 :
    checkNewRow [10,6,9,2,11,13] 3 = true := by
  decide

private theorem checked_row_30 :
    checkNewRow [10,6,9,2,11,14] 3 = true := by
  decide

/-- Only the31 new inverse rows are evaluated by the preceding certificates. -/
theorem checked_new_rows :
    newRankTree.All (fun p r => checkNewRow p r = true) := by
  exact ⟨⟨⟨⟨⟨True.intro, checked_row_00, True.intro⟩, checked_row_01, ⟨True.intro, checked_row_02, True.intro⟩⟩, checked_row_03, ⟨⟨True.intro, checked_row_04, True.intro⟩, checked_row_05, ⟨True.intro, checked_row_06, True.intro⟩⟩⟩, checked_row_07, ⟨⟨⟨True.intro, checked_row_08, True.intro⟩, checked_row_09, ⟨True.intro, checked_row_10, True.intro⟩⟩, checked_row_11, ⟨⟨True.intro, checked_row_12, True.intro⟩, checked_row_13, ⟨True.intro, checked_row_14, True.intro⟩⟩⟩⟩, checked_row_15, ⟨⟨⟨⟨True.intro, checked_row_16, True.intro⟩, checked_row_17, ⟨True.intro, checked_row_18, True.intro⟩⟩, checked_row_19, ⟨⟨True.intro, checked_row_20, True.intro⟩, checked_row_21, ⟨True.intro, checked_row_22, True.intro⟩⟩⟩, checked_row_23, ⟨⟨⟨True.intro, checked_row_24, True.intro⟩, checked_row_25, ⟨True.intro, checked_row_26, True.intro⟩⟩, checked_row_27, ⟨⟨True.intro, checked_row_28, True.intro⟩, checked_row_29, ⟨True.intro, checked_row_30, True.intro⟩⟩⟩⟩⟩

/-- Full reversal conflict covers even rows whose first and last agree. -/
theorem checked_new_widths :
    newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) := by
  decide

def checkMixedInitial (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some r => decide (r ≤ 4)

theorem checked_initials : cutRoots.all checkMixedInitial = true := by
  decide

private theorem mixedBelow_sound {w : Word} {r : Nat}
    (h : mixedBelow r w = true) :
    ∃ s, mixedLookup w = some s ∧ s < r := by
  unfold mixedBelow at h
  split at h
  · contradiction
  · rename_i s hs
    exact ⟨s,hs,of_decide_eq_true h⟩

private theorem new_rows_closed {p q : Word} {r : Nat}
    (hp : lookup newRankTree p = some r)
    (hq : q ∈ SevenColumn.prefixPredecessors p) :
    ∃ s, mixedLookup q = some s ∧ s < r := by
  have hrow := lookup_all checked_new_rows hp
  exact mixedBelow_sound ((List.all_eq_true.mp hrow) q hq)

private theorem initial_bound (w : Word) (hw : w ∈ cutRoots) :
    ∃ r, mixedLookup w = some r ∧ r ≤ 4 := by
  have h := (List.all_eq_true.mp checked_initials) w hw
  unfold checkMixedInitial at h
  split at h
  · contradiction
  · rename_i r hr
    exact ⟨r,hr,of_decide_eq_true h⟩

private theorem take_five_prefix_six (q : Nat → Nat) :
    (wordPrefix q 6).take 5 = wordPrefix q 5 := by
  rfl

private theorem old_leaf_lookup :
    lookup P196.Direct196Nongrowth.NeighborSixImmediateCuts.rankTree oldLeaf = some 0 := by
  decide

private theorem old_leaf_no_predecessor (q : Word)
    (hq : q ∈ SevenColumn.prefixPredecessors oldLeaf) : False := by
  obtain ⟨s,_hs,hlt⟩ := checkedRows_closed
    P196.Direct196Nongrowth.NeighborSixImmediateCuts.checked_rows old_leaf_lookup hq
  omega

/-- Every stored row conflicts with genuine widths five and six. -/
private theorem five_stored_width_seven (q : Nat → Nat) (L r : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hr : lookup rankTree (wordPrefix q 5) = some r) : 7 ≤ L := by
  have hstored := lookup_all checked_widths hr
  have hconf := hstored.2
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

/-- Lookup at an actual positive orbit row bounds its time by its stored rank.
The induction retains one actual canonical predecessor at each step. -/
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
      have hL7 := five_stored_width_seven (columnSum d L) L r haTarget hL hr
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

/-- Width6 would force all three reflected pairs, hence a palindromic six-word. -/
private theorem nonpal_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hne : wordPrefix q 6 ≠ (wordPrefix q 6).reverse) : 7 ≤ L := by
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hsix : L = 6 := by omega
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have he0 : q 0 = q 5 := by simpa only [hsix] using hs0
    have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
    have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
    apply False.elim
    apply hne
    change [q 0,q 1,q 2,q 3,q 4,q 5] = [q 5,q 4,q 3,q 2,q 1,q 0]
    rw [he0,he1,he2]

/-- The inverse membership comes from this same ordinary canonical predecessor. -/
private theorem canonical_predecessor_six
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) d L) (hL : 7 ≤ L) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W hs
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W hs (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf ht
  have hW6 : 6 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 6 = wordPrefix (columnSum d L) 6 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4,nextColumns q W 5] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega)]
  have hmem : wordPrefix q 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
    rw [← hprefix]
    exact actual_mem_prefixPredecessors q W 6 ha (by decide) hW6
  exact ⟨hW6,hmem⟩

/-- Reused old branches and new31-node closure all bound the same actual orbit age. -/
theorem numeric_time_le_mixed_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      mixedLookup (wordPrefix (columnSum d L) 6) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
      cases h5 : lookup rankTree ((wordPrefix (columnSum d L) 6).take 5) with
      | some s =>
          have heq : s = r := Option.some.inj (by
            simpa only [mixedLookup,h5] using hr)
          have h5' : lookup rankTree (wordPrefix (columnSum d L) 5) = some s := by
            simpa only [take_five_prefix_six] using h5
          have htime := five_orbit_time_le_rank n hn (t+1) d L s hd (by omega) h5'
          omega
      | none =>
          have hcase : wordPrefix (columnSum d L) 6 = oldLeaf ∨
              lookup newRankTree (wordPrefix (columnSum d L) 6) = some r := by
            by_cases hleaf : wordPrefix (columnSum d L) 6 = oldLeaf
            · exact Or.inl hleaf
            · exact Or.inr (by simpa [mixedLookup,h5,hleaf] using hr)
          rcases hcase with hleaf | hnew
          · have hne : wordPrefix (columnSum d L) 6 ≠
                (wordPrefix (columnSum d L) 6).reverse := by
              rw [hleaf]
              decide
            have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL hne
            obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
            obtain ⟨_hW6,hmem⟩ := canonical_predecessor_six (orbit n t) e d W L he hd hL7
            rw [hleaf] at hmem
            exact False.elim (old_leaf_no_predecessor (wordPrefix (columnSum e W) 6) hmem)
          · have hstored := lookup_all checked_new_widths hnew
            have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL hstored.2
            obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
            obtain ⟨hW6,hmem⟩ := canonical_predecessor_six (orbit n t) e d W L he hd hL7
            obtain ⟨s,hs,hsr⟩ := new_rows_closed hnew hmem
            have htime : t ≤ s := ih e W s he hW6 hs
            omega

/-- These eleven incoming alternatives are absent at positive-orbit age at least5. -/
theorem numeric_after_five_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 6 ∈ cutRoots) := by
  intro hbad
  obtain ⟨r,hr,hr4⟩ := initial_bound (wordPrefix (columnSum d L) 6) hbad
  have htime := numeric_time_le_mixed_rank n hn t d L r hd hL hr
  omega

#print axioms checked_new_rows
#print axioms checked_new_widths
#print axioms checked_initials
#print axioms numeric_time_le_mixed_rank
#print axioms numeric_after_five_no_cut_prefix

end P196.Direct196Nongrowth.NeighborSixElevenCuts
