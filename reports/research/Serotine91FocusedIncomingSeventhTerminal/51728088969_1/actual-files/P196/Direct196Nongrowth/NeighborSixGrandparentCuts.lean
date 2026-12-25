import P196.Direct196Nongrowth.NeighborSixElevenCuts

/-!
Thirty-one additional six-prefix ancestry cuts from saved closure eb101587.
Exactly sixty new inverse rows are checked. Previously certified ranks are
used through NeighborSixElevenCuts.mixedLookup and numeric_time_le_mixed_rank;
no old inverse row is evaluated again.
The two private width/canonical-predecessor helpers are copied unchanged from
the excluded ElevenCuts source e1013e96. All ordinary-orbit steps retain the
same actual canonical predecessor.
Complete excluded source; UNCOMPILED until the strict native verification gate.
-/
namespace P196.Direct196Nongrowth.NeighborSixGrandparentCuts

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def cutRoots : List Word :=
  [[5,3,4,10,18,4],[5,3,4,10,18,9],[5,3,4,11,0,11],[9,16,2,0,2,1],[9,16,2,0,2,10],[9,16,2,0,11,1],[9,16,2,0,11,10],[9,16,11,0,2,1],[9,16,11,0,2,10],[9,16,11,0,11,1],[9,16,11,0,11,10],[9,16,11,9,11,1],[5,3,4,11,0,12],[9,16,2,0,2,2],[9,16,2,0,2,11],[9,16,2,0,11,2],[9,16,2,0,11,11],[9,16,11,0,2,2],[9,16,11,0,2,11],[9,16,11,0,11,2],[9,16,11,0,11,11],[9,16,11,9,11,2],[9,16,2,0,2,3],[9,16,2,0,2,12],[9,16,2,0,11,3],[9,16,2,0,11,12],[9,16,11,0,2,3],[9,16,11,0,2,12],[9,16,11,0,11,3],[9,16,11,0,11,12],[9,16,11,9,11,3]]

def newRankTree : RankTree :=
  (RankTree.node 59848736 [5,3,4,10,18,9] 2
  (RankTree.node 59299760 [4,18,0,10,5,0] 2
  (RankTree.node 53188342 [2,9,2,10,2,8] 1
  (RankTree.node 53188296 [2,9,2,10,0,0] 0
  (RankTree.node 53172778 [2,9,0,5,0,5] 1
  (RankTree.node 50120777 [1,4,11,5,13,12] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53172781 [2,9,0,5,0,8] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53188339 [2,9,2,10,2,5] 1
  (RankTree.node 53188299 [2,9,2,10,0,3] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53188341 [2,9,2,10,2,7] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 59299675 [4,18,0,10,0,10] 2
  (RankTree.node 53512466 [2,11,11,14,18,11] 1
  (RankTree.node 53189156 [2,9,2,12,7,5] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53512469 [2,11,11,14,18,14] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59299680 [4,18,0,10,0,15] 2
  (RankTree.node 59299676 [4,18,0,10,0,11] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59299681 [4,18,0,10,0,16] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 59330455 [4,18,5,0,5,10] 2
  (RankTree.node 59330369 [4,18,5,0,1,0] 1
  (RankTree.node 59299765 [4,18,0,10,5,5] 2
  (RankTree.node 59299761 [4,18,0,10,5,1] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59299766 [4,18,0,10,5,6] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59330374 [4,18,5,0,1,5] 2
  (RankTree.node 59330370 [4,18,5,0,1,1] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59330375 [4,18,5,0,1,6] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 59332089 [4,18,5,4,15,10] 2
  (RankTree.node 59330460 [4,18,5,0,5,15] 2
  (RankTree.node 59330456 [4,18,5,0,5,11] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59330461 [4,18,5,0,5,16] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59848731 [5,3,4,10,18,4] 2
  (RankTree.node 59332090 [4,18,5,4,15,11] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 71491396 [9,16,11,0,2,1] 2
  (RankTree.node 71429676 [9,16,2,0,2,12] 3
  (RankTree.node 71429666 [9,16,2,0,2,2] 3
  (RankTree.node 59848758 [5,3,4,11,0,12] 0
  (RankTree.node 59848757 [5,3,4,11,0,11] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71429665 [9,16,2,0,2,1] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 71429674 [9,16,2,0,2,10] 3
  (RankTree.node 71429667 [9,16,2,0,2,3] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71429675 [9,16,2,0,2,11] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 71429845 [9,16,2,0,11,10] 3
  (RankTree.node 71429837 [9,16,2,0,11,2] 3
  (RankTree.node 71429836 [9,16,2,0,11,1] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71429838 [9,16,2,0,11,3] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 71429847 [9,16,2,0,11,12] 3
  (RankTree.node 71429846 [9,16,2,0,11,11] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 71491569 [9,16,11,0,11,3] 3
  (RankTree.node 71491406 [9,16,11,0,2,11] 3
  (RankTree.node 71491398 [9,16,11,0,2,3] 2
  (RankTree.node 71491397 [9,16,11,0,2,2] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71491405 [9,16,11,0,2,10] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 71491567 [9,16,11,0,11,1] 3
  (RankTree.node 71491407 [9,16,11,0,2,12] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71491568 [9,16,11,0,11,2] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 71494816 [9,16,11,9,11,1] 3
  (RankTree.node 71491577 [9,16,11,0,11,11] 3
  (RankTree.node 71491576 [9,16,11,0,11,10] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 71491578 [9,16,11,0,11,12] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 71494818 [9,16,11,9,11,3] 3
  (RankTree.node 71494817 [9,16,11,9,11,2] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))

def mixedLookup (w : Word) : Option Nat :=
  match P196.Direct196Nongrowth.NeighborSixElevenCuts.mixedLookup w with
  | some r => some r
  | none => lookup newRankTree w

def mixedBelow (r : Nat) (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some s => decide (s < r)

def checkNewRow (p : Word) (r : Nat) : Bool :=
  (SevenColumn.prefixPredecessors p).all (mixedBelow r)

private theorem checked_row_00 :
    checkNewRow [1,4,11,5,13,12] 0 = true := by
  decide

private theorem checked_row_01 :
    checkNewRow [2,9,0,5,0,5] 1 = true := by
  decide

private theorem checked_row_02 :
    checkNewRow [2,9,0,5,0,8] 1 = true := by
  decide

private theorem checked_row_03 :
    checkNewRow [2,9,2,10,0,0] 0 = true := by
  decide

private theorem checked_row_04 :
    checkNewRow [2,9,2,10,0,3] 1 = true := by
  decide

private theorem checked_row_05 :
    checkNewRow [2,9,2,10,2,5] 1 = true := by
  decide

private theorem checked_row_06 :
    checkNewRow [2,9,2,10,2,7] 1 = true := by
  decide

private theorem checked_row_07 :
    checkNewRow [2,9,2,10,2,8] 1 = true := by
  decide

private theorem checked_row_08 :
    checkNewRow [2,9,2,12,7,5] 1 = true := by
  decide

private theorem checked_row_09 :
    checkNewRow [2,11,11,14,18,11] 1 = true := by
  decide

private theorem checked_row_10 :
    checkNewRow [2,11,11,14,18,14] 1 = true := by
  decide

private theorem checked_row_11 :
    checkNewRow [4,18,0,10,0,10] 2 = true := by
  decide

private theorem checked_row_12 :
    checkNewRow [4,18,0,10,0,11] 2 = true := by
  decide

private theorem checked_row_13 :
    checkNewRow [4,18,0,10,0,15] 2 = true := by
  decide

private theorem checked_row_14 :
    checkNewRow [4,18,0,10,0,16] 2 = true := by
  decide

private theorem checked_row_15 :
    checkNewRow [4,18,0,10,5,0] 2 = true := by
  decide

private theorem checked_row_16 :
    checkNewRow [4,18,0,10,5,1] 2 = true := by
  decide

private theorem checked_row_17 :
    checkNewRow [4,18,0,10,5,5] 2 = true := by
  decide

private theorem checked_row_18 :
    checkNewRow [4,18,0,10,5,6] 2 = true := by
  decide

private theorem checked_row_19 :
    checkNewRow [4,18,5,0,1,0] 1 = true := by
  decide

private theorem checked_row_20 :
    checkNewRow [4,18,5,0,1,1] 1 = true := by
  decide

private theorem checked_row_21 :
    checkNewRow [4,18,5,0,1,5] 2 = true := by
  decide

private theorem checked_row_22 :
    checkNewRow [4,18,5,0,1,6] 2 = true := by
  decide

private theorem checked_row_23 :
    checkNewRow [4,18,5,0,5,10] 2 = true := by
  decide

private theorem checked_row_24 :
    checkNewRow [4,18,5,0,5,11] 2 = true := by
  decide

private theorem checked_row_25 :
    checkNewRow [4,18,5,0,5,15] 2 = true := by
  decide

private theorem checked_row_26 :
    checkNewRow [4,18,5,0,5,16] 2 = true := by
  decide

private theorem checked_row_27 :
    checkNewRow [4,18,5,4,15,10] 2 = true := by
  decide

private theorem checked_row_28 :
    checkNewRow [4,18,5,4,15,11] 2 = true := by
  decide

private theorem checked_row_29 :
    checkNewRow [5,3,4,10,18,4] 2 = true := by
  decide

private theorem checked_row_30 :
    checkNewRow [5,3,4,10,18,9] 2 = true := by
  decide

private theorem checked_row_31 :
    checkNewRow [5,3,4,11,0,11] 0 = true := by
  decide

private theorem checked_row_32 :
    checkNewRow [5,3,4,11,0,12] 0 = true := by
  decide

private theorem checked_row_33 :
    checkNewRow [9,16,2,0,2,1] 3 = true := by
  decide

private theorem checked_row_34 :
    checkNewRow [9,16,2,0,2,2] 3 = true := by
  decide

private theorem checked_row_35 :
    checkNewRow [9,16,2,0,2,3] 3 = true := by
  decide

private theorem checked_row_36 :
    checkNewRow [9,16,2,0,2,10] 3 = true := by
  decide

private theorem checked_row_37 :
    checkNewRow [9,16,2,0,2,11] 3 = true := by
  decide

private theorem checked_row_38 :
    checkNewRow [9,16,2,0,2,12] 3 = true := by
  decide

private theorem checked_row_39 :
    checkNewRow [9,16,2,0,11,1] 3 = true := by
  decide

private theorem checked_row_40 :
    checkNewRow [9,16,2,0,11,2] 3 = true := by
  decide

private theorem checked_row_41 :
    checkNewRow [9,16,2,0,11,3] 3 = true := by
  decide

private theorem checked_row_42 :
    checkNewRow [9,16,2,0,11,10] 3 = true := by
  decide

private theorem checked_row_43 :
    checkNewRow [9,16,2,0,11,11] 3 = true := by
  decide

private theorem checked_row_44 :
    checkNewRow [9,16,2,0,11,12] 3 = true := by
  decide

private theorem checked_row_45 :
    checkNewRow [9,16,11,0,2,1] 2 = true := by
  decide

private theorem checked_row_46 :
    checkNewRow [9,16,11,0,2,2] 2 = true := by
  decide

private theorem checked_row_47 :
    checkNewRow [9,16,11,0,2,3] 2 = true := by
  decide

private theorem checked_row_48 :
    checkNewRow [9,16,11,0,2,10] 3 = true := by
  decide

private theorem checked_row_49 :
    checkNewRow [9,16,11,0,2,11] 3 = true := by
  decide

private theorem checked_row_50 :
    checkNewRow [9,16,11,0,2,12] 3 = true := by
  decide

private theorem checked_row_51 :
    checkNewRow [9,16,11,0,11,1] 3 = true := by
  decide

private theorem checked_row_52 :
    checkNewRow [9,16,11,0,11,2] 3 = true := by
  decide

private theorem checked_row_53 :
    checkNewRow [9,16,11,0,11,3] 3 = true := by
  decide

private theorem checked_row_54 :
    checkNewRow [9,16,11,0,11,10] 3 = true := by
  decide

private theorem checked_row_55 :
    checkNewRow [9,16,11,0,11,11] 3 = true := by
  decide

private theorem checked_row_56 :
    checkNewRow [9,16,11,0,11,12] 3 = true := by
  decide

private theorem checked_row_57 :
    checkNewRow [9,16,11,9,11,1] 3 = true := by
  decide

private theorem checked_row_58 :
    checkNewRow [9,16,11,9,11,2] 3 = true := by
  decide

private theorem checked_row_59 :
    checkNewRow [9,16,11,9,11,3] 3 = true := by
  decide

/-- Only the sixty new inverse rows are evaluated by the preceding certificates. -/
theorem checked_new_rows :
    newRankTree.All (fun p r => checkNewRow p r = true) := by
  exact ⟨⟨⟨⟨⟨⟨True.intro, checked_row_00, True.intro⟩, checked_row_01, ⟨True.intro, checked_row_02, True.intro⟩⟩, checked_row_03, ⟨⟨True.intro, checked_row_04, True.intro⟩, checked_row_05, ⟨True.intro, checked_row_06, True.intro⟩⟩⟩, checked_row_07, ⟨⟨⟨True.intro, checked_row_08, True.intro⟩, checked_row_09, ⟨True.intro, checked_row_10, True.intro⟩⟩, checked_row_11, ⟨⟨True.intro, checked_row_12, True.intro⟩, checked_row_13, ⟨True.intro, checked_row_14, True.intro⟩⟩⟩⟩, checked_row_15, ⟨⟨⟨⟨True.intro, checked_row_16, True.intro⟩, checked_row_17, ⟨True.intro, checked_row_18, True.intro⟩⟩, checked_row_19, ⟨⟨True.intro, checked_row_20, True.intro⟩, checked_row_21, ⟨True.intro, checked_row_22, True.intro⟩⟩⟩, checked_row_23, ⟨⟨⟨True.intro, checked_row_24, True.intro⟩, checked_row_25, ⟨True.intro, checked_row_26, True.intro⟩⟩, checked_row_27, ⟨⟨True.intro, checked_row_28, True.intro⟩, checked_row_29, True.intro⟩⟩⟩⟩, checked_row_30, ⟨⟨⟨⟨⟨True.intro, checked_row_31, True.intro⟩, checked_row_32, ⟨True.intro, checked_row_33, True.intro⟩⟩, checked_row_34, ⟨⟨True.intro, checked_row_35, True.intro⟩, checked_row_36, ⟨True.intro, checked_row_37, True.intro⟩⟩⟩, checked_row_38, ⟨⟨⟨True.intro, checked_row_39, True.intro⟩, checked_row_40, ⟨True.intro, checked_row_41, True.intro⟩⟩, checked_row_42, ⟨⟨True.intro, checked_row_43, True.intro⟩, checked_row_44, True.intro⟩⟩⟩, checked_row_45, ⟨⟨⟨⟨True.intro, checked_row_46, True.intro⟩, checked_row_47, ⟨True.intro, checked_row_48, True.intro⟩⟩, checked_row_49, ⟨⟨True.intro, checked_row_50, True.intro⟩, checked_row_51, ⟨True.intro, checked_row_52, True.intro⟩⟩⟩, checked_row_53, ⟨⟨⟨True.intro, checked_row_54, True.intro⟩, checked_row_55, ⟨True.intro, checked_row_56, True.intro⟩⟩, checked_row_57, ⟨⟨True.intro, checked_row_58, True.intro⟩, checked_row_59, True.intro⟩⟩⟩⟩⟩

/-- Full reversal conflict covers all three reflected pairs at width six. -/
theorem checked_new_widths :
    newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) := by
  decide

def checkMixedInitial (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some r => decide (r ≤ 3)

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
    ∃ r, mixedLookup w = some r ∧ r ≤ 3 := by
  have h := (List.all_eq_true.mp checked_initials) w hw
  unfold checkMixedInitial at h
  split at h
  · contradiction
  · rename_i r hr
    exact ⟨r,hr,of_decide_eq_true h⟩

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

/-- Old certificates and the sixty new rows bound one actual positive-orbit age. -/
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
      cases hold : P196.Direct196Nongrowth.NeighborSixElevenCuts.mixedLookup (wordPrefix (columnSum d L) 6) with
      | some s =>
          have heq : s = r := Option.some.inj (by
            simpa only [mixedLookup,hold] using hr)
          have htime := P196.Direct196Nongrowth.NeighborSixElevenCuts.numeric_time_le_mixed_rank
            n hn (t+1) d L s hd hL hold
          omega
      | none =>
          have hnew : lookup newRankTree (wordPrefix (columnSum d L) 6) = some r := by
            simpa only [mixedLookup,hold] using hr
          have haTarget : Admissible L (columnSum d L) :=
            NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
          have hstored := lookup_all checked_new_widths hnew
          have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL hstored.2
          obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
          obtain ⟨hW6,hmem⟩ := canonical_predecessor_six (orbit n t) e d W L he hd hL7
          obtain ⟨s,hs,hsr⟩ := new_rows_closed hnew hmem
          have htime : t ≤ s := ih e W s he hW6 hs
          omega

/-- These thirty-one grandparent alternatives are absent at positive-orbit age four. -/
theorem numeric_after_four_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 6 ∈ cutRoots) := by
  intro hbad
  obtain ⟨r,hr,hr3⟩ := initial_bound (wordPrefix (columnSum d L) 6) hbad
  have htime := numeric_time_le_mixed_rank n hn t d L r hd hL hr
  omega

#print axioms checked_new_rows
#print axioms checked_new_widths
#print axioms checked_initials
#print axioms numeric_time_le_mixed_rank
#print axioms numeric_after_four_no_cut_prefix

end P196.Direct196Nongrowth.NeighborSixGrandparentCuts
