import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.Actual196VariableWidthRank

/-! SOURCE_ONLY_UNCOMPILED. The twelve excluded P roots have saved ranks at most3.
The exact selected closure has27 nodes and18 edges, with no row overlap in the
held M62/N25/O91 proof trees. No auxiliary old rows or old inverse checks are included.
The23 O targets retain47 correlated P pairs across both growth phases.
All ranks and inverse rows are copied from saved data; no new search or rank propagation
is claimed. Surviving words are necessary alternatives, not realizability assertions. -/
namespace Direct196Nongrowth.FirstJSixColumnImmediatePCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def twentyThreeOTargets : List Word := [[4,3,16,10,14,1],[17,9,7,5,3,6],[17,9,7,5,3,15],[17,9,7,14,3,6],[17,9,7,14,3,15],[17,9,7,14,12,6],[17,9,7,14,12,15],[4,3,18,17,18,16],[17,9,7,9,9,5],[17,9,7,18,18,5],[17,9,7,18,18,14],[4,3,16,10,11,14],[4,3,18,15,11,9],[17,9,7,5,3,7],[17,9,7,5,3,16],[17,9,7,14,3,7],[17,9,7,14,3,16],[17,9,7,14,12,7],[17,9,7,14,12,16],[4,3,18,17,18,14],[17,9,7,9,9,0],[17,9,7,18,18,0],[17,9,7,18,18,9]]

def savedRows : List (Word × List Word) :=
[
  ([4,3,16,10,14,1], [[2,1,18,4,17,0],[13,9,6,4,9,11]]),
  ([17,9,7,5,3,6], [[8,9,13,12,1,3],[8,14,13,2,1,13]]),
  ([17,9,7,5,3,15], [[8,9,13,12,1,7],[8,14,13,2,1,17]]),
  ([17,9,7,14,3,6], [[8,9,13,16,11,2],[8,14,13,6,11,12]]),
  ([17,9,7,14,3,15], [[8,9,13,16,11,7],[8,14,13,6,11,17]]),
  ([17,9,7,14,12,6], [[8,9,13,16,15,12],[8,14,13,6,16,2]]),
  ([17,9,7,14,12,15], [[8,9,13,16,15,17],[8,14,13,6,16,7]]),
  ([4,3,18,17,18,16], [[13,9,8,9,9,7],[13,9,8,18,18,7],[13,9,8,18,18,16]]),
  ([17,9,7,9,9,5], [[8,9,13,14,4,2],[8,9,13,14,9,2],[8,14,13,4,4,12],[8,14,13,9,4,2],[8,14,13,9,9,2]]),
  ([17,9,7,18,18,5], [[8,9,13,18,18,12]]),
  ([17,9,7,18,18,14], [[8,9,13,18,18,16]]),
  ([4,3,16,10,11,14], [[2,1,18,4,15,16],[13,9,6,4,7,7],[13,9,6,4,7,16],[13,9,6,4,16,7],[13,9,6,4,16,16],[13,9,6,13,7,7],[13,9,6,13,7,16],[13,9,6,13,16,7],[13,9,6,13,16,16]]),
  ([4,3,18,15,11,9], [[13,9,8,7,4,5],[13,9,8,7,4,14],[13,9,8,7,13,5],[13,9,8,7,13,14],[13,9,8,16,4,5],[13,9,8,16,4,14],[13,9,8,16,13,5],[13,9,8,16,13,14]]),
  ([17,9,7,5,3,7], [[8,9,13,12,1,3],[8,14,13,2,1,13]]),
  ([17,9,7,5,3,16], [[8,9,13,12,1,8],[8,14,13,2,1,18]]),
  ([17,9,7,14,3,7], [[8,9,13,16,11,3],[8,14,13,6,11,13]]),
  ([17,9,7,14,3,16], [[8,9,13,16,11,7],[8,14,13,6,11,17]]),
  ([17,9,7,14,12,7], [[8,9,13,16,15,13],[8,14,13,6,16,3]]),
  ([17,9,7,14,12,16], [[8,9,13,16,15,17],[8,14,13,6,16,7]]),
  ([4,3,18,17,18,14], [[13,9,8,9,9,5],[13,9,8,18,18,5],[13,9,8,18,18,14]]),
  ([17,9,7,9,9,0], [[8,9,13,14,4,0],[8,14,13,4,4,10],[8,14,13,9,4,0]]),
  ([17,9,7,18,18,0], [[8,9,13,18,18,9]]),
  ([17,9,7,18,18,9], [[8,9,13,18,18,14]])
]

def survivingOPPairs : List (Word × Word) :=
[
  ([4,3,16,10,14,1], [13,9,6,4,9,11]),
  ([17,9,7,5,3,6], [8,9,13,12,1,3]),
  ([17,9,7,5,3,15], [8,9,13,12,1,7]),
  ([17,9,7,14,3,6], [8,9,13,16,11,2]),
  ([17,9,7,14,3,6], [8,14,13,6,11,12]),
  ([17,9,7,14,3,15], [8,9,13,16,11,7]),
  ([17,9,7,14,3,15], [8,14,13,6,11,17]),
  ([17,9,7,14,12,6], [8,14,13,6,16,2]),
  ([17,9,7,14,12,15], [8,14,13,6,16,7]),
  ([4,3,18,17,18,16], [13,9,8,9,9,7]),
  ([17,9,7,9,9,5], [8,9,13,14,4,2]),
  ([17,9,7,9,9,5], [8,9,13,14,9,2]),
  ([17,9,7,9,9,5], [8,14,13,4,4,12]),
  ([17,9,7,9,9,5], [8,14,13,9,4,2]),
  ([17,9,7,9,9,5], [8,14,13,9,9,2]),
  ([17,9,7,18,18,5], [8,9,13,18,18,12]),
  ([17,9,7,18,18,14], [8,9,13,18,18,16]),
  ([4,3,16,10,11,14], [13,9,6,4,7,7]),
  ([4,3,16,10,11,14], [13,9,6,4,7,16]),
  ([4,3,16,10,11,14], [13,9,6,4,16,7]),
  ([4,3,16,10,11,14], [13,9,6,4,16,16]),
  ([4,3,16,10,11,14], [13,9,6,13,7,7]),
  ([4,3,16,10,11,14], [13,9,6,13,7,16]),
  ([4,3,16,10,11,14], [13,9,6,13,16,7]),
  ([4,3,16,10,11,14], [13,9,6,13,16,16]),
  ([4,3,18,15,11,9], [13,9,8,7,4,5]),
  ([4,3,18,15,11,9], [13,9,8,7,4,14]),
  ([4,3,18,15,11,9], [13,9,8,7,13,5]),
  ([4,3,18,15,11,9], [13,9,8,7,13,14]),
  ([4,3,18,15,11,9], [13,9,8,16,4,5]),
  ([4,3,18,15,11,9], [13,9,8,16,4,14]),
  ([4,3,18,15,11,9], [13,9,8,16,13,5]),
  ([4,3,18,15,11,9], [13,9,8,16,13,14]),
  ([17,9,7,5,3,7], [8,9,13,12,1,3]),
  ([17,9,7,5,3,16], [8,9,13,12,1,8]),
  ([17,9,7,14,3,7], [8,9,13,16,11,3]),
  ([17,9,7,14,3,7], [8,14,13,6,11,13]),
  ([17,9,7,14,3,16], [8,9,13,16,11,7]),
  ([17,9,7,14,3,16], [8,14,13,6,11,17]),
  ([17,9,7,14,12,7], [8,14,13,6,16,3]),
  ([17,9,7,14,12,16], [8,14,13,6,16,7]),
  ([4,3,18,17,18,14], [13,9,8,9,9,5]),
  ([17,9,7,9,9,0], [8,9,13,14,4,0]),
  ([17,9,7,9,9,0], [8,14,13,4,4,10]),
  ([17,9,7,9,9,0], [8,14,13,9,4,0]),
  ([17,9,7,18,18,0], [8,9,13,18,18,9]),
  ([17,9,7,18,18,9], [8,9,13,18,18,14])
]

def excludedP : List Word := [[2,1,18,4,17,0],[8,14,13,2,1,13],[8,14,13,2,1,17],[8,9,13,16,15,12],[8,9,13,16,15,17],[13,9,8,18,18,7],[13,9,8,18,18,16],[2,1,18,4,15,16],[8,14,13,2,1,18],[8,9,13,16,15,13],[13,9,8,18,18,5],[13,9,8,18,18,14]]

def rankTree : RankTree :=
  (RankTree.node 63822988 [6,14,13,18,18,12] 0
    (RankTree.node 52480018 [2,3,13,5,0,4] 0
    (RankTree.node 52316835 [2,2,8,8,18,12] 1
    (RankTree.node 52253607 [2,1,18,4,15,16] 0
    (RankTree.node 49681358 [1,1,4,4,9,6] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 52253629 [2,1,18,4,17,0] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 52480017 [2,3,13,5,0,3] 0
    (RankTree.node 52316836 [2,2,8,8,18,13] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 57907655 [4,7,6,11,0,6] 1
    (RankTree.node 57587771 [4,4,16,17,17,6] 2
    (RankTree.node 57587770 [4,4,16,17,17,5] 2
    RankTree.empty
    RankTree.empty)
    (RankTree.node 57587773 [4,4,16,17,17,8] 2
    RankTree.empty
    RankTree.empty))
    (RankTree.node 57907658 [4,7,6,11,0,9] 1
    (RankTree.node 57907657 [4,7,6,11,0,8] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 68769088 [8,14,13,2,1,13] 2
    (RankTree.node 68122802 [8,9,13,16,15,12] 3
    (RankTree.node 63822992 [6,14,13,18,18,16] 0
    (RankTree.node 63822989 [6,14,13,18,18,13] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 63822993 [6,14,13,18,18,17] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 68122807 [8,9,13,16,15,17] 3
    (RankTree.node 68122803 [8,9,13,16,15,13] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 80469776 [13,9,8,18,18,7] 1
    (RankTree.node 68769093 [8,14,13,2,1,18] 2
    (RankTree.node 68769092 [8,14,13,2,1,17] 2
    RankTree.empty
    RankTree.empty)
    (RankTree.node 80469774 [13,9,8,18,18,5] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 80469785 [13,9,8,18,18,16] 1
    (RankTree.node 80469783 [13,9,8,18,18,14] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty))))

private theorem row_0 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,4,4,9,6] 0 = true := by
  decide +kernel

private theorem row_1 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,18,4,15,16] 0 = true := by
  decide +kernel

private theorem row_2 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,18,4,17,0] 0 = true := by
  decide +kernel

private theorem row_3 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,8,18,12] 1 = true := by
  decide +kernel

private theorem row_4 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,8,18,13] 1 = true := by
  decide +kernel

private theorem row_5 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,0,3] 0 = true := by
  decide +kernel

private theorem row_6 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,0,4] 0 = true := by
  decide +kernel

private theorem row_7 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,17,17,5] 2 = true := by
  decide +kernel

private theorem row_8 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,17,17,6] 2 = true := by
  decide +kernel

private theorem row_9 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,17,17,8] 2 = true := by
  decide +kernel

private theorem row_10 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,0,6] 1 = true := by
  decide +kernel

private theorem row_11 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,0,8] 1 = true := by
  decide +kernel

private theorem row_12 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,0,9] 1 = true := by
  decide +kernel

private theorem row_13 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,12] 0 = true := by
  decide +kernel

private theorem row_14 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,13] 0 = true := by
  decide +kernel

private theorem row_15 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,16] 0 = true := by
  decide +kernel

private theorem row_16 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,17] 0 = true := by
  decide +kernel

private theorem row_17 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,16,15,12] 3 = true := by
  decide +kernel

private theorem row_18 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,16,15,13] 3 = true := by
  decide +kernel

private theorem row_19 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,16,15,17] 3 = true := by
  decide +kernel

private theorem row_20 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,1,13] 2 = true := by
  decide +kernel

private theorem row_21 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,1,17] 2 = true := by
  decide +kernel

private theorem row_22 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,1,18] 2 = true := by
  decide +kernel

private theorem row_23 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,5] 1 = true := by
  decide +kernel

private theorem row_24 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,7] 1 = true := by
  decide +kernel

private theorem row_25 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,14] 1 = true := by
  decide +kernel

private theorem row_26 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,16] 1 = true := by
  decide +kernel

private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  change (((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,4,4,9,6] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,18,4,15,16] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,18,4,17,0] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,8,18,12] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,8,18,13] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,0,3] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,0,4] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,17,17,5] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,17,17,6] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,17,17,8] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,0,6] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,0,8] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,0,9] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,12] 0 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,13] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,16] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,18,18,17] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,16,15,12] 3 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,16,15,13] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,16,15,17] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,1,13] 2 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,1,17] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,1,18] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,5] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,7] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,14] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,18,18,16] 1 = true ∧ True))))
  exact ⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, ⟨True.intro, row_2, True.intro⟩⟩, row_3, ⟨⟨True.intro, row_4, True.intro⟩, row_5, True.intro⟩⟩, row_6, ⟨⟨⟨True.intro, row_7, True.intro⟩, row_8, ⟨True.intro, row_9, True.intro⟩⟩, row_10, ⟨⟨True.intro, row_11, True.intro⟩, row_12, True.intro⟩⟩⟩, row_13, ⟨⟨⟨⟨True.intro, row_14, True.intro⟩, row_15, ⟨True.intro, row_16, True.intro⟩⟩, row_17, ⟨⟨True.intro, row_18, True.intro⟩, row_19, True.intro⟩⟩, row_20, ⟨⟨⟨True.intro, row_21, True.intro⟩, row_22, ⟨True.intro, row_23, True.intro⟩⟩, row_24, ⟨⟨True.intro, row_25, True.intro⟩, row_26, True.intro⟩⟩⟩⟩

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree) (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors) fast_checked_rows
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)

theorem checked_initials : excludedP.all (checkInitial rankTree 3) = true := by
  decide +kernel

theorem numeric196_after54_no_excluded_P
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedP := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hroot
  obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc
  have htime := Actual196VariableWidthRank.numeric196_time_le_rank
    rankTree 6 (by omega) (by omega) checked_rows
    t (by omega) d L hd r hr
  omega

private theorem checked_coverage :
    savedRows.all (fun row =>
      (SevenColumn.fastPrefixPredecessors row.1).all
        (fun q => decide (q ∈ row.2))) = true := by
  decide +kernel

private theorem predecessor_covered (p q : Word)
    (hp : p ∈ twentyThreeOTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) :
    ∃ qs : List Word, (p, qs) ∈ savedRows ∧ q ∈ qs := by
  change p ∈ savedRows.map Prod.fst at hp
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hp
  have hCoverage := (List.all_eq_true.mp checked_coverage) row hRow
  have hFast : q ∈ SevenColumn.fastPrefixPredecessors row.1 :=
    (SevenColumn.fastPrefixPredecessors_mem_iff).mpr hq
  have hMember : q ∈ row.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hCoverage) q hFast)
  exact ⟨row.2, hRow, hMember⟩


private theorem checked_survivors :
    savedRows.all (fun row => row.2.all
      (fun q => decide (q ∈ excludedP ∨
        (row.1, q) ∈ survivingOPPairs))) = true := by
  decide +kernel

private theorem surviving_predecessor (p q : Word)
    (hp : p ∈ twentyThreeOTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hcut : q ∉ excludedP) :
    (p, q) ∈ survivingOPPairs := by
  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq
  have hRowAllowed := (List.all_eq_true.mp checked_survivors) (p, qs) hRow
  have hEither : q ∈ excludedP ∨ (p, q) ∈ survivingOPPairs :=
    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)
  exact hEither.resolve_left hcut

theorem numeric196_O_predecessor_supported
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ twentyThreeOTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingOPPairs := by
  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred
    (numeric196_after54_no_excluded_P t ht d L hd)

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after54_no_excluded_P
#print axioms numeric196_O_predecessor_supported
end Direct196Nongrowth.FirstJSixColumnImmediatePCuts
