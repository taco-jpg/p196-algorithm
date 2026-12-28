import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.Actual196VariableWidthRank

/-! SOURCE_ONLY_UNCOMPILED. The saved25-node closure gives rank5 for
[8,7,17,12,8,14]. The seven saved M rows retain seven correlated N alternatives.
No inverse or rank propagation is claimed. No certificate row overlaps the
held78-node or38-node certificates. Survivors are not realizability assertions. -/
namespace Direct196Nongrowth.FirstJSixColumnImmediateNCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sevenMTargets : List Word := [[16,15,6,5,18,9],[16,15,15,5,18,9],[16,15,15,14,18,9],[16,15,6,5,9,0],[16,15,15,5,9,0],[16,15,15,5,18,0],[16,15,15,14,18,0]]

def savedRows : List (Word × List Word) :=
[
  ([16,15,6,5,18,9], [[8,7,13,2,9,4]]),
  ([16,15,15,5,18,9], [[8,7,17,12,8,9],[8,7,17,12,8,14]]),
  ([16,15,15,14,18,9], [[8,7,17,16,18,14]]),
  ([16,15,6,5,9,0], [[8,7,13,2,4,10]]),
  ([16,15,15,5,9,0], [[8,7,17,12,4,0]]),
  ([16,15,15,5,18,0], [[8,7,17,12,8,10]]),
  ([16,15,15,14,18,0], [[8,7,17,16,18,9]])
]

def survivingMNPairs : List (Word × Word) :=
[
  ([16,15,6,5,18,9], [8,7,13,2,9,4]),
  ([16,15,15,5,18,9], [8,7,17,12,8,9]),
  ([16,15,15,14,18,9], [8,7,17,16,18,14]),
  ([16,15,6,5,9,0], [8,7,13,2,4,10]),
  ([16,15,15,5,9,0], [8,7,17,12,4,0]),
  ([16,15,15,5,18,0], [8,7,17,12,8,10]),
  ([16,15,15,14,18,0], [8,7,17,16,18,9])
]

def excludedN : List Word := [[8,7,17,12,8,14]]

def rankTree : RankTree :=
  (RankTree.node 55433559 [3,7,6,16,10,14] 1
    (RankTree.node 51304881 [1,13,12,17,14,17] 0
    (RankTree.node 51141318 [1,12,8,1,13,6] 0
    (RankTree.node 51141316 [1,12,8,1,13,4] 0
    (RankTree.node 51140909 [1,12,8,0,10,15] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 51141317 [1,12,8,1,13,5] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 51304880 [1,13,12,17,14,16] 0
    (RankTree.node 51141321 [1,12,8,1,13,9] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 55113271 [3,4,17,3,6,9] 1
    (RankTree.node 55112457 [3,4,17,1,1,12] 1
    (RankTree.node 51305289 [1,13,12,18,17,7] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 55113276 [3,4,17,3,6,14] 1
    (RankTree.node 55113274 [3,4,17,3,6,12] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 63820876 [6,14,13,13,2,9] 2
    (RankTree.node 63172534 [6,9,14,3,3,4] 2
    (RankTree.node 55434378 [3,7,6,18,15,16] 1
    (RankTree.node 55433561 [3,7,6,16,10,16] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 57470380 [4,3,18,15,13,16] 4
    RankTree.empty
    RankTree.empty))
    (RankTree.node 63174173 [6,9,14,7,13,9] 2
    (RankTree.node 63174168 [6,9,14,7,13,4] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 67888021 [8,7,17,12,8,14] 5
    (RankTree.node 63822515 [6,14,13,17,12,14] 2
    (RankTree.node 63820881 [6,14,13,13,2,14] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 80468828 [13,9,8,16,6,9] 3
    (RankTree.node 80465579 [13,9,8,7,6,9] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty))))

private theorem row_0 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,10,15] 0 = true := by
  decide +kernel

private theorem row_1 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,4] 0 = true := by
  decide +kernel

private theorem row_2 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,5] 0 = true := by
  decide +kernel

private theorem row_3 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,6] 0 = true := by
  decide +kernel

private theorem row_4 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,9] 0 = true := by
  decide +kernel

private theorem row_5 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,16] 0 = true := by
  decide +kernel

private theorem row_6 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,17] 0 = true := by
  decide +kernel

private theorem row_7 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,17,7] 0 = true := by
  decide +kernel

private theorem row_8 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,1,12] 1 = true := by
  decide +kernel

private theorem row_9 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,9] 1 = true := by
  decide +kernel

private theorem row_10 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,12] 1 = true := by
  decide +kernel

private theorem row_11 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,14] 1 = true := by
  decide +kernel

private theorem row_12 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,14] 1 = true := by
  decide +kernel

private theorem row_13 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,16] 1 = true := by
  decide +kernel

private theorem row_14 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,15,16] 1 = true := by
  decide +kernel

private theorem row_15 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,3,18,15,13,16] 4 = true := by
  decide +kernel

private theorem row_16 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,3,4] 2 = true := by
  decide +kernel

private theorem row_17 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,4] 2 = true := by
  decide +kernel

private theorem row_18 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,9] 2 = true := by
  decide +kernel

private theorem row_19 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,9] 2 = true := by
  decide +kernel

private theorem row_20 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,14] 2 = true := by
  decide +kernel

private theorem row_21 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,14] 2 = true := by
  decide +kernel

private theorem row_22 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,7,17,12,8,14] 5 = true := by
  decide +kernel

private theorem row_23 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,9] 3 = true := by
  decide +kernel

private theorem row_24 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,9] 3 = true := by
  decide +kernel

private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  change (((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,10,15] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,4] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,5] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,6] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,16] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,17] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,17,7] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,1,12] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,9] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,12] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,14] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,14] 1 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,16] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,15,16] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,3,18,15,13,16] 4 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,3,4] 2 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,4] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,9] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,9] 2 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,7,17,12,8,14] 5 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,9] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,9] 3 = true ∧ True))))
  exact ⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, ⟨True.intro, row_2, True.intro⟩⟩, row_3, ⟨⟨True.intro, row_4, True.intro⟩, row_5, True.intro⟩⟩, row_6, ⟨⟨⟨True.intro, row_7, True.intro⟩, row_8, True.intro⟩, row_9, ⟨⟨True.intro, row_10, True.intro⟩, row_11, True.intro⟩⟩⟩, row_12, ⟨⟨⟨⟨True.intro, row_13, True.intro⟩, row_14, ⟨True.intro, row_15, True.intro⟩⟩, row_16, ⟨⟨True.intro, row_17, True.intro⟩, row_18, True.intro⟩⟩, row_19, ⟨⟨⟨True.intro, row_20, True.intro⟩, row_21, True.intro⟩, row_22, ⟨⟨True.intro, row_23, True.intro⟩, row_24, True.intro⟩⟩⟩⟩

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration fast_checked_rows
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)

theorem checked_initials : excludedN.all (checkInitial rankTree 5) = true := by
  decide +kernel

theorem numeric196_after55_no_excluded_M
    (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedN := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hroot
  obtain ⟨r, hr, hr5⟩ := checkInitial_sound hc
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
    (hp : p ∈ sevenMTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) :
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
      (fun q => decide (q ∈ excludedN ∨
        (row.1, q) ∈ survivingMNPairs))) = true := by
  decide +kernel

private theorem surviving_predecessor (p q : Word)
    (hp : p ∈ sevenMTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hcut : q ∉ excludedN) :
    (p, q) ∈ survivingMNPairs := by
  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq
  have hRowAllowed := (List.all_eq_true.mp checked_survivors) (p, qs) hRow
  have hEither : q ∈ excludedN ∨ (p, q) ∈ survivingMNPairs :=
    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)
  exact hEither.resolve_left hcut

theorem numeric196_M_predecessor_supported
    (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ sevenMTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingMNPairs := by
  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred
    (numeric196_after55_no_excluded_M t ht d L hd)

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after55_no_excluded_M
#print axioms numeric196_M_predecessor_supported
end Direct196Nongrowth.FirstJSixColumnImmediateNCuts
