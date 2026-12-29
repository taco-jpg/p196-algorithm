import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Source-only certificate for eleven O prefixes. All 35 nodes, ranks, and
complete saved rows are copied from projection
b4a53391a9008e812c7c2da83ea9f16999cc3c9f of the existing 4096-row result.
No predecessor enumeration or rank propagation was executed to construct
this source. The private kernel checks are new proof obligations, pending
native verification. The five unranked O alternatives are not excluded.

Complete fast enumeration is transported through the existing membership
equivalence to the original prefix relation. The positive-seed age theorem
reuses EarlierFiveAncestryCuts.numeric_time_le_rank on the SAME supplied row.
-/
namespace P196.Direct196Nongrowth.OElevenSavedRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 3129707 [5,0,5,10,8] 2
  (RankTree.node 2806149 [2,10,2,5,1] 1
  (RankTree.node 2641142 [1,5,1,3,9] 0
  (RankTree.node 2641125 [1,5,1,2,11] 0
  (RankTree.node 2641124 [1,5,1,2,10] 0
  (RankTree.node 2640716 [1,5,0,0,1] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2641126 [1,5,1,2,12] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2648915 [1,6,3,13,11] 0
  (RankTree.node 2641147 [1,5,1,3,14] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2805333 [2,10,0,0,2] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 3128069 [5,0,1,0,4] 2
  (RankTree.node 2806195 [2,10,2,7,9] 1
  (RankTree.node 2806152 [2,10,2,5,4] 1
  (RankTree.node 2806150 [2,10,2,5,2] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2821713 [2,12,7,7,4] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3129702 [5,0,5,10,3] 2
  (RankTree.node 3129698 [5,0,5,9,18] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3129703 [5,0,5,10,4] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 3783297 [10,0,11,0,17] 3
  (RankTree.node 3420470 [7,4,12,18,14] 0
  (RankTree.node 3160744 [5,4,15,9,18] 0
  (RankTree.node 3129793 [5,0,5,14,18] 2
  (RankTree.node 3129708 [5,0,5,10,9] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3160829 [5,4,15,14,8] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3783288 [10,0,11,0,8] 3
  (RankTree.node 3780039 [10,0,2,0,8] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3783289 [10,0,11,0,9] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 3845029 [10,9,11,0,18] 1
  (RankTree.node 3783469 [10,0,11,9,18] 3
  (RankTree.node 3783468 [10,0,11,9,17] 3
  (RankTree.node 3783298 [10,0,11,0,18] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3845028 [10,9,11,0,17] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3845200 [10,9,11,9,18] 3
  (RankTree.node 3845199 [10,9,11,9,17] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4364480 [14,9,5,18,9] 1
  RankTree.empty
  RankTree.empty)))))

def cutRoots : List Word := [
  [10,0,2,0,8],
  [10,0,11,0,8],
  [10,0,11,0,17],
  [10,0,11,9,17],
  [10,9,11,0,17],
  [10,9,11,9,17],
  [10,0,11,0,9],
  [10,0,11,0,18],
  [10,0,11,9,18],
  [10,9,11,0,18],
  [10,9,11,9,18]
]

private theorem fast_row_000 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,0,0,1] 0 = true := by
  decide +kernel

private theorem fast_row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,1,2,10] 0 = true := by
  decide +kernel

private theorem fast_row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,1,2,11] 0 = true := by
  decide +kernel

private theorem fast_row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,1,2,12] 0 = true := by
  decide +kernel

private theorem fast_row_004 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,1,3,9] 0 = true := by
  decide +kernel

private theorem fast_row_005 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,1,3,14] 0 = true := by
  decide +kernel

private theorem fast_row_006 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,6,3,13,11] 0 = true := by
  decide +kernel

private theorem fast_row_007 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,10,0,0,2] 1 = true := by
  decide +kernel

private theorem fast_row_008 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,10,2,5,1] 1 = true := by
  decide +kernel

private theorem fast_row_009 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,10,2,5,2] 1 = true := by
  decide +kernel

private theorem fast_row_010 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,10,2,5,4] 1 = true := by
  decide +kernel

private theorem fast_row_011 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,10,2,7,9] 1 = true := by
  decide +kernel

private theorem fast_row_012 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,12,7,7,4] 1 = true := by
  decide +kernel

private theorem fast_row_013 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,1,0,4] 2 = true := by
  decide +kernel

private theorem fast_row_014 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,5,9,18] 0 = true := by
  decide +kernel

private theorem fast_row_015 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,5,10,3] 2 = true := by
  decide +kernel

private theorem fast_row_016 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,5,10,4] 2 = true := by
  decide +kernel

private theorem fast_row_017 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,5,10,8] 2 = true := by
  decide +kernel

private theorem fast_row_018 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,5,10,9] 2 = true := by
  decide +kernel

private theorem fast_row_019 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,5,14,18] 2 = true := by
  decide +kernel

private theorem fast_row_020 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,15,9,18] 0 = true := by
  decide +kernel

private theorem fast_row_021 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,15,14,8] 2 = true := by
  decide +kernel

private theorem fast_row_022 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,4,12,18,14] 0 = true := by
  decide +kernel

private theorem fast_row_023 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,2,0,8] 3 = true := by
  decide +kernel

private theorem fast_row_024 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,11,0,8] 3 = true := by
  decide +kernel

private theorem fast_row_025 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,11,0,9] 3 = true := by
  decide +kernel

private theorem fast_row_026 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,11,0,17] 3 = true := by
  decide +kernel

private theorem fast_row_027 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,11,0,18] 3 = true := by
  decide +kernel

private theorem fast_row_028 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,11,9,17] 3 = true := by
  decide +kernel

private theorem fast_row_029 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,0,11,9,18] 3 = true := by
  decide +kernel

private theorem fast_row_030 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,11,0,17] 1 = true := by
  decide +kernel

private theorem fast_row_031 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,11,0,18] 1 = true := by
  decide +kernel

private theorem fast_row_032 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,11,9,17] 3 = true := by
  decide +kernel

private theorem fast_row_033 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,11,9,18] 3 = true := by
  decide +kernel

private theorem fast_row_034 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [14,9,5,18,9] 1 = true := by
  decide +kernel

private theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨True.intro, fast_row_000, True.intro⟩, fast_row_001, True.intro⟩, fast_row_002, ⟨True.intro, fast_row_003, True.intro⟩⟩, fast_row_004, ⟨⟨True.intro, fast_row_005, True.intro⟩, fast_row_006, ⟨True.intro, fast_row_007, True.intro⟩⟩⟩, fast_row_008, ⟨⟨⟨⟨True.intro, fast_row_009, True.intro⟩, fast_row_010, True.intro⟩, fast_row_011, ⟨True.intro, fast_row_012, True.intro⟩⟩, fast_row_013, ⟨⟨True.intro, fast_row_014, True.intro⟩, fast_row_015, ⟨True.intro, fast_row_016, True.intro⟩⟩⟩⟩, fast_row_017, ⟨⟨⟨⟨⟨True.intro, fast_row_018, True.intro⟩, fast_row_019, True.intro⟩, fast_row_020, ⟨True.intro, fast_row_021, True.intro⟩⟩, fast_row_022, ⟨⟨True.intro, fast_row_023, True.intro⟩, fast_row_024, ⟨True.intro, fast_row_025, True.intro⟩⟩⟩, fast_row_026, ⟨⟨⟨⟨True.intro, fast_row_027, True.intro⟩, fast_row_028, True.intro⟩, fast_row_029, ⟨True.intro, fast_row_030, True.intro⟩⟩, fast_row_031, ⟨⟨True.intro, fast_row_032, True.intro⟩, fast_row_033, ⟨True.intro, fast_row_034, True.intro⟩⟩⟩⟩⟩

theorem checked_rows :
    CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree)
    (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors)
    checked_fast_rows
    (fun p q h =>
      (SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h)

theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials :
    cutRoots.all (checkInitial rankTree 3) = true := by
  decide

private theorem rank_age_conflict (t r : Nat)
    (ht : 4 ≤ t) (hr : r ≤ 3) (htr : t ≤ r) : False := by
  omega

/-- Every positive-seed canonical row at age at least four avoids the
eleven listed O prefixes. No occurrence premise or new width transport
is introduced, and the five unranked alternatives remain open. -/
theorem numeric_after_four_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc
  have htime :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
  exact rank_age_conflict t r ht hr3 htime

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_four_no_cut_prefix

end P196.Direct196Nongrowth.OElevenSavedRankCuts
