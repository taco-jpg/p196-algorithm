import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Agent104P620Witness.FastInverse

/-!
SOURCE_ONLY_UNCOMPILED.
Sixteen saved J roots have ranks between zero and four. Their complete saved
closure has57 nodes and46 edges. Literal comparison found no shared nodes with
the held EarlierFive101, D17196, or F16/H212 trees, so only these57 nodes are used.
The ranks and rows are copied from projection38bb68739d4cabd8405be50a4eedf702a341b835.
No predecessor enumeration or rank propagation was run during construction.
The57 new fast-row kernel obligations below remain unexecuted here.
Existing complete-enumeration and canonical age/width transports are reused.
-/

namespace P196.Direct196Nongrowth.JSixteenFiniteRankCertificate
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
(RankTree.node 3012472 [4,2,3,15,3] 2
(RankTree.node 2744294 [2,1,1,17,10] 1
(RankTree.node 2736318 [1,18,17,15,14] 0
(RankTree.node 2610375 [1,0,10,18,3] 0
(RankTree.node 2610304 [1,0,10,14,8] 0
(RankTree.node 2610163 [1,0,10,7,0] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2610352 [1,0,10,16,18] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2610377 [1,0,10,18,5] 0
(RankTree.node 2610376 [1,0,10,18,4] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2610388 [1,0,10,18,16] 0
RankTree.empty
RankTree.empty)))
(RankTree.node 2744150 [2,1,1,9,18] 1
(RankTree.node 2743885 [2,1,0,15,0] 1
(RankTree.node 2736320 [1,18,17,15,16] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2743886 [2,1,0,15,1] 1
RankTree.empty
RankTree.empty))
(RankTree.node 2744292 [2,1,1,17,8] 1
(RankTree.node 2744245 [2,1,1,14,18] 1
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 3011654 [4,2,1,10,2] 2
(RankTree.node 2989682 [3,17,16,12,13] 1
(RankTree.node 2744316 [2,1,1,18,13] 1
(RankTree.node 2744295 [2,1,1,17,11] 1
RankTree.empty
RankTree.empty)
(RankTree.node 2989679 [3,17,16,12,10] 1
RankTree.empty
RankTree.empty))
(RankTree.node 3011653 [4,2,1,10,1] 2
(RankTree.node 3011652 [4,2,1,10,0] 0
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 3012468 [4,2,3,14,18] 2
(RankTree.node 3012372 [4,2,3,9,17] 2
(RankTree.node 3011655 [4,2,1,10,3] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3012467 [4,2,3,14,17] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3012471 [4,2,3,15,2] 2
(RankTree.node 3012470 [4,2,3,15,1] 2
RankTree.empty
RankTree.empty)
RankTree.empty))))
(RankTree.node 4618275 [16,8,6,0,2] 2
(RankTree.node 3548819 [8,4,7,9,18] 3
(RankTree.node 3547189 [8,4,3,0,3] 3
(RankTree.node 3012515 [4,2,3,17,8] 2
(RankTree.node 3012514 [4,2,3,17,7] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3547187 [8,4,3,0,1] 1
RankTree.empty
RankTree.empty))
(RankTree.node 3547194 [8,4,3,0,8] 3
(RankTree.node 3547191 [8,4,3,0,5] 3
RankTree.empty
RankTree.empty)
(RankTree.node 3548816 [8,4,7,9,15] 3
RankTree.empty
RankTree.empty)))
(RankTree.node 3548827 [8,4,7,10,7] 3
(RankTree.node 3548823 [8,4,7,10,3] 3
(RankTree.node 3548820 [8,4,7,10,0] 0
RankTree.empty
RankTree.empty)
(RankTree.node 3548825 [8,4,7,10,5] 3
RankTree.empty
RankTree.empty))
(RankTree.node 3548913 [8,4,7,14,17] 3
(RankTree.node 3548911 [8,4,7,14,15] 3
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 4621538 [16,8,15,0,16] 4
(RankTree.node 4621524 [16,8,15,0,2] 1
(RankTree.node 4618284 [16,8,6,0,11] 4
(RankTree.node 4618280 [16,8,6,0,7] 4
RankTree.empty
RankTree.empty)
(RankTree.node 4618289 [16,8,6,0,16] 4
RankTree.empty
RankTree.empty))
(RankTree.node 4621533 [16,8,15,0,11] 4
(RankTree.node 4621529 [16,8,15,0,7] 4
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4680011 [16,17,6,0,7] 0
(RankTree.node 4621709 [16,8,15,9,16] 4
(RankTree.node 4621704 [16,8,15,9,11] 4
RankTree.empty
RankTree.empty)
(RankTree.node 4680006 [16,17,6,0,2] 0
RankTree.empty
RankTree.empty))
(RankTree.node 4680020 [16,17,6,0,16] 0
(RankTree.node 4680015 [16,17,6,0,11] 0
RankTree.empty
RankTree.empty)
RankTree.empty)))))

def finiteJRoots : List Word := [[3,17,16,12,10],[16,8,6,0,2],[16,8,6,0,11],[16,8,15,0,2],[16,8,15,0,11],[16,8,15,9,11],[16,17,6,0,2],[16,17,6,0,11],[3,17,16,12,13],[16,8,6,0,7],[16,8,6,0,16],[16,8,15,0,7],[16,8,15,0,16],[16,8,15,9,16],[16,17,6,0,7],[16,17,6,0,16]]

private theorem new_fast_row_000 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,7,0] 0 = true := by
  decide +kernel

private theorem new_fast_row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,14,8] 0 = true := by
  decide +kernel

private theorem new_fast_row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,16,18] 0 = true := by
  decide +kernel

private theorem new_fast_row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,18,3] 0 = true := by
  decide +kernel

private theorem new_fast_row_004 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,18,4] 0 = true := by
  decide +kernel

private theorem new_fast_row_005 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,18,5] 0 = true := by
  decide +kernel

private theorem new_fast_row_006 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,10,18,16] 0 = true := by
  decide +kernel

private theorem new_fast_row_007 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,17,15,14] 0 = true := by
  decide +kernel

private theorem new_fast_row_008 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,17,15,16] 0 = true := by
  decide +kernel

private theorem new_fast_row_009 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,0,15,0] 1 = true := by
  decide +kernel

private theorem new_fast_row_010 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,0,15,1] 1 = true := by
  decide +kernel

private theorem new_fast_row_011 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,1,9,18] 1 = true := by
  decide +kernel

private theorem new_fast_row_012 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,1,14,18] 1 = true := by
  decide +kernel

private theorem new_fast_row_013 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,1,17,8] 1 = true := by
  decide +kernel

private theorem new_fast_row_014 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,1,17,10] 1 = true := by
  decide +kernel

private theorem new_fast_row_015 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,1,17,11] 1 = true := by
  decide +kernel

private theorem new_fast_row_016 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,1,18,13] 1 = true := by
  decide +kernel

private theorem new_fast_row_017 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,16,12,10] 1 = true := by
  decide +kernel

private theorem new_fast_row_018 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,16,12,13] 1 = true := by
  decide +kernel

private theorem new_fast_row_019 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,1,10,0] 0 = true := by
  decide +kernel

private theorem new_fast_row_020 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,1,10,1] 2 = true := by
  decide +kernel

private theorem new_fast_row_021 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,1,10,2] 2 = true := by
  decide +kernel

private theorem new_fast_row_022 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,1,10,3] 2 = true := by
  decide +kernel

private theorem new_fast_row_023 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,9,17] 2 = true := by
  decide +kernel

private theorem new_fast_row_024 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,14,17] 2 = true := by
  decide +kernel

private theorem new_fast_row_025 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,14,18] 2 = true := by
  decide +kernel

private theorem new_fast_row_026 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,15,1] 2 = true := by
  decide +kernel

private theorem new_fast_row_027 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,15,2] 2 = true := by
  decide +kernel

private theorem new_fast_row_028 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,15,3] 2 = true := by
  decide +kernel

private theorem new_fast_row_029 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,17,7] 2 = true := by
  decide +kernel

private theorem new_fast_row_030 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,3,17,8] 2 = true := by
  decide +kernel

private theorem new_fast_row_031 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,3,0,1] 1 = true := by
  decide +kernel

private theorem new_fast_row_032 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,3,0,3] 3 = true := by
  decide +kernel

private theorem new_fast_row_033 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,3,0,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_034 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,3,0,8] 3 = true := by
  decide +kernel

private theorem new_fast_row_035 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,9,15] 3 = true := by
  decide +kernel

private theorem new_fast_row_036 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,9,18] 3 = true := by
  decide +kernel

private theorem new_fast_row_037 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,10,0] 0 = true := by
  decide +kernel

private theorem new_fast_row_038 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,10,3] 3 = true := by
  decide +kernel

private theorem new_fast_row_039 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,10,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_040 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,10,7] 3 = true := by
  decide +kernel

private theorem new_fast_row_041 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,14,15] 3 = true := by
  decide +kernel

private theorem new_fast_row_042 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,4,7,14,17] 3 = true := by
  decide +kernel

private theorem new_fast_row_043 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,6,0,2] 2 = true := by
  decide +kernel

private theorem new_fast_row_044 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,6,0,7] 4 = true := by
  decide +kernel

private theorem new_fast_row_045 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,6,0,11] 4 = true := by
  decide +kernel

private theorem new_fast_row_046 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,6,0,16] 4 = true := by
  decide +kernel

private theorem new_fast_row_047 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,15,0,2] 1 = true := by
  decide +kernel

private theorem new_fast_row_048 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,15,0,7] 4 = true := by
  decide +kernel

private theorem new_fast_row_049 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,15,0,11] 4 = true := by
  decide +kernel

private theorem new_fast_row_050 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,15,0,16] 4 = true := by
  decide +kernel

private theorem new_fast_row_051 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,15,9,11] 4 = true := by
  decide +kernel

private theorem new_fast_row_052 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,8,15,9,16] 4 = true := by
  decide +kernel

private theorem new_fast_row_053 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,17,6,0,2] 0 = true := by
  decide +kernel

private theorem new_fast_row_054 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,17,6,0,7] 0 = true := by
  decide +kernel

private theorem new_fast_row_055 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,17,6,0,11] 0 = true := by
  decide +kernel

private theorem new_fast_row_056 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,17,6,0,16] 0 = true := by
  decide +kernel

theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨True.intro, new_fast_row_000, True.intro⟩, new_fast_row_001, ⟨True.intro, new_fast_row_002, True.intro⟩⟩, new_fast_row_003, ⟨⟨True.intro, new_fast_row_004, True.intro⟩, new_fast_row_005, ⟨True.intro, new_fast_row_006, True.intro⟩⟩⟩, new_fast_row_007, ⟨⟨⟨True.intro, new_fast_row_008, True.intro⟩, new_fast_row_009, ⟨True.intro, new_fast_row_010, True.intro⟩⟩, new_fast_row_011, ⟨⟨True.intro, new_fast_row_012, True.intro⟩, new_fast_row_013, True.intro⟩⟩⟩, new_fast_row_014, ⟨⟨⟨⟨True.intro, new_fast_row_015, True.intro⟩, new_fast_row_016, ⟨True.intro, new_fast_row_017, True.intro⟩⟩, new_fast_row_018, ⟨⟨True.intro, new_fast_row_019, True.intro⟩, new_fast_row_020, True.intro⟩⟩, new_fast_row_021, ⟨⟨⟨True.intro, new_fast_row_022, True.intro⟩, new_fast_row_023, ⟨True.intro, new_fast_row_024, True.intro⟩⟩, new_fast_row_025, ⟨⟨True.intro, new_fast_row_026, True.intro⟩, new_fast_row_027, True.intro⟩⟩⟩⟩, new_fast_row_028, ⟨⟨⟨⟨⟨True.intro, new_fast_row_029, True.intro⟩, new_fast_row_030, ⟨True.intro, new_fast_row_031, True.intro⟩⟩, new_fast_row_032, ⟨⟨True.intro, new_fast_row_033, True.intro⟩, new_fast_row_034, ⟨True.intro, new_fast_row_035, True.intro⟩⟩⟩, new_fast_row_036, ⟨⟨⟨True.intro, new_fast_row_037, True.intro⟩, new_fast_row_038, ⟨True.intro, new_fast_row_039, True.intro⟩⟩, new_fast_row_040, ⟨⟨True.intro, new_fast_row_041, True.intro⟩, new_fast_row_042, True.intro⟩⟩⟩, new_fast_row_043, ⟨⟨⟨⟨True.intro, new_fast_row_044, True.intro⟩, new_fast_row_045, ⟨True.intro, new_fast_row_046, True.intro⟩⟩, new_fast_row_047, ⟨⟨True.intro, new_fast_row_048, True.intro⟩, new_fast_row_049, True.intro⟩⟩, new_fast_row_050, ⟨⟨⟨True.intro, new_fast_row_051, True.intro⟩, new_fast_row_052, ⟨True.intro, new_fast_row_053, True.intro⟩⟩, new_fast_row_054, ⟨⟨True.intro, new_fast_row_055, True.intro⟩, new_fast_row_056, True.intro⟩⟩⟩⟩⟩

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
  exact ⟨⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩⟩⟩

theorem checked_initials :
    finiteJRoots.all (checkInitial rankTree 4) = true := by
  decide +kernel

theorem lookup_sixteen_roots :
    lookup rankTree [3,17,16,12,10] = some 1 ∧
      lookup rankTree [16,8,6,0,2] = some 2 ∧
      lookup rankTree [16,8,6,0,11] = some 4 ∧
      lookup rankTree [16,8,15,0,2] = some 1 ∧
      lookup rankTree [16,8,15,0,11] = some 4 ∧
      lookup rankTree [16,8,15,9,11] = some 4 ∧
      lookup rankTree [16,17,6,0,2] = some 0 ∧
      lookup rankTree [16,17,6,0,11] = some 0 ∧
      lookup rankTree [3,17,16,12,13] = some 1 ∧
      lookup rankTree [16,8,6,0,7] = some 4 ∧
      lookup rankTree [16,8,6,0,16] = some 4 ∧
      lookup rankTree [16,8,15,0,7] = some 4 ∧
      lookup rankTree [16,8,15,0,16] = some 4 ∧
      lookup rankTree [16,8,15,9,16] = some 4 ∧
      lookup rankTree [16,17,6,0,7] = some 0 ∧
      lookup rankTree [16,17,6,0,16] = some 0 := by
  decide +kernel

private theorem rank_age_conflict (t r : Nat)
    (ht : 5 ≤ t) (hr : r ≤ 4) (htr : t ≤ r) : False := by
  omega

/-- Every supplied canonical positive-seed row at age at least five avoids
these sixteen saved J roots. No occurrence of any root is asserted. -/
theorem numeric_after_five_no_sixteen_j_roots
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ finiteJRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr4⟩ := checkInitial_sound hc
  have htime :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
  exact rank_age_conflict t r ht hr4 htime

#print axioms checked_fast_rows
#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms lookup_sixteen_roots
#print axioms numeric_after_five_no_sixteen_j_roots
end P196.Direct196Nongrowth.JSixteenFiniteRankCertificate
