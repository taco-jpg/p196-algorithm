import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.Actual196VariableWidthRank
import P196.Direct196Nongrowth.FirstJSixColumnImmediateNCuts

/-! SOURCE_ONLY_UNCOMPILED. The selected O closure has77 nodes and76 edges.
The reusable proof tree has91 nodes: the77 selected nodes plus14 unchanged
N25 auxiliary nodes. All25 N25 rows are copied symbolically;66 rows are new.
The five excluded O roots have rank4, so the actual196 caller bound stays55.
The seven N targets retain23 correlated O pairs across both growth phases.
No inverse search or rank propagation is claimed. Survivors are not realizability assertions. -/
namespace Direct196Nongrowth.FirstJSixColumnImmediateOCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sevenNTargets : List Word := [[8,7,13,2,9,4],[8,7,17,12,8,9],[8,7,17,16,18,14],[8,7,13,2,4,10],[8,7,17,12,4,0],[8,7,17,12,8,10],[8,7,17,16,18,9]]

def savedRows : List (Word × List Word) :=
[
  ([8,7,13,2,9,4], [[4,3,16,10,14,1]]),
  ([8,7,17,12,8,9], [[4,3,18,15,13,14],[17,9,7,5,3,6],[17,9,7,5,3,15],[17,9,7,5,12,6],[17,9,7,5,12,15],[17,9,7,14,3,6],[17,9,7,14,3,15],[17,9,7,14,12,6],[17,9,7,14,12,15]]),
  ([8,7,17,16,18,14], [[4,3,18,17,18,16],[17,9,7,9,9,5],[17,9,7,18,18,5],[17,9,7,18,18,14]]),
  ([8,7,13,2,4,10], [[4,3,16,10,11,14]]),
  ([8,7,17,12,4,0], [[4,3,18,15,11,9]]),
  ([8,7,17,12,8,10], [[4,3,18,15,13,14],[17,9,7,5,3,7],[17,9,7,5,3,16],[17,9,7,5,12,7],[17,9,7,5,12,16],[17,9,7,14,3,7],[17,9,7,14,3,16],[17,9,7,14,12,7],[17,9,7,14,12,16]]),
  ([8,7,17,16,18,9], [[4,3,18,17,18,14],[17,9,7,9,9,0],[17,9,7,18,18,0],[17,9,7,18,18,9]])
]

def survivingNOPairs : List (Word × Word) :=
[
  ([8,7,13,2,9,4], [4,3,16,10,14,1]),
  ([8,7,17,12,8,9], [17,9,7,5,3,6]),
  ([8,7,17,12,8,9], [17,9,7,5,3,15]),
  ([8,7,17,12,8,9], [17,9,7,14,3,6]),
  ([8,7,17,12,8,9], [17,9,7,14,3,15]),
  ([8,7,17,12,8,9], [17,9,7,14,12,6]),
  ([8,7,17,12,8,9], [17,9,7,14,12,15]),
  ([8,7,17,16,18,14], [4,3,18,17,18,16]),
  ([8,7,17,16,18,14], [17,9,7,9,9,5]),
  ([8,7,17,16,18,14], [17,9,7,18,18,5]),
  ([8,7,17,16,18,14], [17,9,7,18,18,14]),
  ([8,7,13,2,4,10], [4,3,16,10,11,14]),
  ([8,7,17,12,4,0], [4,3,18,15,11,9]),
  ([8,7,17,12,8,10], [17,9,7,5,3,7]),
  ([8,7,17,12,8,10], [17,9,7,5,3,16]),
  ([8,7,17,12,8,10], [17,9,7,14,3,7]),
  ([8,7,17,12,8,10], [17,9,7,14,3,16]),
  ([8,7,17,12,8,10], [17,9,7,14,12,7]),
  ([8,7,17,12,8,10], [17,9,7,14,12,16]),
  ([8,7,17,16,18,9], [4,3,18,17,18,14]),
  ([8,7,17,16,18,9], [17,9,7,9,9,0]),
  ([8,7,17,16,18,9], [17,9,7,18,18,0]),
  ([8,7,17,16,18,9], [17,9,7,18,18,9])
]

def excludedO : List Word := [[4,3,18,15,13,14],[17,9,7,5,12,6],[17,9,7,5,12,15],[17,9,7,5,12,7],[17,9,7,5,12,16]]

def rankTree : RankTree :=
  (RankTree.node 57586954 [4,4,16,15,12,6] 2
    (RankTree.node 52316427 [2,2,8,7,16,3] 1
    (RankTree.node 51141338 [1,12,8,1,14,7] 0
    (RankTree.node 51140910 [1,12,8,0,10,16] 0
    (RankTree.node 49766379 [1,1,16,12,0,2] 0
    (RankTree.node 49681163 [1,1,4,3,18,1] 0
    (RankTree.node 49681162 [1,1,4,3,18,0] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 51140909 [1,12,8,0,10,15] 0
    (RankTree.node 49766380 [1,1,16,12,0,3] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 51141317 [1,12,8,1,13,5] 0
    (RankTree.node 51141316 [1,12,8,1,13,4] 0
    (RankTree.node 51140931 [1,12,8,0,11,18] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 51141321 [1,12,8,1,13,9] 0
    (RankTree.node 51141318 [1,12,8,1,13,6] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 51305289 [1,13,12,18,17,7] 0
    (RankTree.node 51304882 [1,13,12,17,14,18] 0
    (RankTree.node 51304881 [1,13,12,17,14,17] 0
    (RankTree.node 51304880 [1,13,12,17,14,16] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 51304903 [1,13,12,17,16,1] 0
    (RankTree.node 51304902 [1,13,12,17,16,0] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 51305312 [1,13,12,18,18,11] 0
    (RankTree.node 51305311 [1,13,12,18,18,10] 0
    (RankTree.node 51305290 [1,13,12,18,17,8] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 52316426 [2,2,8,7,16,2] 1
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 55433559 [3,7,6,16,10,14] 1
    (RankTree.node 55112500 [3,4,17,1,3,17] 1
    (RankTree.node 52480040 [2,3,13,5,1,7] 1
    (RankTree.node 52480039 [2,3,13,5,1,6] 1
    (RankTree.node 52480038 [2,3,13,5,1,5] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 55112459 [3,4,17,1,1,14] 1
    (RankTree.node 55112457 [3,4,17,1,1,12] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 55113274 [3,4,17,3,6,12] 1
    (RankTree.node 55113273 [3,4,17,3,6,11] 1
    (RankTree.node 55113271 [3,4,17,3,6,9] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 55113316 [3,4,17,3,8,16] 1
    (RankTree.node 55113276 [3,4,17,3,6,14] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 55434380 [3,7,6,18,15,18] 1
    (RankTree.node 55433603 [3,7,6,16,13,1] 1
    (RankTree.node 55433563 [3,7,6,16,10,18] 1
    (RankTree.node 55433561 [3,7,6,16,10,16] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 55434378 [3,7,6,18,15,16] 1
    (RankTree.node 55433605 [3,7,6,16,13,3] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 57470378 [4,3,18,15,13,14] 4
    (RankTree.node 55434422 [3,7,6,18,18,3] 1
    (RankTree.node 55434420 [3,7,6,18,18,1] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 57470380 [4,3,18,15,13,16] 4
    RankTree.empty
    RankTree.empty)))))
    (RankTree.node 63822599 [6,14,13,17,17,3] 2
    (RankTree.node 63174173 [6,9,14,7,13,9] 2
    (RankTree.node 63172538 [6,9,14,3,3,8] 2
    (RankTree.node 57907700 [4,7,6,11,2,13] 2
    (RankTree.node 57907698 [4,7,6,11,2,11] 2
    (RankTree.node 57586956 [4,4,16,15,12,8] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 63172534 [6,9,14,3,3,4] 2
    (RankTree.node 57907701 [4,7,6,11,2,14] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 63174167 [6,9,14,7,13,3] 2
    (RankTree.node 63172624 [6,9,14,3,7,18] 0
    (RankTree.node 63172620 [6,9,14,3,7,14] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 63174172 [6,9,14,7,13,8] 2
    (RankTree.node 63174168 [6,9,14,7,13,4] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 63820966 [6,14,13,13,7,4] 2
    (RankTree.node 63820876 [6,14,13,13,2,9] 2
    (RankTree.node 63174258 [6,9,14,7,17,18] 0
    (RankTree.node 63174253 [6,9,14,7,17,13] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 63820885 [6,14,13,13,2,18] 2
    (RankTree.node 63820881 [6,14,13,13,2,14] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 63822515 [6,14,13,17,12,14] 2
    (RankTree.node 63822514 [6,14,13,17,12,13] 2
    (RankTree.node 63820970 [6,14,13,13,7,8] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 63822519 [6,14,13,17,12,18] 2
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 80465749 [13,9,8,7,15,8] 3
    (RankTree.node 68769173 [8,14,13,2,6,3] 3
    (RankTree.node 68121169 [8,9,13,12,5,13] 3
    (RankTree.node 67888021 [8,7,17,12,8,14] 5
    (RankTree.node 63822604 [6,14,13,17,17,8] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 68121174 [8,9,13,12,5,18] 3
    (RankTree.node 68121173 [8,9,13,12,5,17] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 80465578 [13,9,8,7,6,8] 3
    (RankTree.node 68769178 [8,14,13,2,6,8] 3
    (RankTree.node 68769177 [8,14,13,2,6,7] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 80465587 [13,9,8,7,6,17] 3
    (RankTree.node 80465579 [13,9,8,7,6,9] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 80469007 [13,9,8,16,15,17] 3
    (RankTree.node 80468828 [13,9,8,16,6,9] 3
    (RankTree.node 80468827 [13,9,8,16,6,8] 3
    (RankTree.node 80465758 [13,9,8,7,15,17] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 80468998 [13,9,8,16,15,8] 3
    (RankTree.node 80468836 [13,9,8,16,6,17] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 90362514 [17,9,7,5,12,15] 4
    (RankTree.node 90362506 [17,9,7,5,12,7] 4
    (RankTree.node 90362505 [17,9,7,5,12,6] 4
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 90362515 [17,9,7,5,12,16] 4
    RankTree.empty
    RankTree.empty))))))

private theorem copied_rank_row
    (oldTree newTree : RankTree) (p : Word) (r : Nat)
    (hRows : CheckedRows oldTree SevenColumn.prefixPredecessors)
    (hLookup : lookup oldTree p = some r)
    (hPreserve : oldTree.All (fun q s => lookup newTree q = some s)) :
    checkRow newTree SevenColumn.fastPrefixPredecessors p r = true := by
  unfold checkRow
  apply List.all_eq_true.mpr
  intro q hq
  have hqOld : q ∈ SevenColumn.prefixPredecessors p :=
    (SevenColumn.fastPrefixPredecessors_mem_iff).mp hq
  obtain ⟨s, hs, hlt⟩ := checkedRows_closed hRows hLookup hqOld
  have hsNew : lookup newTree q = some s := lookup_all hPreserve hs
  unfold checkBelow
  rw [hsNew]
  exact decide_eq_true hlt


private theorem old_lookup_preserved :
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree.All
      (fun p r => lookup rankTree p = some r) := by
  decide +kernel

private theorem row_0 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,4,3,18,0] 0 = true := by
  decide +kernel

private theorem row_1 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,4,3,18,1] 0 = true := by
  decide +kernel

private theorem row_2 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,16,12,0,2] 0 = true := by
  decide +kernel

private theorem row_3 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,16,12,0,3] 0 = true := by
  decide +kernel

private theorem row_4 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,10,15] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,12,8,0,10,15] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_5 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,10,16] 0 = true := by
  decide +kernel

private theorem row_6 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,11,18] 0 = true := by
  decide +kernel

private theorem row_7 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,4] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,12,8,1,13,4] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_8 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,5] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,12,8,1,13,5] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_9 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,6] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,12,8,1,13,6] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_10 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,9] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,12,8,1,13,9] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_11 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,14,7] 0 = true := by
  decide +kernel

private theorem row_12 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,16] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,13,12,17,14,16] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_13 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,17] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,13,12,17,14,17] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_14 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,18] 0 = true := by
  decide +kernel

private theorem row_15 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,16,0] 0 = true := by
  decide +kernel

private theorem row_16 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,16,1] 0 = true := by
  decide +kernel

private theorem row_17 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,17,7] 0 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [1,13,12,18,17,7] 0
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_18 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,17,8] 0 = true := by
  decide +kernel

private theorem row_19 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,18,10] 0 = true := by
  decide +kernel

private theorem row_20 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,18,11] 0 = true := by
  decide +kernel

private theorem row_21 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,7,16,2] 1 = true := by
  decide +kernel

private theorem row_22 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,7,16,3] 1 = true := by
  decide +kernel

private theorem row_23 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,1,5] 1 = true := by
  decide +kernel

private theorem row_24 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,1,6] 1 = true := by
  decide +kernel

private theorem row_25 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,1,7] 1 = true := by
  decide +kernel

private theorem row_26 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,1,12] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,4,17,1,1,12] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_27 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,1,14] 1 = true := by
  decide +kernel

private theorem row_28 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,3,17] 1 = true := by
  decide +kernel

private theorem row_29 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,9] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,4,17,3,6,9] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_30 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,11] 1 = true := by
  decide +kernel

private theorem row_31 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,12] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,4,17,3,6,12] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_32 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,14] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,4,17,3,6,14] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_33 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,8,16] 1 = true := by
  decide +kernel

private theorem row_34 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,14] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,7,6,16,10,14] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_35 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,16] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,7,6,16,10,16] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_36 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,18] 1 = true := by
  decide +kernel

private theorem row_37 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,13,1] 1 = true := by
  decide +kernel

private theorem row_38 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,13,3] 1 = true := by
  decide +kernel

private theorem row_39 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,15,16] 1 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [3,7,6,18,15,16] 1
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_40 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,15,18] 1 = true := by
  decide +kernel

private theorem row_41 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,18,1] 1 = true := by
  decide +kernel

private theorem row_42 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,18,3] 1 = true := by
  decide +kernel

private theorem row_43 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,3,18,15,13,14] 4 = true := by
  decide +kernel

private theorem row_44 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,3,18,15,13,16] 4 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [4,3,18,15,13,16] 4
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_45 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,15,12,6] 2 = true := by
  decide +kernel

private theorem row_46 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,15,12,8] 2 = true := by
  decide +kernel

private theorem row_47 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,2,11] 2 = true := by
  decide +kernel

private theorem row_48 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,2,13] 2 = true := by
  decide +kernel

private theorem row_49 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,2,14] 2 = true := by
  decide +kernel

private theorem row_50 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,3,4] 2 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [6,9,14,3,3,4] 2
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_51 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,3,8] 2 = true := by
  decide +kernel

private theorem row_52 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,7,14] 2 = true := by
  decide +kernel

private theorem row_53 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,7,18] 0 = true := by
  decide +kernel

private theorem row_54 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,3] 2 = true := by
  decide +kernel

private theorem row_55 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,4] 2 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [6,9,14,7,13,4] 2
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_56 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,8] 2 = true := by
  decide +kernel

private theorem row_57 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,9] 2 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [6,9,14,7,13,9] 2
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_58 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,17,13] 2 = true := by
  decide +kernel

private theorem row_59 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,17,18] 0 = true := by
  decide +kernel

private theorem row_60 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,9] 2 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [6,14,13,13,2,9] 2
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_61 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,14] 2 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [6,14,13,13,2,14] 2
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_62 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,18] 2 = true := by
  decide +kernel

private theorem row_63 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,7,4] 2 = true := by
  decide +kernel

private theorem row_64 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,7,8] 2 = true := by
  decide +kernel

private theorem row_65 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,13] 2 = true := by
  decide +kernel

private theorem row_66 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,14] 2 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [6,14,13,17,12,14] 2
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_67 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,18] 2 = true := by
  decide +kernel

private theorem row_68 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,17,3] 2 = true := by
  decide +kernel

private theorem row_69 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,17,8] 2 = true := by
  decide +kernel

private theorem row_70 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,7,17,12,8,14] 5 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [8,7,17,12,8,14] 5
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_71 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,12,5,13] 3 = true := by
  decide +kernel

private theorem row_72 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,12,5,17] 3 = true := by
  decide +kernel

private theorem row_73 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,12,5,18] 3 = true := by
  decide +kernel

private theorem row_74 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,6,3] 3 = true := by
  decide +kernel

private theorem row_75 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,6,7] 3 = true := by
  decide +kernel

private theorem row_76 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,6,8] 3 = true := by
  decide +kernel

private theorem row_77 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,8] 3 = true := by
  decide +kernel

private theorem row_78 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,9] 3 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [13,9,8,7,6,9] 3
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_79 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,17] 3 = true := by
  decide +kernel

private theorem row_80 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,15,8] 3 = true := by
  decide +kernel

private theorem row_81 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,15,17] 3 = true := by
  decide +kernel

private theorem row_82 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,8] 3 = true := by
  decide +kernel

private theorem row_83 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,9] 3 = true := by
  exact copied_rank_row
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree
    [13,9,8,16,6,9] 3
    Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows
    (by decide +kernel) old_lookup_preserved

private theorem row_84 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,17] 3 = true := by
  decide +kernel

private theorem row_85 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,15,8] 3 = true := by
  decide +kernel

private theorem row_86 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,15,17] 3 = true := by
  decide +kernel

private theorem row_87 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,6] 4 = true := by
  decide +kernel

private theorem row_88 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,7] 4 = true := by
  decide +kernel

private theorem row_89 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,15] 4 = true := by
  decide +kernel

private theorem row_90 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,16] 4 = true := by
  decide +kernel

private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  change (((((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,4,3,18,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,4,3,18,1] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,16,12,0,2] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,1,16,12,0,3] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,10,15] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,10,16] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,11,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,4] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,5] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,6] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,13,9] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,1,14,7] 0 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,16] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,17] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,14,18] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,16,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,17,16,1] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,17,7] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,17,8] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,18,10] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,18,18,11] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,7,16,2] 1 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,2,8,7,16,3] 1 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,1,5] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,1,6] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,3,13,5,1,7] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,1,12] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,1,14] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,3,17] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,9] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,11] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,12] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,6,14] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,3,8,16] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,14] 1 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,16] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,10,18] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,13,1] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,16,13,3] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,15,16] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,15,18] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,18,1] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,18,18,3] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,3,18,15,13,14] 4 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,3,18,15,13,16] 4 = true ∧ True))))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,15,12,6] 2 = true ∧ ((((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,4,16,15,12,8] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,2,11] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,2,13] 2 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,11,2,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,3,4] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,3,8] 2 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,7,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,3,7,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,3] 2 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,4] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,8] 2 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,13,9] 2 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,17,13] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,7,17,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,9] 2 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,2,18] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,7,4] 2 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,13,7,8] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,13] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,14] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,12,18] 2 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,17,3] 2 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,13,17,17,8] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,7,17,12,8,14] 5 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,12,5,13] 3 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,12,5,17] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,9,13,12,5,18] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,6,3] 3 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,6,7] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,14,13,2,6,8] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,8] 3 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,9] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,6,17] 3 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,15,8] 3 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,7,15,17] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,8] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,9] 3 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,6,17] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,15,8] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [13,9,8,16,15,17] 3 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,6] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,7] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,15] 4 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,9,7,5,12,16] 4 = true ∧ True))))))
  exact ⟨⟨⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, True.intro⟩, row_2, ⟨⟨True.intro, row_3, True.intro⟩, row_4, True.intro⟩⟩, row_5, ⟨⟨⟨True.intro, row_6, True.intro⟩, row_7, True.intro⟩, row_8, ⟨⟨True.intro, row_9, True.intro⟩, row_10, True.intro⟩⟩⟩, row_11, ⟨⟨⟨⟨True.intro, row_12, True.intro⟩, row_13, True.intro⟩, row_14, ⟨⟨True.intro, row_15, True.intro⟩, row_16, True.intro⟩⟩, row_17, ⟨⟨⟨True.intro, row_18, True.intro⟩, row_19, True.intro⟩, row_20, ⟨True.intro, row_21, True.intro⟩⟩⟩⟩, row_22, ⟨⟨⟨⟨⟨True.intro, row_23, True.intro⟩, row_24, True.intro⟩, row_25, ⟨⟨True.intro, row_26, True.intro⟩, row_27, True.intro⟩⟩, row_28, ⟨⟨⟨True.intro, row_29, True.intro⟩, row_30, True.intro⟩, row_31, ⟨⟨True.intro, row_32, True.intro⟩, row_33, True.intro⟩⟩⟩, row_34, ⟨⟨⟨⟨True.intro, row_35, True.intro⟩, row_36, True.intro⟩, row_37, ⟨⟨True.intro, row_38, True.intro⟩, row_39, True.intro⟩⟩, row_40, ⟨⟨⟨True.intro, row_41, True.intro⟩, row_42, True.intro⟩, row_43, ⟨True.intro, row_44, True.intro⟩⟩⟩⟩⟩, row_45, ⟨⟨⟨⟨⟨⟨True.intro, row_46, True.intro⟩, row_47, True.intro⟩, row_48, ⟨⟨True.intro, row_49, True.intro⟩, row_50, True.intro⟩⟩, row_51, ⟨⟨⟨True.intro, row_52, True.intro⟩, row_53, True.intro⟩, row_54, ⟨⟨True.intro, row_55, True.intro⟩, row_56, True.intro⟩⟩⟩, row_57, ⟨⟨⟨⟨True.intro, row_58, True.intro⟩, row_59, True.intro⟩, row_60, ⟨⟨True.intro, row_61, True.intro⟩, row_62, True.intro⟩⟩, row_63, ⟨⟨⟨True.intro, row_64, True.intro⟩, row_65, True.intro⟩, row_66, ⟨True.intro, row_67, True.intro⟩⟩⟩⟩, row_68, ⟨⟨⟨⟨⟨True.intro, row_69, True.intro⟩, row_70, True.intro⟩, row_71, ⟨⟨True.intro, row_72, True.intro⟩, row_73, True.intro⟩⟩, row_74, ⟨⟨⟨True.intro, row_75, True.intro⟩, row_76, True.intro⟩, row_77, ⟨⟨True.intro, row_78, True.intro⟩, row_79, True.intro⟩⟩⟩, row_80, ⟨⟨⟨⟨True.intro, row_81, True.intro⟩, row_82, True.intro⟩, row_83, ⟨⟨True.intro, row_84, True.intro⟩, row_85, True.intro⟩⟩, row_86, ⟨⟨⟨True.intro, row_87, True.intro⟩, row_88, True.intro⟩, row_89, ⟨True.intro, row_90, True.intro⟩⟩⟩⟩⟩⟩

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree) (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors) fast_checked_rows
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)

theorem checked_initials : excludedO.all (checkInitial rankTree 4) = true := by
  decide +kernel

theorem numeric196_after55_no_excluded_O
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedO := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hroot
  obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc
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
    (hp : p ∈ sevenNTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) :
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
      (fun q => decide (q ∈ excludedO ∨
        (row.1, q) ∈ survivingNOPairs))) = true := by
  decide +kernel

private theorem surviving_predecessor (p q : Word)
    (hp : p ∈ sevenNTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hcut : q ∉ excludedO) :
    (p, q) ∈ survivingNOPairs := by
  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq
  have hRowAllowed := (List.all_eq_true.mp checked_survivors) (p, qs) hRow
  have hEither : q ∈ excludedO ∨ (p, q) ∈ survivingNOPairs :=
    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)
  exact hEither.resolve_left hcut

theorem numeric196_N_predecessor_supported
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ sevenNTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingNOPairs := by
  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred
    (numeric196_after55_no_excluded_O t ht d L hd)

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after55_no_excluded_O
#print axioms numeric196_N_predecessor_supported
end Direct196Nongrowth.FirstJSixColumnImmediateOCuts
