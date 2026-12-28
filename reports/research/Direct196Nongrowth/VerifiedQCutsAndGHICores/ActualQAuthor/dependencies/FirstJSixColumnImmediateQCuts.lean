import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.Actual196VariableWidthRank

/-! SOURCE_ONLY_UNCOMPILED. The fifteen excluded Q roots have saved ranks at most2.
The exact selected closure has29 nodes and17 edges, with no row overlap in the
held Low78/K38/Empty5/M62/N25/O91/P27 trees. No auxiliary old rows are included.
The43 P targets retain85 correlated Q pairs, with82 distinct surviving prefixes.
All ranks and inverse rows are copied from saved data; no new search or rank propagation
is claimed. Surviving words are necessary alternatives, not realizability assertions. -/
namespace Direct196Nongrowth.FirstJSixColumnImmediateQCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def fortyThreePTargets : List Word := [[13,9,6,4,9,11],[8,9,13,12,1,3],[8,9,13,12,1,7],[8,9,13,16,11,2],[8,14,13,6,11,12],[8,9,13,16,11,7],[8,14,13,6,11,17],[8,14,13,6,16,2],[8,14,13,6,16,7],[13,9,8,9,9,7],[8,9,13,14,4,2],[8,9,13,14,9,2],[8,14,13,4,4,12],[8,14,13,9,4,2],[8,14,13,9,9,2],[8,9,13,18,18,12],[8,9,13,18,18,16],[13,9,6,4,7,7],[13,9,6,4,7,16],[13,9,6,4,16,7],[13,9,6,4,16,16],[13,9,6,13,7,7],[13,9,6,13,7,16],[13,9,6,13,16,7],[13,9,6,13,16,16],[13,9,8,7,4,5],[13,9,8,7,4,14],[13,9,8,7,13,5],[13,9,8,7,13,14],[13,9,8,16,4,5],[13,9,8,16,4,14],[13,9,8,16,13,5],[13,9,8,16,13,14],[8,9,13,12,1,8],[8,9,13,16,11,3],[8,14,13,6,11,13],[8,14,13,6,16,3],[13,9,8,9,9,5],[8,9,13,14,4,0],[8,14,13,4,4,10],[8,14,13,9,4,0],[8,9,13,18,18,9],[8,9,13,18,18,14]]

def savedRows : List (Word × List Word) :=
[
  ([13,9,6,4,9,11], [[6,9,13,1,9,15],[6,9,13,1,14,15],[6,14,12,11,14,5]]),
  ([8,9,13,12,1,3], [[4,4,16,15,10,1]]),
  ([8,9,13,12,1,7], [[4,4,16,15,10,3]]),
  ([8,9,13,16,11,2], [[4,4,16,17,15,0]]),
  ([8,14,13,6,11,12], [[4,7,6,13,5,6]]),
  ([8,9,13,16,11,7], [[4,4,16,17,15,3]]),
  ([8,14,13,6,11,17], [[4,7,6,13,5,8]]),
  ([8,14,13,6,16,2], [[4,7,6,13,7,11]]),
  ([8,14,13,6,16,7], [[4,7,6,13,7,13],[17,6,16,9,6,1],[17,6,16,9,6,10],[17,15,16,9,6,1],[17,15,16,9,6,10]]),
  ([13,9,8,9,9,7], [[6,9,14,4,4,13],[6,9,14,9,4,3],[6,9,14,9,9,3],[6,14,13,14,4,3],[6,14,13,14,9,3]]),
  ([8,9,13,14,4,2], [[4,4,16,16,11,10]]),
  ([8,9,13,14,9,2], [[4,4,16,16,14,0]]),
  ([8,14,13,4,4,12], [[4,7,6,12,1,16]]),
  ([8,14,13,9,4,2], [[4,7,6,9,12,0],[4,7,6,14,11,10],[17,6,7,2,2,0],[17,6,7,2,11,0],[17,6,7,2,11,9],[17,6,7,11,2,0],[17,6,7,11,11,0],[17,6,7,11,11,9],[17,6,16,2,2,0],[17,6,16,2,11,0],[17,6,16,2,11,9],[17,6,16,11,2,0],[17,6,16,11,11,0],[17,6,16,11,11,9],[17,15,7,2,2,0],[17,15,7,2,11,0],[17,15,7,2,11,9],[17,15,7,11,2,0],[17,15,7,11,11,0],[17,15,7,11,11,9],[17,15,16,2,2,0],[17,15,16,2,11,0],[17,15,16,2,11,9],[17,15,16,11,2,0],[17,15,16,11,11,0],[17,15,16,11,11,9]]),
  ([8,14,13,9,9,2], [[4,7,6,9,9,11],[4,7,6,9,14,10],[4,7,6,14,14,0]]),
  ([8,9,13,18,18,12], [[4,4,16,18,18,15]]),
  ([8,9,13,18,18,16], [[4,4,16,18,18,17]]),
  ([13,9,6,4,7,7], [[6,9,13,1,13,13],[6,14,12,11,13,3]]),
  ([13,9,6,4,7,16], [[6,9,13,1,13,17],[6,14,12,11,13,7]]),
  ([13,9,6,4,16,7], [[6,9,13,1,18,3],[6,14,12,11,17,13]]),
  ([13,9,6,4,16,16], [[6,9,13,1,18,7],[6,14,12,11,17,17]]),
  ([13,9,6,13,7,7], [[6,9,13,6,3,13],[6,14,12,16,3,3]]),
  ([13,9,6,13,7,16], [[6,9,13,6,3,18],[6,14,12,16,3,8]]),
  ([13,9,6,13,16,7], [[6,9,13,6,8,3],[6,14,12,16,7,13]]),
  ([13,9,6,13,16,16], [[6,9,13,6,8,8],[6,14,12,16,7,18]]),
  ([13,9,8,7,4,5], [[6,9,14,3,2,2],[6,14,13,13,1,12]]),
  ([13,9,8,7,4,14], [[6,9,14,3,2,7],[6,14,13,13,1,17]]),
  ([13,9,8,7,13,5], [[6,9,14,3,6,12],[6,14,13,13,6,2]]),
  ([13,9,8,7,13,14], [[6,9,14,3,6,17],[6,14,13,13,6,7]]),
  ([13,9,8,16,4,5], [[6,9,14,7,12,2],[6,14,13,17,11,12]]),
  ([13,9,8,16,4,14], [[6,9,14,7,12,6],[6,14,13,17,11,16]]),
  ([13,9,8,16,13,5], [[6,9,14,7,16,12],[6,14,13,17,16,2]]),
  ([13,9,8,16,13,14], [[6,9,14,7,16,16],[6,14,13,17,16,6]]),
  ([8,9,13,12,1,8], [[4,4,16,15,10,3]]),
  ([8,9,13,16,11,3], [[4,4,16,17,15,1]]),
  ([8,14,13,6,11,13], [[4,7,6,13,5,6]]),
  ([8,14,13,6,16,3], [[4,7,6,13,7,11]]),
  ([13,9,8,9,9,5], [[6,9,14,4,4,12],[6,9,14,9,4,2],[6,9,14,9,9,2],[6,14,13,14,4,2],[6,14,13,14,9,2]]),
  ([8,9,13,14,4,0], [[4,4,16,16,11,9]]),
  ([8,14,13,4,4,10], [[4,7,6,12,1,15]]),
  ([8,14,13,9,4,0], [[4,7,6,14,11,9]]),
  ([8,9,13,18,18,9], [[4,4,16,18,18,14]]),
  ([8,9,13,18,18,14], [[4,4,16,18,18,16]])
]

def survivingPQPairs : List (Word × Word) :=
[
  ([13,9,6,4,9,11], [6,9,13,1,9,15]),
  ([8,9,13,12,1,3], [4,4,16,15,10,1]),
  ([8,9,13,12,1,7], [4,4,16,15,10,3]),
  ([8,9,13,16,11,2], [4,4,16,17,15,0]),
  ([8,14,13,6,11,12], [4,7,6,13,5,6]),
  ([8,9,13,16,11,7], [4,4,16,17,15,3]),
  ([8,14,13,6,11,17], [4,7,6,13,5,8]),
  ([8,14,13,6,16,2], [4,7,6,13,7,11]),
  ([8,14,13,6,16,7], [4,7,6,13,7,13]),
  ([8,14,13,6,16,7], [17,6,16,9,6,1]),
  ([8,14,13,6,16,7], [17,6,16,9,6,10]),
  ([8,14,13,6,16,7], [17,15,16,9,6,1]),
  ([8,14,13,6,16,7], [17,15,16,9,6,10]),
  ([13,9,8,9,9,7], [6,9,14,9,9,3]),
  ([13,9,8,9,9,7], [6,14,13,14,4,3]),
  ([13,9,8,9,9,7], [6,14,13,14,9,3]),
  ([8,9,13,14,4,2], [4,4,16,16,11,10]),
  ([8,9,13,14,9,2], [4,4,16,16,14,0]),
  ([8,14,13,4,4,12], [4,7,6,12,1,16]),
  ([8,14,13,9,4,2], [4,7,6,9,12,0]),
  ([8,14,13,9,4,2], [4,7,6,14,11,10]),
  ([8,14,13,9,4,2], [17,6,7,2,2,0]),
  ([8,14,13,9,4,2], [17,6,7,2,11,0]),
  ([8,14,13,9,4,2], [17,6,7,2,11,9]),
  ([8,14,13,9,4,2], [17,6,7,11,11,0]),
  ([8,14,13,9,4,2], [17,6,7,11,11,9]),
  ([8,14,13,9,4,2], [17,6,16,2,11,0]),
  ([8,14,13,9,4,2], [17,6,16,2,11,9]),
  ([8,14,13,9,4,2], [17,6,16,11,2,0]),
  ([8,14,13,9,4,2], [17,6,16,11,11,9]),
  ([8,14,13,9,4,2], [17,15,7,2,11,0]),
  ([8,14,13,9,4,2], [17,15,7,2,11,9]),
  ([8,14,13,9,4,2], [17,15,7,11,2,0]),
  ([8,14,13,9,4,2], [17,15,7,11,11,0]),
  ([8,14,13,9,4,2], [17,15,7,11,11,9]),
  ([8,14,13,9,4,2], [17,15,16,2,2,0]),
  ([8,14,13,9,4,2], [17,15,16,2,11,9]),
  ([8,14,13,9,4,2], [17,15,16,11,11,0]),
  ([8,14,13,9,4,2], [17,15,16,11,11,9]),
  ([8,14,13,9,9,2], [4,7,6,9,9,11]),
  ([8,14,13,9,9,2], [4,7,6,9,14,10]),
  ([8,9,13,18,18,12], [4,4,16,18,18,15]),
  ([8,9,13,18,18,16], [4,4,16,18,18,17]),
  ([13,9,6,4,7,7], [6,9,13,1,13,13]),
  ([13,9,6,4,7,7], [6,14,12,11,13,3]),
  ([13,9,6,4,7,16], [6,9,13,1,13,17]),
  ([13,9,6,4,7,16], [6,14,12,11,13,7]),
  ([13,9,6,4,16,7], [6,9,13,1,18,3]),
  ([13,9,6,4,16,7], [6,14,12,11,17,13]),
  ([13,9,6,4,16,16], [6,9,13,1,18,7]),
  ([13,9,6,13,7,7], [6,9,13,6,3,13]),
  ([13,9,6,13,7,7], [6,14,12,16,3,3]),
  ([13,9,6,13,7,16], [6,9,13,6,3,18]),
  ([13,9,6,13,7,16], [6,14,12,16,3,8]),
  ([13,9,6,13,16,7], [6,9,13,6,8,3]),
  ([13,9,6,13,16,7], [6,14,12,16,7,13]),
  ([13,9,6,13,16,16], [6,9,13,6,8,8]),
  ([13,9,8,7,4,5], [6,9,14,3,2,2]),
  ([13,9,8,7,4,5], [6,14,13,13,1,12]),
  ([13,9,8,7,4,14], [6,9,14,3,2,7]),
  ([13,9,8,7,4,14], [6,14,13,13,1,17]),
  ([13,9,8,7,13,5], [6,9,14,3,6,12]),
  ([13,9,8,7,13,5], [6,14,13,13,6,2]),
  ([13,9,8,7,13,14], [6,9,14,3,6,17]),
  ([13,9,8,7,13,14], [6,14,13,13,6,7]),
  ([13,9,8,16,4,5], [6,9,14,7,12,2]),
  ([13,9,8,16,4,5], [6,14,13,17,11,12]),
  ([13,9,8,16,4,14], [6,9,14,7,12,6]),
  ([13,9,8,16,4,14], [6,14,13,17,11,16]),
  ([13,9,8,16,13,5], [6,9,14,7,16,12]),
  ([13,9,8,16,13,5], [6,14,13,17,16,2]),
  ([13,9,8,16,13,14], [6,9,14,7,16,16]),
  ([13,9,8,16,13,14], [6,14,13,17,16,6]),
  ([8,9,13,12,1,8], [4,4,16,15,10,3]),
  ([8,9,13,16,11,3], [4,4,16,17,15,1]),
  ([8,14,13,6,11,13], [4,7,6,13,5,6]),
  ([8,14,13,6,16,3], [4,7,6,13,7,11]),
  ([13,9,8,9,9,5], [6,9,14,9,9,2]),
  ([13,9,8,9,9,5], [6,14,13,14,4,2]),
  ([13,9,8,9,9,5], [6,14,13,14,9,2]),
  ([8,9,13,14,4,0], [4,4,16,16,11,9]),
  ([8,14,13,4,4,10], [4,7,6,12,1,15]),
  ([8,14,13,9,4,0], [4,7,6,14,11,9]),
  ([8,9,13,18,18,9], [4,4,16,18,18,14]),
  ([8,9,13,18,18,14], [4,4,16,18,18,16])
]

def excludedQ : List Word := [[6,9,13,1,14,15],[6,14,12,11,14,5],[6,9,14,4,4,13],[6,9,14,9,4,3],[17,6,7,11,2,0],[17,6,16,2,2,0],[17,6,16,11,11,0],[17,15,7,2,2,0],[17,15,16,2,11,0],[17,15,16,11,2,0],[4,7,6,14,14,0],[6,14,12,11,17,17],[6,14,12,16,7,18],[6,9,14,4,4,12],[6,9,14,9,4,2]]

def rankTree : RankTree :=
  (RankTree.node 63172922 [6,9,14,4,4,12] 2
    (RankTree.node 55112660 [3,4,17,1,12,6] 1
    (RankTree.node 51142353 [1,12,8,4,10,15] 0
    (RankTree.node 51141010 [1,12,8,0,16,2] 0
    (RankTree.node 51139316 [1,12,7,15,2,18] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 51141445 [1,12,8,2,1,0] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 55108947 [3,4,16,10,6,17] 1
    (RankTree.node 51302946 [1,13,12,12,8,1] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 55112659 [3,4,17,1,12,5] 1
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 55429744 [3,7,6,5,18,18] 0
    (RankTree.node 55115344 [3,4,17,9,1,11] 1
    (RankTree.node 55113548 [3,4,17,4,2,1] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 55429709 [3,7,6,5,17,2] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 63165173 [6,9,13,1,14,15] 2
    (RankTree.node 57908998 [4,7,6,14,14,0] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))
    (RankTree.node 69192158 [8,17,17,15,0,10] 0
    (RankTree.node 63813519 [6,14,12,11,14,5] 2
    (RankTree.node 63174717 [6,9,14,9,4,2] 2
    (RankTree.node 63172923 [6,9,14,4,4,13] 2
    RankTree.empty
    RankTree.empty)
    (RankTree.node 63174718 [6,9,14,9,4,3] 2
    RankTree.empty
    RankTree.empty))
    (RankTree.node 63815204 [6,14,12,16,7,18] 0
    (RankTree.node 63813588 [6,14,12,11,17,17] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 68600840 [8,13,7,11,0,10] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 91143152 [17,15,7,2,2,0] 0
    (RankTree.node 90031994 [17,6,16,2,2,0] 1
    (RankTree.node 89973512 [17,6,7,11,2,0] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 90035414 [17,6,16,11,11,0] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 91208132 [17,15,16,11,2,0] 1
    (RankTree.node 91205054 [17,15,16,2,11,0] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))))

private theorem row_0 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,7,15,2,18] 0 = true := by
  decide +kernel

private theorem row_1 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,16,2] 0 = true := by
  decide +kernel

private theorem row_2 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,2,1,0] 0 = true := by
  decide +kernel

private theorem row_3 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,4,10,15] 0 = true := by
  decide +kernel

private theorem row_4 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,12,8,1] 0 = true := by
  decide +kernel

private theorem row_5 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,16,10,6,17] 1 = true := by
  decide +kernel

private theorem row_6 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,12,5] 1 = true := by
  decide +kernel

private theorem row_7 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,12,6] 1 = true := by
  decide +kernel

private theorem row_8 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,4,2,1] 1 = true := by
  decide +kernel

private theorem row_9 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,9,1,11] 1 = true := by
  decide +kernel

private theorem row_10 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,5,17,2] 1 = true := by
  decide +kernel

private theorem row_11 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,5,18,18] 0 = true := by
  decide +kernel

private theorem row_12 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,14,14,0] 0 = true := by
  decide +kernel

private theorem row_13 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,13,1,14,15] 2 = true := by
  decide +kernel

private theorem row_14 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,4,4,12] 2 = true := by
  decide +kernel

private theorem row_15 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,4,4,13] 2 = true := by
  decide +kernel

private theorem row_16 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,9,4,2] 2 = true := by
  decide +kernel

private theorem row_17 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,9,4,3] 2 = true := by
  decide +kernel

private theorem row_18 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,12,11,14,5] 2 = true := by
  decide +kernel

private theorem row_19 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,12,11,17,17] 1 = true := by
  decide +kernel

private theorem row_20 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,12,16,7,18] 0 = true := by
  decide +kernel

private theorem row_21 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,13,7,11,0,10] 0 = true := by
  decide +kernel

private theorem row_22 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,17,17,15,0,10] 0 = true := by
  decide +kernel

private theorem row_23 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,6,7,11,2,0] 0 = true := by
  decide +kernel

private theorem row_24 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,6,16,2,2,0] 1 = true := by
  decide +kernel

private theorem row_25 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,6,16,11,11,0] 0 = true := by
  decide +kernel

private theorem row_26 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,15,7,2,2,0] 0 = true := by
  decide +kernel

private theorem row_27 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,15,16,2,11,0] 0 = true := by
  decide +kernel

private theorem row_28 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [17,15,16,11,2,0] 1 = true := by
  decide +kernel

private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  change (((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,7,15,2,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,0,16,2] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,2,1,0] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,8,4,10,15] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,13,12,12,8,1] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,16,10,6,17] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,12,5] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,1,12,6] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,4,2,1] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,17,9,1,11] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,5,17,2] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,7,6,5,18,18] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,7,6,14,14,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,13,1,14,15] 2 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,4,4,12] 2 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,4,4,13] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,9,4,2] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,9,14,9,4,3] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,12,11,14,5] 2 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,12,11,17,17] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [6,14,12,16,7,18] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,13,7,11,0,10] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,17,17,15,0,10] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,6,7,11,2,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,6,16,2,2,0] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,6,16,11,11,0] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,15,7,2,2,0] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,15,16,2,11,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [17,15,16,11,2,0] 1 = true ∧ True))))
  exact ⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, ⟨True.intro, row_2, True.intro⟩⟩, row_3, ⟨⟨True.intro, row_4, True.intro⟩, row_5, ⟨True.intro, row_6, True.intro⟩⟩⟩, row_7, ⟨⟨⟨True.intro, row_8, True.intro⟩, row_9, ⟨True.intro, row_10, True.intro⟩⟩, row_11, ⟨⟨True.intro, row_12, True.intro⟩, row_13, True.intro⟩⟩⟩, row_14, ⟨⟨⟨⟨True.intro, row_15, True.intro⟩, row_16, ⟨True.intro, row_17, True.intro⟩⟩, row_18, ⟨⟨True.intro, row_19, True.intro⟩, row_20, ⟨True.intro, row_21, True.intro⟩⟩⟩, row_22, ⟨⟨⟨True.intro, row_23, True.intro⟩, row_24, ⟨True.intro, row_25, True.intro⟩⟩, row_26, ⟨⟨True.intro, row_27, True.intro⟩, row_28, True.intro⟩⟩⟩⟩

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree) (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors) fast_checked_rows
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)

theorem checked_initials : excludedQ.all (checkInitial rankTree 2) = true := by
  decide +kernel

theorem numeric196_after53_no_excluded_Q
    (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedQ := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hroot
  obtain ⟨r, hr, hr2⟩ := checkInitial_sound hc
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
    (hp : p ∈ fortyThreePTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) :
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
      (fun q => decide (q ∈ excludedQ ∨
        (row.1, q) ∈ survivingPQPairs))) = true := by
  decide +kernel

private theorem surviving_predecessor (p q : Word)
    (hp : p ∈ fortyThreePTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hcut : q ∉ excludedQ) :
    (p, q) ∈ survivingPQPairs := by
  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq
  have hRowAllowed := (List.all_eq_true.mp checked_survivors) (p, qs) hRow
  have hEither : q ∈ excludedQ ∨ (p, q) ∈ survivingPQPairs :=
    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)
  exact hEither.resolve_left hcut

theorem numeric196_P_predecessor_supported
    (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ fortyThreePTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingPQPairs := by
  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred
    (numeric196_after53_no_excluded_Q t ht d L hd)

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after53_no_excluded_Q
#print axioms numeric196_P_predecessor_supported
end Direct196Nongrowth.FirstJSixColumnImmediateQCuts
