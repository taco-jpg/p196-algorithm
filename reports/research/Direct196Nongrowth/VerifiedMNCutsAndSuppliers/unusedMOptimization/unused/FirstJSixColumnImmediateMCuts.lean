import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.Actual196VariableWidthRank
import P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate

/-! SOURCE_ONLY_UNCOMPILED. The data are selected from the saved778 rows and334
ranks. Fifteen immediate M roots have saved ranks at most4. One old rank-zero row
is reused from the low-tail certificate. No inverse or rank propagation is claimed.
The remaining10 pairs are necessary alternatives, not realizability assertions. -/
namespace Direct196Nongrowth.FirstJSixColumnImmediateMCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def twoLTargets : List Word := [[7,13,12,11,14,8],[7,13,12,11,14,9]]

def savedRows : List (Word × List Word) :=
[
  ([7,13,12,11,14,8], [[3,16,15,15,6,14],[16,6,6,5,18,9],[16,6,6,14,18,9],[16,6,15,5,18,9],[16,6,15,14,18,9],[16,15,6,5,18,9],[16,15,6,14,18,9],[16,15,15,5,18,9],[16,15,15,14,18,9]]),
  ([7,13,12,11,14,9], [[3,16,15,15,6,9],[3,16,15,15,6,14],[16,6,6,5,9,0],[16,6,6,5,18,0],[16,6,6,5,18,9],[16,6,6,14,18,0],[16,6,6,14,18,9],[16,6,15,5,9,0],[16,6,15,5,18,0],[16,6,15,5,18,9],[16,6,15,14,18,0],[16,6,15,14,18,9],[16,15,6,5,9,0],[16,15,6,5,18,0],[16,15,6,5,18,9],[16,15,6,14,18,0],[16,15,6,14,18,9],[16,15,15,5,9,0],[16,15,15,5,18,0],[16,15,15,5,18,9],[16,15,15,14,18,0],[16,15,15,14,18,9]])
]

def survivingLMPairs : List (Word × Word) :=
[
  ([7,13,12,11,14,8], [16,15,6,5,18,9]),
  ([7,13,12,11,14,8], [16,15,15,5,18,9]),
  ([7,13,12,11,14,8], [16,15,15,14,18,9]),
  ([7,13,12,11,14,9], [16,15,6,5,9,0]),
  ([7,13,12,11,14,9], [16,15,6,5,18,9]),
  ([7,13,12,11,14,9], [16,15,15,5,9,0]),
  ([7,13,12,11,14,9], [16,15,15,5,18,0]),
  ([7,13,12,11,14,9], [16,15,15,5,18,9]),
  ([7,13,12,11,14,9], [16,15,15,14,18,0]),
  ([7,13,12,11,14,9], [16,15,15,14,18,9])
]

def excludedM : List Word := [[3,16,15,15,6,14],[16,6,6,5,18,9],[16,6,6,14,18,9],[16,6,15,5,18,9],[16,6,15,14,18,9],[16,15,6,14,18,9],[3,16,15,15,6,9],[16,6,6,5,9,0],[16,6,6,5,18,0],[16,6,6,14,18,0],[16,6,15,5,9,0],[16,6,15,5,18,0],[16,6,15,14,18,0],[16,15,6,5,18,0],[16,15,6,14,18,0]]

def rankTree : RankTree :=
  (RankTree.node 57160818 [4,1,11,13,4,2] 2
    (RankTree.node 52106769 [2,0,15,16,1,10] 1
    (RankTree.node 49580208 [1,0,8,9,5,12] 0
    (RankTree.node 49576520 [1,0,7,18,1,10] 0
    (RankTree.node 49576290 [1,0,7,17,8,8] 0
    (RankTree.node 49576278 [1,0,7,17,7,15] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 49576496 [1,0,7,18,0,5] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 49580014 [1,0,8,8,14,8] 0
    (RankTree.node 49576567 [1,0,7,18,4,0] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 49580205 [1,0,8,9,5,9] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 51918551 [1,18,7,7,13,6] 0
    (RankTree.node 49580210 [1,0,8,9,5,14] 0
    (RankTree.node 49580209 [1,0,8,9,5,13] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 51918549 [1,18,7,7,13,4] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 52106333 [2,0,15,14,16,11] 1
    (RankTree.node 51918554 [1,18,7,7,13,9] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 52106357 [2,0,15,14,17,16] 1
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 52114537 [2,0,16,18,11,7] 1
    (RankTree.node 52114129 [2,0,16,17,8,17] 1
    (RankTree.node 52106816 [2,0,15,16,4,0] 1
    (RankTree.node 52106770 [2,0,15,16,1,11] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 52106911 [2,0,15,16,9,0] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 52114534 [2,0,16,18,11,4] 1
    (RankTree.node 52114130 [2,0,16,17,8,18] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 52114536 [2,0,16,18,11,6] 1
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 56667742 [3,16,15,15,6,14] 1
    (RankTree.node 52114539 [2,0,16,18,11,9] 1
    (RankTree.node 52114538 [2,0,16,18,11,8] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 56667737 [3,16,15,15,6,9] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 57159975 [4,1,11,10,16,14] 2
    (RankTree.node 57159927 [4,1,11,10,14,4] 2
    RankTree.empty
    RankTree.empty)
    (RankTree.node 57160816 [4,1,11,13,4,0] 2
    RankTree.empty
    RankTree.empty)))))
    (RankTree.node 67299952 [8,3,7,17,8,14] 3
    (RankTree.node 67267116 [8,3,3,2,9,10] 3
    (RankTree.node 57176329 [4,1,13,18,3,9] 2
    (RankTree.node 57175536 [4,1,13,15,18,14] 2
    (RankTree.node 57160912 [4,1,11,13,9,1] 2
    RankTree.empty
    RankTree.empty)
    (RankTree.node 57175538 [4,1,13,15,18,16] 2
    RankTree.empty
    RankTree.empty))
    (RankTree.node 57176335 [4,1,13,18,3,15] 2
    (RankTree.node 57176334 [4,1,13,18,3,14] 2
    RankTree.empty
    RankTree.empty)
    (RankTree.node 57176337 [4,1,13,18,3,17] 2
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 67298332 [8,3,7,12,18,9] 3
    (RankTree.node 67268911 [8,3,3,7,9,0] 3
    (RankTree.node 67267210 [8,3,3,2,14,9] 3
    RankTree.empty
    RankTree.empty)
    (RankTree.node 67268915 [8,3,3,7,9,4] 3
    RankTree.empty
    RankTree.empty))
    (RankTree.node 67299947 [8,3,7,17,8,9] 3
    (RankTree.node 67298337 [8,3,7,12,18,14] 3
    RankTree.empty
    RankTree.empty)
    (RankTree.node 67299948 [8,3,7,17,8,10] 3
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 87550423 [16,6,15,5,18,0] 4
    (RankTree.node 87488701 [16,6,6,5,18,9] 0
    (RankTree.node 87488521 [16,6,6,5,9,0] 4
    (RankTree.node 67856980 [8,7,13,2,9,0] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 87488692 [16,6,6,5,18,0] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 87491950 [16,6,6,14,18,9] 4
    (RankTree.node 87491941 [16,6,6,14,18,0] 4
    RankTree.empty
    RankTree.empty)
    (RankTree.node 87550252 [16,6,15,5,9,0] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 88661581 [16,15,6,5,18,0] 1
    (RankTree.node 87553672 [16,6,15,14,18,0] 4
    (RankTree.node 87550432 [16,6,15,5,18,9] 4
    RankTree.empty
    RankTree.empty)
    (RankTree.node 87553681 [16,6,15,14,18,9] 4
    RankTree.empty
    RankTree.empty))
    (RankTree.node 88664839 [16,15,6,14,18,9] 0
    (RankTree.node 88664830 [16,15,6,14,18,0] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)))))

private theorem row_0 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,17,7,15] 0 = true := by
  decide +kernel

private theorem row_1 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,17,8,8] 0 = true := by
  decide +kernel

private theorem row_2 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,18,0,5] 0 = true := by
  decide +kernel

private theorem row_3 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,18,1,10] 0 = true := by
  decide +kernel

private theorem row_4 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,18,4,0] 0 = true := by
  decide +kernel

private theorem row_5 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,8,14,8] 0 = true := by
  decide +kernel

private theorem row_6 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,9] 0 = true := by
  decide +kernel

private theorem row_7 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,12] 0 = true := by
  decide +kernel

private theorem row_8 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,13] 0 = true := by
  decide +kernel

private theorem row_9 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,14] 0 = true := by
  decide +kernel

private theorem row_10 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,4] 0 = true := by
  decide +kernel

private theorem rank_zero_row_copy
    (old new : RankTree) (p : Word)
    (hRows : CheckedRows old SevenColumn.prefixPredecessors)
    (hLookup : lookup old p = some 0) :
    checkRow new SevenColumn.fastPrefixPredecessors p 0 = true := by
  unfold checkRow
  apply List.all_eq_true.mpr
  intro q hq
  have hOld : checkRow old SevenColumn.prefixPredecessors p 0 = true :=
    lookup_all hRows hLookup
  have hOriginal : q ∈ SevenColumn.prefixPredecessors p :=
    (SevenColumn.fastPrefixPredecessors_mem_iff).mp hq
  obtain ⟨r, hr, hlt⟩ := checkRow_sound hOld hOriginal
  exact (Nat.not_lt_zero r hlt).elim

private theorem row_11 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,6] 0 = true := by
  exact rank_zero_row_copy
    FirstJSixColumnLowTailCertificate.rankTree rankTree [1,18,7,7,13,6]
    FirstJSixColumnLowTailCertificate.checked_rows (by decide +kernel)

private theorem row_12 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,9] 0 = true := by
  decide +kernel

private theorem row_13 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,14,16,11] 1 = true := by
  decide +kernel

private theorem row_14 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,14,17,16] 1 = true := by
  decide +kernel

private theorem row_15 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,1,10] 1 = true := by
  decide +kernel

private theorem row_16 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,1,11] 1 = true := by
  decide +kernel

private theorem row_17 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,4,0] 1 = true := by
  decide +kernel

private theorem row_18 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,9,0] 1 = true := by
  decide +kernel

private theorem row_19 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,17,8,17] 1 = true := by
  decide +kernel

private theorem row_20 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,17,8,18] 1 = true := by
  decide +kernel

private theorem row_21 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,4] 1 = true := by
  decide +kernel

private theorem row_22 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,6] 1 = true := by
  decide +kernel

private theorem row_23 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,7] 1 = true := by
  decide +kernel

private theorem row_24 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,8] 1 = true := by
  decide +kernel

private theorem row_25 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,9] 1 = true := by
  decide +kernel

private theorem row_26 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,16,15,15,6,9] 1 = true := by
  decide +kernel

private theorem row_27 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,16,15,15,6,14] 1 = true := by
  decide +kernel

private theorem row_28 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,10,14,4] 2 = true := by
  decide +kernel

private theorem row_29 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,10,16,14] 2 = true := by
  decide +kernel

private theorem row_30 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,13,4,0] 2 = true := by
  decide +kernel

private theorem row_31 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,13,4,2] 2 = true := by
  decide +kernel

private theorem row_32 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,13,9,1] 2 = true := by
  decide +kernel

private theorem row_33 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,15,18,14] 2 = true := by
  decide +kernel

private theorem row_34 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,15,18,16] 2 = true := by
  decide +kernel

private theorem row_35 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,9] 2 = true := by
  decide +kernel

private theorem row_36 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,14] 2 = true := by
  decide +kernel

private theorem row_37 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,15] 2 = true := by
  decide +kernel

private theorem row_38 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,17] 2 = true := by
  decide +kernel

private theorem row_39 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,2,9,10] 3 = true := by
  decide +kernel

private theorem row_40 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,2,14,9] 3 = true := by
  decide +kernel

private theorem row_41 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,7,9,0] 3 = true := by
  decide +kernel

private theorem row_42 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,7,9,4] 3 = true := by
  decide +kernel

private theorem row_43 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,12,18,9] 3 = true := by
  decide +kernel

private theorem row_44 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,12,18,14] 3 = true := by
  decide +kernel

private theorem row_45 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,17,8,9] 3 = true := by
  decide +kernel

private theorem row_46 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,17,8,10] 3 = true := by
  decide +kernel

private theorem row_47 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,17,8,14] 3 = true := by
  decide +kernel

private theorem row_48 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [8,7,13,2,9,0] 0 = true := by
  decide +kernel

private theorem row_49 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,5,9,0] 4 = true := by
  decide +kernel

private theorem row_50 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,5,18,0] 0 = true := by
  decide +kernel

private theorem row_51 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,5,18,9] 0 = true := by
  decide +kernel

private theorem row_52 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,14,18,0] 4 = true := by
  decide +kernel

private theorem row_53 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,14,18,9] 4 = true := by
  decide +kernel

private theorem row_54 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,5,9,0] 0 = true := by
  decide +kernel

private theorem row_55 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,5,18,0] 4 = true := by
  decide +kernel

private theorem row_56 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,5,18,9] 4 = true := by
  decide +kernel

private theorem row_57 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,14,18,0] 4 = true := by
  decide +kernel

private theorem row_58 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,14,18,9] 4 = true := by
  decide +kernel

private theorem row_59 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,15,6,5,18,0] 1 = true := by
  decide +kernel

private theorem row_60 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,15,6,14,18,0] 0 = true := by
  decide +kernel

private theorem row_61 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [16,15,6,14,18,9] 0 = true := by
  decide +kernel

private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  change ((((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,17,7,15] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,17,8,8] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,18,0,5] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,18,1,10] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,7,18,4,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,8,14,8] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,9] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,12] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,13] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,8,9,5,14] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,4] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,6] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,14,16,11] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,14,17,16] 1 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,1,10] 1 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,1,11] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,4,0] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,15,16,9,0] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,17,8,17] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,17,8,18] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,4] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,6] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,7] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,8] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [2,0,16,18,11,9] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,16,15,15,6,9] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [3,16,15,15,6,14] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,10,14,4] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,10,16,14] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,13,4,0] 2 = true ∧ True))))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,13,4,2] 2 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,11,13,9,1] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,15,18,14] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,15,18,16] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,9] 2 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,15] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [4,1,13,18,3,17] 2 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,2,9,10] 3 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,2,14,9] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,7,9,0] 3 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,3,7,9,4] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,12,18,9] 3 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,12,18,14] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,17,8,9] 3 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,17,8,10] 3 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,3,7,17,8,14] 3 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [8,7,13,2,9,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,5,9,0] 4 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,5,18,0] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,5,18,9] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,14,18,0] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,6,14,18,9] 4 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,5,9,0] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,5,18,0] 4 = true ∧ (((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,5,18,9] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,14,18,0] 4 = true ∧ (True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,6,15,14,18,9] 4 = true ∧ True)) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,15,6,5,18,0] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,15,6,14,18,0] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors [16,15,6,14,18,9] 0 = true ∧ True)))))
  exact ⟨⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, ⟨True.intro, row_2, True.intro⟩⟩, row_3, ⟨⟨True.intro, row_4, True.intro⟩, row_5, ⟨True.intro, row_6, True.intro⟩⟩⟩, row_7, ⟨⟨⟨True.intro, row_8, True.intro⟩, row_9, ⟨True.intro, row_10, True.intro⟩⟩, row_11, ⟨⟨True.intro, row_12, True.intro⟩, row_13, ⟨True.intro, row_14, True.intro⟩⟩⟩⟩, row_15, ⟨⟨⟨⟨True.intro, row_16, True.intro⟩, row_17, ⟨True.intro, row_18, True.intro⟩⟩, row_19, ⟨⟨True.intro, row_20, True.intro⟩, row_21, ⟨True.intro, row_22, True.intro⟩⟩⟩, row_23, ⟨⟨⟨True.intro, row_24, True.intro⟩, row_25, ⟨True.intro, row_26, True.intro⟩⟩, row_27, ⟨⟨True.intro, row_28, True.intro⟩, row_29, ⟨True.intro, row_30, True.intro⟩⟩⟩⟩⟩, row_31, ⟨⟨⟨⟨⟨True.intro, row_32, True.intro⟩, row_33, ⟨True.intro, row_34, True.intro⟩⟩, row_35, ⟨⟨True.intro, row_36, True.intro⟩, row_37, ⟨True.intro, row_38, True.intro⟩⟩⟩, row_39, ⟨⟨⟨True.intro, row_40, True.intro⟩, row_41, ⟨True.intro, row_42, True.intro⟩⟩, row_43, ⟨⟨True.intro, row_44, True.intro⟩, row_45, ⟨True.intro, row_46, True.intro⟩⟩⟩⟩, row_47, ⟨⟨⟨⟨True.intro, row_48, True.intro⟩, row_49, ⟨True.intro, row_50, True.intro⟩⟩, row_51, ⟨⟨True.intro, row_52, True.intro⟩, row_53, ⟨True.intro, row_54, True.intro⟩⟩⟩, row_55, ⟨⟨⟨True.intro, row_56, True.intro⟩, row_57, ⟨True.intro, row_58, True.intro⟩⟩, row_59, ⟨⟨True.intro, row_60, True.intro⟩, row_61, True.intro⟩⟩⟩⟩⟩

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration fast_checked_rows
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)

theorem checked_initials : excludedM.all (checkInitial rankTree 4) = true := by
  decide +kernel

theorem numeric196_after55_no_excluded_M
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedM := by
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
    (hp : p ∈ twoLTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) :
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
      (fun q => decide (q ∈ excludedM ∨
        (row.1, q) ∈ survivingLMPairs))) = true := by
  decide +kernel

private theorem surviving_predecessor (p q : Word)
    (hp : p ∈ twoLTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hcut : q ∉ excludedM) :
    (p, q) ∈ survivingLMPairs := by
  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq
  have hRowAllowed := (List.all_eq_true.mp checked_survivors) (p, qs) hRow
  have hEither : q ∈ excludedM ∨ (p, q) ∈ survivingLMPairs :=
    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)
  exact hEither.resolve_left hcut

theorem numeric196_L_predecessor_supported
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ twoLTargets)
    (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivingLMPairs := by
  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred
    (numeric196_after55_no_excluded_M t ht d L hd)

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after55_no_excluded_M
#print axioms numeric196_L_predecessor_supported
end Direct196Nongrowth.FirstJSixColumnImmediateMCuts
