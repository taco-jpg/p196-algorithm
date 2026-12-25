import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.OlderFiveForcedHistory

/-!
Two nongrowing incoming edges for the newly retained Eleven-family outer18 rows.
All inverse data come from the saved e3b graph. Six old rank-target certificates
and one old deterministic row are imported; only 67 new inverse assertions occur.
This checkpoint source is uncompiled until its original verification gate passes.
-/
namespace P196.Direct196Nongrowth.ElevenOuterEighteenTwoNongrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def outerTargets : List Word := [[18,7,4,5,7],[18,7,4,5,16],[18,7,4,14,7],[18,7,4,14,16],[18,7,13,5,7],[18,7,13,5,16],[18,7,13,14,7],[18,7,13,14,16],[18,16,4,5,7],[18,16,4,5,16],[18,16,4,14,7],[18,16,4,14,16],[18,16,13,5,7],[18,16,13,5,16],[18,16,13,14,7],[18,16,13,14,16],[18,7,4,5,8],[18,7,4,5,17],[18,7,4,14,8],[18,7,4,14,17],[18,7,13,5,8],[18,7,13,5,17],[18,7,13,14,8],[18,7,13,14,17],[18,16,4,5,8],[18,16,4,5,17],[18,16,4,14,8],[18,16,4,14,17],[18,16,13,5,8],[18,16,13,5,17],[18,16,13,14,8],[18,16,13,14,17],[18,7,4,5,9],[18,7,4,5,18],[18,7,4,14,18],[18,7,13,5,9],[18,7,13,5,18],[18,7,13,14,18],[18,16,4,5,9],[18,16,4,5,18],[18,16,4,14,18],[18,16,13,5,9],[18,16,13,5,18],[18,16,13,14,18]]
def knownMiddle : List Word := [[9,3,12,6,13],[9,3,16,12,7],[9,3,16,16,17],[9,8,2,2,13],[9,8,2,7,3],[9,8,6,17,7]]
def freshMiddle : List Word := [[9,3,12,2,3],[9,3,12,2,8],[9,3,12,6,18],[9,3,16,12,3],[9,3,16,16,13],[9,8,2,2,18],[9,8,2,7,8],[9,8,6,12,13],[9,8,6,12,17],[9,8,6,17,3],[9,3,12,2,4],[9,3,12,6,14],[9,3,16,12,8],[9,3,16,16,18],[9,8,2,2,14],[9,8,2,7,4],[9,8,6,12,18],[9,8,6,17,8],[9,3,12,2,9],[9,3,16,12,4],[9,3,16,12,9],[9,8,2,2,9],[9,8,2,7,9],[9,8,6,12,14]]
def rankCuts : List Word := [[4,11,15,10,13],[4,11,15,12,18],[4,14,0,11,8],[4,14,0,13,13],[4,11,15,12,16],[4,11,17,15,13],[4,11,17,17,18],[4,14,0,11,6],[4,14,0,13,11],[4,14,2,18,13]]
def firstEdges : List (Word × Word) := [([18,7,4,5,7],[9,3,12,2,3]),([18,7,4,5,16],[9,3,12,2,8]),([18,7,4,14,7],[9,3,12,6,13]),([18,7,4,14,16],[9,3,12,6,18]),([18,7,13,5,7],[9,3,16,12,3]),([18,7,13,5,16],[9,3,16,12,7]),([18,7,13,14,7],[9,3,16,16,13]),([18,7,13,14,16],[9,3,16,16,17]),([18,16,4,5,7],[9,8,2,2,13]),([18,16,4,5,16],[9,8,2,2,18]),([18,16,4,14,7],[9,8,2,7,3]),([18,16,4,14,16],[9,8,2,7,8]),([18,16,13,5,7],[9,8,6,12,13]),([18,16,13,5,16],[9,8,6,12,17]),([18,16,13,14,7],[9,8,6,17,3]),([18,16,13,14,16],[9,8,6,17,7]),([18,7,4,5,8],[9,3,12,2,4]),([18,7,4,5,17],[9,3,12,2,8]),([18,7,4,14,8],[9,3,12,6,14]),([18,7,4,14,17],[9,3,12,6,18]),([18,7,13,5,8],[9,3,16,12,3]),([18,7,13,5,17],[9,3,16,12,8]),([18,7,13,14,8],[9,3,16,16,13]),([18,7,13,14,17],[9,3,16,16,18]),([18,16,4,5,8],[9,8,2,2,14]),([18,16,4,5,17],[9,8,2,2,18]),([18,16,4,14,8],[9,8,2,7,4]),([18,16,4,14,17],[9,8,2,7,8]),([18,16,13,5,8],[9,8,6,12,13]),([18,16,13,5,17],[9,8,6,12,18]),([18,16,13,14,8],[9,8,6,17,3]),([18,16,13,14,17],[9,8,6,17,8]),([18,7,4,5,9],[9,3,12,2,4]),([18,7,4,5,18],[9,3,12,2,9]),([18,7,13,5,9],[9,3,16,12,4]),([18,7,13,5,9],[9,3,16,12,9]),([18,7,13,5,18],[9,3,16,12,8]),([18,7,13,14,18],[9,3,16,16,18]),([18,16,4,5,9],[9,8,2,2,9]),([18,16,4,5,9],[9,8,2,2,14]),([18,16,4,14,18],[9,8,2,7,9]),([18,16,13,5,9],[9,8,6,12,14]),([18,16,13,5,18],[9,8,6,12,18]),([18,16,13,14,18],[9,8,6,17,8])]
def secondEdges : List (Word × Word) := [([9,3,12,2,3],[4,11,15,10,11]),([9,3,16,12,3],[4,11,17,15,11]),([9,3,16,16,13],[4,11,17,17,16]),([9,8,6,12,13],[4,14,2,16,6]),([9,8,6,12,17],[4,14,2,16,8]),([9,8,6,17,3],[4,14,2,18,11]),([9,3,12,2,4],[4,11,15,10,11]),([9,8,6,12,18],[4,14,2,16,8]),([9,3,12,2,9],[4,11,15,10,14]),([9,3,16,12,4],[4,11,17,15,11]),([9,3,16,12,9],[4,11,17,15,14]),([9,8,2,2,9],[4,14,0,11,4]),([9,8,2,2,9],[4,14,0,11,9]),([9,8,2,7,9],[4,14,0,13,14]),([9,8,6,12,14],[4,14,2,16,6])]
def retainedTriples : List (Word × Word × Word) := [([18,7,4,5,7],[9,3,12,2,3],[4,11,15,10,11]),([18,7,13,5,7],[9,3,16,12,3],[4,11,17,15,11]),([18,7,13,14,7],[9,3,16,16,13],[4,11,17,17,16]),([18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,16],[9,8,6,12,17],[4,14,2,16,8]),([18,16,13,14,7],[9,8,6,17,3],[4,14,2,18,11]),([18,7,4,5,8],[9,3,12,2,4],[4,11,15,10,11]),([18,7,13,5,8],[9,3,16,12,3],[4,11,17,15,11]),([18,7,13,14,8],[9,3,16,16,13],[4,11,17,17,16]),([18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]),([18,16,13,5,17],[9,8,6,12,18],[4,14,2,16,8]),([18,16,13,14,8],[9,8,6,17,3],[4,14,2,18,11]),([18,7,4,5,9],[9,3,12,2,4],[4,11,15,10,11]),([18,7,4,5,18],[9,3,12,2,9],[4,11,15,10,14]),([18,7,13,5,9],[9,3,16,12,4],[4,11,17,15,11]),([18,7,13,5,9],[9,3,16,12,9],[4,11,17,15,14]),([18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,4]),([18,16,4,5,9],[9,8,2,2,9],[4,14,0,11,9]),([18,16,4,14,18],[9,8,2,7,9],[4,14,0,13,14]),([18,16,13,5,9],[9,8,6,12,14],[4,14,2,16,6]),([18,16,13,5,18],[9,8,6,12,18],[4,14,2,16,8])]

def firstAllowed (p q : Word) : Bool := decide ((p,q) ∈ firstEdges)
def secondAllowed (p q : Word) : Bool :=
  decide (q ∈ rankCuts ∨ (p,q) ∈ secondEdges)
def knownRankLe (bound : Nat) (w : Word) : Bool :=
  match lookup EarlierFiveAncestryCuts.rankTree w with
  | none => false
  | some r => decide (r ≤ bound)

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

private theorem outer_row_000 :
    (SevenColumn.prefixPredecessors [18,7,4,5,7]).all
      (firstAllowed [18,7,4,5,7]) = true := by decide

private theorem outer_row_001 :
    (SevenColumn.prefixPredecessors [18,7,4,5,16]).all
      (firstAllowed [18,7,4,5,16]) = true := by decide

private theorem outer_row_002 :
    (SevenColumn.prefixPredecessors [18,7,4,14,7]).all
      (firstAllowed [18,7,4,14,7]) = true := by decide

private theorem outer_row_003 :
    (SevenColumn.prefixPredecessors [18,7,4,14,16]).all
      (firstAllowed [18,7,4,14,16]) = true := by decide

private theorem outer_row_004 :
    (SevenColumn.prefixPredecessors [18,7,13,5,7]).all
      (firstAllowed [18,7,13,5,7]) = true := by decide

private theorem outer_row_005 :
    (SevenColumn.prefixPredecessors [18,7,13,5,16]).all
      (firstAllowed [18,7,13,5,16]) = true := by decide

private theorem outer_row_006 :
    (SevenColumn.prefixPredecessors [18,7,13,14,7]).all
      (firstAllowed [18,7,13,14,7]) = true := by decide

private theorem outer_row_007 :
    (SevenColumn.prefixPredecessors [18,7,13,14,16]).all
      (firstAllowed [18,7,13,14,16]) = true := by decide

private theorem outer_row_008 :
    (SevenColumn.prefixPredecessors [18,16,4,5,7]).all
      (firstAllowed [18,16,4,5,7]) = true := by decide

private theorem outer_row_009 :
    (SevenColumn.prefixPredecessors [18,16,4,5,16]).all
      (firstAllowed [18,16,4,5,16]) = true := by decide

private theorem outer_row_010 :
    (SevenColumn.prefixPredecessors [18,16,4,14,7]).all
      (firstAllowed [18,16,4,14,7]) = true := by decide

private theorem outer_row_011 :
    (SevenColumn.prefixPredecessors [18,16,4,14,16]).all
      (firstAllowed [18,16,4,14,16]) = true := by decide

private theorem outer_row_012 :
    (SevenColumn.prefixPredecessors [18,16,13,5,7]).all
      (firstAllowed [18,16,13,5,7]) = true := by decide

private theorem outer_row_013 :
    (SevenColumn.prefixPredecessors [18,16,13,5,16]).all
      (firstAllowed [18,16,13,5,16]) = true := by decide

private theorem outer_row_014 :
    (SevenColumn.prefixPredecessors [18,16,13,14,7]).all
      (firstAllowed [18,16,13,14,7]) = true := by decide

private theorem outer_row_015 :
    (SevenColumn.prefixPredecessors [18,16,13,14,16]).all
      (firstAllowed [18,16,13,14,16]) = true := by decide

private theorem outer_row_016 :
    (SevenColumn.prefixPredecessors [18,7,4,5,8]).all
      (firstAllowed [18,7,4,5,8]) = true := by decide

private theorem outer_row_017 :
    (SevenColumn.prefixPredecessors [18,7,4,5,17]).all
      (firstAllowed [18,7,4,5,17]) = true := by decide

private theorem outer_row_018 :
    (SevenColumn.prefixPredecessors [18,7,4,14,8]).all
      (firstAllowed [18,7,4,14,8]) = true := by decide

private theorem outer_row_019 :
    (SevenColumn.prefixPredecessors [18,7,4,14,17]).all
      (firstAllowed [18,7,4,14,17]) = true := by decide

private theorem outer_row_020 :
    (SevenColumn.prefixPredecessors [18,7,13,5,8]).all
      (firstAllowed [18,7,13,5,8]) = true := by decide

private theorem outer_row_021 :
    (SevenColumn.prefixPredecessors [18,7,13,5,17]).all
      (firstAllowed [18,7,13,5,17]) = true := by decide

private theorem outer_row_022 :
    (SevenColumn.prefixPredecessors [18,7,13,14,8]).all
      (firstAllowed [18,7,13,14,8]) = true := by decide

private theorem outer_row_023 :
    (SevenColumn.prefixPredecessors [18,7,13,14,17]).all
      (firstAllowed [18,7,13,14,17]) = true := by decide

private theorem outer_row_024 :
    (SevenColumn.prefixPredecessors [18,16,4,5,8]).all
      (firstAllowed [18,16,4,5,8]) = true := by decide

private theorem outer_row_025 :
    (SevenColumn.prefixPredecessors [18,16,4,5,17]).all
      (firstAllowed [18,16,4,5,17]) = true := by decide

private theorem outer_row_026 :
    (SevenColumn.prefixPredecessors [18,16,4,14,8]).all
      (firstAllowed [18,16,4,14,8]) = true := by decide

private theorem outer_row_027 :
    (SevenColumn.prefixPredecessors [18,16,4,14,17]).all
      (firstAllowed [18,16,4,14,17]) = true := by decide

private theorem outer_row_028 :
    (SevenColumn.prefixPredecessors [18,16,13,5,8]).all
      (firstAllowed [18,16,13,5,8]) = true := by decide

private theorem outer_row_029 :
    (SevenColumn.prefixPredecessors [18,16,13,5,17]).all
      (firstAllowed [18,16,13,5,17]) = true := by decide

private theorem outer_row_030 :
    (SevenColumn.prefixPredecessors [18,16,13,14,8]).all
      (firstAllowed [18,16,13,14,8]) = true := by decide

private theorem outer_row_031 :
    (SevenColumn.prefixPredecessors [18,16,13,14,17]).all
      (firstAllowed [18,16,13,14,17]) = true := by decide

private theorem outer_row_032 :
    (SevenColumn.prefixPredecessors [18,7,4,5,9]).all
      (firstAllowed [18,7,4,5,9]) = true := by decide

private theorem outer_row_033 :
    (SevenColumn.prefixPredecessors [18,7,4,5,18]).all
      (firstAllowed [18,7,4,5,18]) = true := by decide

private theorem outer_row_034 :
    (SevenColumn.prefixPredecessors [18,7,4,14,18]).all
      (firstAllowed [18,7,4,14,18]) = true := by decide

private theorem outer_row_035 :
    (SevenColumn.prefixPredecessors [18,7,13,5,9]).all
      (firstAllowed [18,7,13,5,9]) = true := by decide

private theorem outer_row_036 :
    (SevenColumn.prefixPredecessors [18,7,13,5,18]).all
      (firstAllowed [18,7,13,5,18]) = true := by decide

private theorem outer_row_037 :
    (SevenColumn.prefixPredecessors [18,7,13,14,18]).all
      (firstAllowed [18,7,13,14,18]) = true := by decide

private theorem outer_row_038 :
    (SevenColumn.prefixPredecessors [18,16,4,5,9]).all
      (firstAllowed [18,16,4,5,9]) = true := by decide

private theorem outer_row_039 :
    (SevenColumn.prefixPredecessors [18,16,4,5,18]).all
      (firstAllowed [18,16,4,5,18]) = true := by decide

private theorem outer_row_040 :
    (SevenColumn.prefixPredecessors [18,16,4,14,18]).all
      (firstAllowed [18,16,4,14,18]) = true := by decide

private theorem outer_row_041 :
    (SevenColumn.prefixPredecessors [18,16,13,5,9]).all
      (firstAllowed [18,16,13,5,9]) = true := by decide

private theorem outer_row_042 :
    (SevenColumn.prefixPredecessors [18,16,13,5,18]).all
      (firstAllowed [18,16,13,5,18]) = true := by decide

private theorem outer_row_043 :
    (SevenColumn.prefixPredecessors [18,16,13,14,18]).all
      (firstAllowed [18,16,13,14,18]) = true := by decide

private theorem middle_row_000 :
    (SevenColumn.prefixPredecessors [9,3,12,2,3]).all
      (secondAllowed [9,3,12,2,3]) = true := by
  decide

private theorem middle_row_001 :
    (SevenColumn.prefixPredecessors [9,3,12,2,8]).all
      (secondAllowed [9,3,12,2,8]) = true := by
  decide

private theorem middle_row_002 :
    (SevenColumn.prefixPredecessors [9,3,12,6,18]).all
      (secondAllowed [9,3,12,6,18]) = true := by
  decide

private theorem middle_row_003 :
    (SevenColumn.prefixPredecessors [9,3,16,12,3]).all
      (secondAllowed [9,3,16,12,3]) = true := by
  decide

private theorem middle_row_004 :
    (SevenColumn.prefixPredecessors [9,3,16,16,13]).all
      (secondAllowed [9,3,16,16,13]) = true := by
  decide

private theorem middle_row_005 :
    (SevenColumn.prefixPredecessors [9,8,2,2,18]).all
      (secondAllowed [9,8,2,2,18]) = true := by
  decide

private theorem middle_row_006 :
    (SevenColumn.prefixPredecessors [9,8,2,7,8]).all
      (secondAllowed [9,8,2,7,8]) = true := by
  decide

private theorem middle_row_007 :
    (SevenColumn.prefixPredecessors [9,8,6,12,13]).all
      (secondAllowed [9,8,6,12,13]) = true := by
  decide

private theorem middle_row_008 :
    (SevenColumn.prefixPredecessors [9,8,6,12,17]).all
      (secondAllowed [9,8,6,12,17]) = true := by
  have hold := of_decide_eq_true
    ((List.all_eq_true.mp OlderFiveForcedHistory.checked_forced_rows)
      ([9,8,6,12,17],[4,14,2,16,8]) (by decide))
  rw [hold.1]
  decide

private theorem middle_row_009 :
    (SevenColumn.prefixPredecessors [9,8,6,17,3]).all
      (secondAllowed [9,8,6,17,3]) = true := by
  decide

private theorem middle_row_010 :
    (SevenColumn.prefixPredecessors [9,3,12,2,4]).all
      (secondAllowed [9,3,12,2,4]) = true := by
  decide

private theorem middle_row_011 :
    (SevenColumn.prefixPredecessors [9,3,12,6,14]).all
      (secondAllowed [9,3,12,6,14]) = true := by
  decide

private theorem middle_row_012 :
    (SevenColumn.prefixPredecessors [9,3,16,12,8]).all
      (secondAllowed [9,3,16,12,8]) = true := by
  decide

private theorem middle_row_013 :
    (SevenColumn.prefixPredecessors [9,3,16,16,18]).all
      (secondAllowed [9,3,16,16,18]) = true := by
  decide

private theorem middle_row_014 :
    (SevenColumn.prefixPredecessors [9,8,2,2,14]).all
      (secondAllowed [9,8,2,2,14]) = true := by
  decide

private theorem middle_row_015 :
    (SevenColumn.prefixPredecessors [9,8,2,7,4]).all
      (secondAllowed [9,8,2,7,4]) = true := by
  decide

private theorem middle_row_016 :
    (SevenColumn.prefixPredecessors [9,8,6,12,18]).all
      (secondAllowed [9,8,6,12,18]) = true := by
  decide

private theorem middle_row_017 :
    (SevenColumn.prefixPredecessors [9,8,6,17,8]).all
      (secondAllowed [9,8,6,17,8]) = true := by
  decide

private theorem middle_row_018 :
    (SevenColumn.prefixPredecessors [9,3,12,2,9]).all
      (secondAllowed [9,3,12,2,9]) = true := by
  decide

private theorem middle_row_019 :
    (SevenColumn.prefixPredecessors [9,3,16,12,4]).all
      (secondAllowed [9,3,16,12,4]) = true := by
  decide

private theorem middle_row_020 :
    (SevenColumn.prefixPredecessors [9,3,16,12,9]).all
      (secondAllowed [9,3,16,12,9]) = true := by
  decide

private theorem middle_row_021 :
    (SevenColumn.prefixPredecessors [9,8,2,2,9]).all
      (secondAllowed [9,8,2,2,9]) = true := by
  decide

private theorem middle_row_022 :
    (SevenColumn.prefixPredecessors [9,8,2,7,9]).all
      (secondAllowed [9,8,2,7,9]) = true := by
  decide

private theorem middle_row_023 :
    (SevenColumn.prefixPredecessors [9,8,6,12,14]).all
      (secondAllowed [9,8,6,12,14]) = true := by
  decide

theorem checked_rows :
    outerTargets.all (fun p =>
      (SevenColumn.prefixPredecessors p).all (firstAllowed p)) = true ∧
    freshMiddle.all (fun p =>
      (SevenColumn.prefixPredecessors p).all (secondAllowed p)) = true := by
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [outerTargets,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact outer_row_000
    · exact outer_row_001
    · exact outer_row_002
    · exact outer_row_003
    · exact outer_row_004
    · exact outer_row_005
    · exact outer_row_006
    · exact outer_row_007
    · exact outer_row_008
    · exact outer_row_009
    · exact outer_row_010
    · exact outer_row_011
    · exact outer_row_012
    · exact outer_row_013
    · exact outer_row_014
    · exact outer_row_015
    · exact outer_row_016
    · exact outer_row_017
    · exact outer_row_018
    · exact outer_row_019
    · exact outer_row_020
    · exact outer_row_021
    · exact outer_row_022
    · exact outer_row_023
    · exact outer_row_024
    · exact outer_row_025
    · exact outer_row_026
    · exact outer_row_027
    · exact outer_row_028
    · exact outer_row_029
    · exact outer_row_030
    · exact outer_row_031
    · exact outer_row_032
    · exact outer_row_033
    · exact outer_row_034
    · exact outer_row_035
    · exact outer_row_036
    · exact outer_row_037
    · exact outer_row_038
    · exact outer_row_039
    · exact outer_row_040
    · exact outer_row_041
    · exact outer_row_042
    · exact outer_row_043
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [freshMiddle,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact middle_row_000
    · exact middle_row_001
    · exact middle_row_002
    · exact middle_row_003
    · exact middle_row_004
    · exact middle_row_005
    · exact middle_row_006
    · exact middle_row_007
    · exact middle_row_008
    · exact middle_row_009
    · exact middle_row_010
    · exact middle_row_011
    · exact middle_row_012
    · exact middle_row_013
    · exact middle_row_014
    · exact middle_row_015
    · exact middle_row_016
    · exact middle_row_017
    · exact middle_row_018
    · exact middle_row_019
    · exact middle_row_020
    · exact middle_row_021
    · exact middle_row_022
    · exact middle_row_023

private theorem checked_outer_shapes :
    outerTargets.all shortWidthConflict = true := by decide
private theorem checked_middle_shapes :
    freshMiddle.all shortWidthConflict = true := by decide
private theorem checked_known_middle :
    knownMiddle.all (knownRankLe 3) = true := by decide
private theorem checked_rank_cuts :
    rankCuts.all (knownRankLe 2) = true := by decide
private theorem checked_first_destinations :
    firstEdges.all (fun p => decide (p.2 ∈ knownMiddle ∨ p.2 ∈ freshMiddle)) = true := by
  decide
private theorem checked_join :
    firstEdges.all (fun p => secondEdges.all (fun q =>
      decide (p.2 ≠ q.1 ∨ (p.1,p.2,q.2) ∈ retainedTriples))) = true := by
  decide
private theorem checked_heads :
    retainedTriples.all (fun p =>
      decide (p.1[0]! = 18 ∧ p.2.1[0]! = 9 ∧ p.2.2[0]! = 4)) = true := by
  decide

private theorem known_time_le
    (bound n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hk : knownRankLe bound (wordPrefix (columnSum d L) 5) = true) :
    t ≤ bound := by
  unfold knownRankLe at hk
  cases hl : lookup EarlierFiveAncestryCuts.rankTree
      (wordPrefix (columnSum d L) 5) with
  | none =>
    have hfalse : false = true := by simpa only [hl] using hk
    cases hfalse
  | some r =>
    have hrb : decide (r ≤ bound) = true := by simpa only [hl] using hk
    have hr : r ≤ bound := of_decide_eq_true hrb
    exact Nat.le_trans
      (EarlierFiveAncestryCuts.numeric_time_le_rank
        EarlierFiveAncestryCuts.rankTree
        EarlierFiveAncestryCuts.checked_rows EarlierFiveAncestryCuts.checked_widths
        n hn t d L r hd hL hl) hr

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


private theorem same_predecessor_mem
    (n t : Nat) (ht : 1 ≤ t) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hconf : shortWidthConflict (wordPrefix (columnSum d L) 5) = true) :
    6 ≤ W ∧ nextWidth (columnSum e W) W = L ∧
      wordPrefix (nextColumns (columnSum e W) W) 5 = wordPrefix (columnSum d L) 5 ∧
      wordPrefix (columnSum e W) 5 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit n t) d L hd) hL hconf
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t-1)) e q W he
    (fun _ _ => rfl)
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
    exact actual_mem_prefixPredecessors q W 5
      (NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he)
      (by decide) (by omega)
  exact ⟨hW6,hw,hprefix,hmem⟩

private theorem source_outer_test_nongrowth
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (htest : 10 < nextColumns q W 0 ∨ q 0 ≤ 8) :
    carry q W = 0 := by
  have hq := ha.2.2.1 0 ha.1
  have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
  have hb := carry_bounded q W ha.2.2.1 (W-1) (Nat.sub_le W 1)
  have hone : carry q 1 = q 0 / 10 := rfl
  by_cases hz : carry q W = 0
  · exact hz
  · have hg : carry q W = 1 := by omega
    rcases htest with hlarge | hsmall
    · have houter := next_column_overflow_outer q W ha.1 hg
      omega
    · have hhigh := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
      simp only [Nat.sub_zero] at hhigh
      omega

theorem numeric_after_five
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (c b f : Nat → Nat) (V W L : Nat)
    (hc : Canonical (orbit n (t-2)) c V)
    (hb : Canonical (orbit n (t-1)) b W)
    (hf : Canonical (orbit n t) f L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum f L) 5 ∈ outerTargets) :
    6 ≤ V ∧ 6 ≤ W ∧ L = W ∧ W = V ∧
      carry (columnSum c V) V = 0 ∧ carry (columnSum b W) W = 0 ∧
      columnSum f L 0 = 18 ∧ columnSum b W 0 = 9 ∧ columnSum c V 0 = 4 ∧
      (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5,
        wordPrefix (columnSum c V) 5) ∈ retainedTriples := by
  have hconf := (List.all_eq_true.mp checked_outer_shapes)
    (wordPrefix (columnSum f L) 5) hcurrent
  obtain ⟨hW,hw,hout,hmem⟩ :=
    same_predecessor_mem n t (by omega) b f W L hb hf hL hconf
  have hrow := (List.all_eq_true.mp checked_rows.1)
    (wordPrefix (columnSum f L) 5) hcurrent
  have hfirst : (wordPrefix (columnSum f L) 5,
      wordPrefix (columnSum b W) 5) ∈ firstEdges :=
    of_decide_eq_true ((List.all_eq_true.mp hrow)
      (wordPrefix (columnSum b W) 5) hmem)
  have hchoice : wordPrefix (columnSum b W) 5 ∈ knownMiddle ∨
      wordPrefix (columnSum b W) 5 ∈ freshMiddle :=
    of_decide_eq_true ((List.all_eq_true.mp checked_first_destinations)
      (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5) hfirst)
  have hbfresh : wordPrefix (columnSum b W) 5 ∈ freshMiddle := by
    rcases hchoice with hknown | hnew
    · have hk := (List.all_eq_true.mp checked_known_middle)
        (wordPrefix (columnSum b W) 5) hknown
      have htime := known_time_le 3 n (t-1) hn b W hb (by omega) hk
      omega
    · exact hnew
  have hbconf := (List.all_eq_true.mp checked_middle_shapes)
    (wordPrefix (columnSum b W) 5) hbfresh
  have hshift : (t-1)-1 = t-2 := by omega
  have hc' : Canonical (orbit n ((t-1)-1)) c V := by
    simpa only [hshift] using hc
  obtain ⟨hV,hwc,_houtc,hmemc⟩ :=
    same_predecessor_mem n (t-1) (by omega) c b V W hc' hb (by omega) hbconf
  have hrowc := (List.all_eq_true.mp checked_rows.2)
    (wordPrefix (columnSum b W) 5) hbfresh
  have hcchoice : wordPrefix (columnSum c V) 5 ∈ rankCuts ∨
      (wordPrefix (columnSum b W) 5,wordPrefix (columnSum c V) 5) ∈ secondEdges :=
    of_decide_eq_true ((List.all_eq_true.mp hrowc)
      (wordPrefix (columnSum c V) 5) hmemc)
  have hsecond : (wordPrefix (columnSum b W) 5,
      wordPrefix (columnSum c V) 5) ∈ secondEdges := by
    rcases hcchoice with hcut | hgood
    · have hk := (List.all_eq_true.mp checked_rank_cuts)
        (wordPrefix (columnSum c V) 5) hcut
      have htime := known_time_le 2 n (t-2) hn c V hc (by omega) hk
      omega
    · exact hgood
  have hjoinrow := (List.all_eq_true.mp checked_join)
    (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5) hfirst
  have hjoin : wordPrefix (columnSum b W) 5 ≠ wordPrefix (columnSum b W) 5 ∨
      (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5,
        wordPrefix (columnSum c V) 5) ∈ retainedTriples :=
    of_decide_eq_true ((List.all_eq_true.mp hjoinrow)
      (wordPrefix (columnSum b W) 5,wordPrefix (columnSum c V) 5) hsecond)
  have htriple : (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5,
      wordPrefix (columnSum c V) 5) ∈ retainedTriples := by
    rcases hjoin with hbad | hgood
    · exact False.elim (hbad rfl)
    · exact hgood
  have hheads : columnSum f L 0 = 18 ∧ columnSum b W 0 = 9 ∧
      columnSum c V 0 = 4 :=
    of_decide_eq_true ((List.all_eq_true.mp checked_heads)
      (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5,
        wordPrefix (columnSum c V) 5) htriple)
  have hbAdm := NormalizationBridge.canonical_admissible (orbit n (t-1)) b W hb
  have hcAdm := NormalizationBridge.canonical_admissible (orbit n (t-2)) c V hc
  have hout0 : nextColumns (columnSum b W) W 0 = columnSum f L 0 :=
    congrArg (fun w : Word => w[0]!) hout
  have hzeroB := source_outer_test_nongrowth (columnSum b W) W hbAdm
    (Or.inl (by omega))
  have hzeroC := source_outer_test_nongrowth (columnSum c V) V hcAdm
    (Or.inr (by omega))
  have hwidthB : nextWidth (columnSum b W) W = W := by
    simp [nextWidth,hzeroB]
  have hwidthC : nextWidth (columnSum c V) V = V := by
    simp [nextWidth,hzeroC]
  exact ⟨hV,hW,hw.symm.trans hwidthB,hwc.symm.trans hwidthC,
    hzeroC,hzeroB,hheads.1,hheads.2.1,hheads.2.2,htriple⟩

theorem actual196_history
    (t : Nat) (c b f : Nat → Nat) (V W L : Nat)
    (hc : Canonical (orbit 196 (t-2)) c V)
    (hb : Canonical (orbit 196 (t-1)) b W)
    (hf : Canonical (orbit 196 t) f L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum f L) 5 ∈ outerTargets) :
    6 ≤ V ∧ 6 ≤ W ∧ L = W ∧ W = V ∧
      carry (columnSum c V) V = 0 ∧ carry (columnSum b W) W = 0 ∧
      columnSum f L 0 = 18 ∧ columnSum b W 0 = 9 ∧ columnSum c V 0 = 4 ∧
      (wordPrefix (columnSum f L) 5,wordPrefix (columnSum b W) 5,
        wordPrefix (columnSum c V) 5) ∈ retainedTriples := by
  have hconf := (List.all_eq_true.mp checked_outer_shapes)
    (wordPrefix (columnSum f L) 5) hcurrent
  have hL7 := conflict_width_seven (columnSum f L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) f L hf) hL hconf
  obtain ⟨d,N,hd,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d f N L hd hf
  have ht : 5 ≤ t := by omega
  exact numeric_after_five 196 t (by decide) ht c b f V W L hc hb hf hL hcurrent

#print axioms checked_rows
#print axioms numeric_after_five
#print axioms actual196_history
end P196.Direct196Nongrowth.ElevenOuterEighteenTwoNongrowth
