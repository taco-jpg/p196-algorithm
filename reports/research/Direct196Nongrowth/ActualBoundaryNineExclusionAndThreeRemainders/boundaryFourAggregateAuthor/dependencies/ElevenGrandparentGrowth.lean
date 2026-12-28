import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.NeighborFiveRankCertificate

/-!
Twenty correlated Eleven-family grandparent cases, extracted from saved e3b rows.
Only the 33 previously unformalized bridge rows receive new finite checks.
All accepted rank certificates and numeric rank transport are imported unchanged.
This checkpoint source is uncompiled until its original three-stage gate passes.
-/
namespace P196.Direct196Nongrowth.ElevenGrandparentGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def middleRoots : List Word := [[2,9,0,5,0],[2,9,2,10,0],[2,9,2,10,2]]
def directCuts : List Word := [[4,18,0,10,7],[4,18,5,0,3]]
def freshCuts : List Word := [[4,18,0,10,1],[4,18,0,10,5],[4,18,5,0,1],[4,18,5,0,6],[4,18,5,4,16],[4,18,0,10,6],[4,18,5,0,2],[4,18,0,10,2],[4,18,5,0,7],[4,18,5,4,17]]
def cutRoots : List Word := directCuts ++ freshCuts
def growthTargets : List Word := [[9,16,2,0,3],[9,16,2,0,12],[9,16,11,0,3],[9,16,11,0,12],[9,16,11,9,12],[9,16,2,0,4],[9,16,2,0,13],[9,16,11,0,4],[9,16,11,0,13],[9,16,11,9,13],[9,16,2,0,5],[9,16,2,0,14],[9,16,11,0,5],[9,16,11,0,14],[9,16,11,9,14],[9,16,2,0,6],[9,16,2,0,15],[9,16,11,0,6],[9,16,11,0,15],[9,16,11,9,15]]
def retainedTargets : List Word := [[9,16,11,9,12],[9,16,11,9,13],[9,16,11,9,14],[9,16,11,9,15]]
def retainedPairs : List (Word × Word) := [([9,16,11,9,12],[18,7,4,5,7]),([9,16,11,9,12],[18,7,4,5,16]),([9,16,11,9,12],[18,7,4,14,7]),([9,16,11,9,12],[18,7,4,14,16]),([9,16,11,9,12],[18,7,13,5,7]),([9,16,11,9,12],[18,7,13,5,16]),([9,16,11,9,12],[18,7,13,14,7]),([9,16,11,9,12],[18,7,13,14,16]),([9,16,11,9,12],[18,16,4,5,7]),([9,16,11,9,12],[18,16,4,5,16]),([9,16,11,9,12],[18,16,4,14,7]),([9,16,11,9,12],[18,16,4,14,16]),([9,16,11,9,12],[18,16,13,5,7]),([9,16,11,9,12],[18,16,13,5,16]),([9,16,11,9,12],[18,16,13,14,7]),([9,16,11,9,12],[18,16,13,14,16]),([9,16,11,9,13],[18,7,4,5,8]),([9,16,11,9,13],[18,7,4,5,17]),([9,16,11,9,13],[18,7,4,14,8]),([9,16,11,9,13],[18,7,4,14,17]),([9,16,11,9,13],[18,7,13,5,8]),([9,16,11,9,13],[18,7,13,5,17]),([9,16,11,9,13],[18,7,13,14,8]),([9,16,11,9,13],[18,7,13,14,17]),([9,16,11,9,13],[18,16,4,5,8]),([9,16,11,9,13],[18,16,4,5,17]),([9,16,11,9,13],[18,16,4,14,8]),([9,16,11,9,13],[18,16,4,14,17]),([9,16,11,9,13],[18,16,13,5,8]),([9,16,11,9,13],[18,16,13,5,17]),([9,16,11,9,13],[18,16,13,14,8]),([9,16,11,9,13],[18,16,13,14,17]),([9,16,11,9,14],[18,7,4,5,9]),([9,16,11,9,14],[18,7,4,5,18]),([9,16,11,9,14],[18,7,4,14,18]),([9,16,11,9,14],[18,7,13,5,9]),([9,16,11,9,14],[18,7,13,5,18]),([9,16,11,9,14],[18,7,13,14,18]),([9,16,11,9,14],[18,16,4,5,9]),([9,16,11,9,14],[18,16,4,5,18]),([9,16,11,9,14],[18,16,4,14,18]),([9,16,11,9,14],[18,16,13,5,9]),([9,16,11,9,14],[18,16,13,5,18]),([9,16,11,9,14],[18,16,13,14,18]),([9,16,11,9,15],[18,7,4,5,9]),([9,16,11,9,15],[18,7,13,5,9]),([9,16,11,9,15],[18,16,4,5,9]),([9,16,11,9,15],[18,16,13,5,9])]

private instance rankLookupDecidable (bound : Nat) (entry : Option Nat) :
    Decidable (match entry with
      | none => False
      | some r => r ≤ bound) := by
  cases entry with
  | none => exact isFalse (fun h => h)
  | some r => exact Nat.decLe r bound

def knownRankLe (bound : Nat) (w : Word) : Bool := decide
  ((match lookup NeighborFiveRankCertificate.rankTree w with
      | none => False
      | some r => r ≤ bound) ∨
   (match lookup GrandparentNongrowthFiveCuts.rankTree w with
      | none => False
      | some r => r ≤ bound))

def middleAllowed (w : Word) : Bool :=
  decide (w ∈ middleRoots ∨ knownRankLe 1 w = true)

def incomingAllowed (p q : Word) : Bool :=
  decide (q ∈ cutRoots ∨ (p,q) ∈ retainedPairs)

private abbrev shortWidthConflict :=
  EarlierFiveAncestryCuts.shortWidthConflict

private theorem row_000 :
    (SevenColumn.prefixPredecessors [2,9,0,5,0]).all (knownRankLe 0) = true := by
  decide

private theorem row_001 :
    (SevenColumn.prefixPredecessors [2,9,2,10,0]).all (knownRankLe 0) = true := by
  decide

private theorem row_002 :
    (SevenColumn.prefixPredecessors [2,9,2,10,2]).all (knownRankLe 0) = true := by
  decide

private theorem row_003 :
    (SevenColumn.prefixPredecessors [4,18,0,10,1]).all middleAllowed = true := by
  decide

private theorem row_004 :
    (SevenColumn.prefixPredecessors [4,18,0,10,5]).all middleAllowed = true := by
  decide

private theorem row_005 :
    (SevenColumn.prefixPredecessors [4,18,5,0,1]).all middleAllowed = true := by
  decide

private theorem row_006 :
    (SevenColumn.prefixPredecessors [4,18,5,0,6]).all middleAllowed = true := by
  decide

private theorem row_007 :
    (SevenColumn.prefixPredecessors [4,18,5,4,16]).all middleAllowed = true := by
  decide

private theorem row_008 :
    (SevenColumn.prefixPredecessors [4,18,0,10,6]).all middleAllowed = true := by
  decide

private theorem row_009 :
    (SevenColumn.prefixPredecessors [4,18,5,0,2]).all middleAllowed = true := by
  decide

private theorem row_010 :
    (SevenColumn.prefixPredecessors [4,18,0,10,2]).all middleAllowed = true := by
  decide

private theorem row_011 :
    (SevenColumn.prefixPredecessors [4,18,5,0,7]).all middleAllowed = true := by
  decide

private theorem row_012 :
    (SevenColumn.prefixPredecessors [4,18,5,4,17]).all middleAllowed = true := by
  decide

private theorem row_013 :
    (SevenColumn.prefixPredecessors [9,16,2,0,3]).all (incomingAllowed [9,16,2,0,3]) = true := by
  decide

private theorem row_014 :
    (SevenColumn.prefixPredecessors [9,16,2,0,12]).all (incomingAllowed [9,16,2,0,12]) = true := by
  decide

private theorem row_015 :
    (SevenColumn.prefixPredecessors [9,16,11,0,3]).all (incomingAllowed [9,16,11,0,3]) = true := by
  decide

private theorem row_016 :
    (SevenColumn.prefixPredecessors [9,16,11,0,12]).all (incomingAllowed [9,16,11,0,12]) = true := by
  decide

private theorem row_017 :
    (SevenColumn.prefixPredecessors [9,16,11,9,12]).all (incomingAllowed [9,16,11,9,12]) = true := by
  decide

private theorem row_018 :
    (SevenColumn.prefixPredecessors [9,16,2,0,4]).all (incomingAllowed [9,16,2,0,4]) = true := by
  decide

private theorem row_019 :
    (SevenColumn.prefixPredecessors [9,16,2,0,13]).all (incomingAllowed [9,16,2,0,13]) = true := by
  decide

private theorem row_020 :
    (SevenColumn.prefixPredecessors [9,16,11,0,4]).all (incomingAllowed [9,16,11,0,4]) = true := by
  decide

private theorem row_021 :
    (SevenColumn.prefixPredecessors [9,16,11,0,13]).all (incomingAllowed [9,16,11,0,13]) = true := by
  decide

private theorem row_022 :
    (SevenColumn.prefixPredecessors [9,16,11,9,13]).all (incomingAllowed [9,16,11,9,13]) = true := by
  decide

private theorem row_023 :
    (SevenColumn.prefixPredecessors [9,16,2,0,5]).all (incomingAllowed [9,16,2,0,5]) = true := by
  decide

private theorem row_024 :
    (SevenColumn.prefixPredecessors [9,16,2,0,14]).all (incomingAllowed [9,16,2,0,14]) = true := by
  decide

private theorem row_025 :
    (SevenColumn.prefixPredecessors [9,16,11,0,5]).all (incomingAllowed [9,16,11,0,5]) = true := by
  decide

private theorem row_026 :
    (SevenColumn.prefixPredecessors [9,16,11,0,14]).all (incomingAllowed [9,16,11,0,14]) = true := by
  decide

private theorem row_027 :
    (SevenColumn.prefixPredecessors [9,16,11,9,14]).all (incomingAllowed [9,16,11,9,14]) = true := by
  decide

private theorem row_028 :
    (SevenColumn.prefixPredecessors [9,16,2,0,6]).all (incomingAllowed [9,16,2,0,6]) = true := by
  decide

private theorem row_029 :
    (SevenColumn.prefixPredecessors [9,16,2,0,15]).all (incomingAllowed [9,16,2,0,15]) = true := by
  decide

private theorem row_030 :
    (SevenColumn.prefixPredecessors [9,16,11,0,6]).all (incomingAllowed [9,16,11,0,6]) = true := by
  decide

private theorem row_031 :
    (SevenColumn.prefixPredecessors [9,16,11,0,15]).all (incomingAllowed [9,16,11,0,15]) = true := by
  decide

private theorem row_032 :
    (SevenColumn.prefixPredecessors [9,16,11,9,15]).all (incomingAllowed [9,16,11,9,15]) = true := by
  decide

theorem checked_rows :
    middleRoots.all (fun p => (SevenColumn.prefixPredecessors p).all (knownRankLe 0)) = true ∧
    freshCuts.all (fun p => (SevenColumn.prefixPredecessors p).all middleAllowed) = true ∧
    growthTargets.all (fun p => (SevenColumn.prefixPredecessors p).all (incomingAllowed p)) = true := by
  refine ⟨?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [middleRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact row_000
    · exact row_001
    · exact row_002
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [freshCuts,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_003
    · exact row_004
    · exact row_005
    · exact row_006
    · exact row_007
    · exact row_008
    · exact row_009
    · exact row_010
    · exact row_011
    · exact row_012
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [growthTargets,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_013
    · exact row_014
    · exact row_015
    · exact row_016
    · exact row_017
    · exact row_018
    · exact row_019
    · exact row_020
    · exact row_021
    · exact row_022
    · exact row_023
    · exact row_024
    · exact row_025
    · exact row_026
    · exact row_027
    · exact row_028
    · exact row_029
    · exact row_030
    · exact row_031
    · exact row_032

private theorem checked_middle_shapes :
    middleRoots.all shortWidthConflict = true := by decide

private theorem checked_fresh_shapes :
    freshCuts.all shortWidthConflict = true := by decide

private theorem checked_target_shapes :
    growthTargets.all shortWidthConflict = true := by decide

private theorem checked_direct_cuts :
    directCuts.all (knownRankLe 2) = true := by decide

private theorem checked_pairs :
    retainedPairs.all (fun p => decide (p.1 ∈ retainedTargets ∧ p.2[0]! = 18)) = true := by
  decide

private theorem known_time_le
    (bound n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hk : knownRankLe bound (wordPrefix (columnSum d L) 5) = true) :
    t ≤ bound := by
  unfold knownRankLe at hk
  have hor := of_decide_eq_true hk
  rcases hor with hN | hG
  · cases hl : lookup NeighborFiveRankCertificate.rankTree (wordPrefix (columnSum d L) 5) with
    | none =>
      have hfalse : False := by simpa only [hl] using hN
      exact False.elim hfalse
    | some r =>
      have hr : r ≤ bound := by simpa only [hl] using hN
      have hw : NeighborFiveRankCertificate.rankTree.All
          (fun w _r => w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
        simpa only [NeighborFiveRankCertificate.shortWidthConflict,EarlierFiveAncestryCuts.shortWidthConflict]
          using NeighborFiveRankCertificate.checked_widths
      exact Nat.le_trans
        (EarlierFiveAncestryCuts.numeric_time_le_rank NeighborFiveRankCertificate.rankTree
          NeighborFiveRankCertificate.checked_rows hw n hn t d L r hd hL hl) hr
  · cases hl : lookup GrandparentNongrowthFiveCuts.rankTree (wordPrefix (columnSum d L) 5) with
    | none =>
      have hfalse : False := by simpa only [hl] using hG
      exact False.elim hfalse
    | some r =>
      have hr : r ≤ bound := by simpa only [hl] using hG
      have hw : GrandparentNongrowthFiveCuts.rankTree.All
          (fun w _r => w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
        simpa only [GrandparentNongrowthFiveCuts.shortWidthConflict,EarlierFiveAncestryCuts.shortWidthConflict]
          using GrandparentNongrowthFiveCuts.checked_widths
      exact Nat.le_trans
        (EarlierFiveAncestryCuts.numeric_time_le_rank GrandparentNongrowthFiveCuts.rankTree
          GrandparentNongrowthFiveCuts.checked_rows hw n hn t d L r hd hL hl) hr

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
  exact ⟨hW6,hw,hmem⟩

private theorem numeric_after_two_no_middle
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ middleRoots := by
  intro hmiddle
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have hconf := (List.all_eq_true.mp checked_middle_shapes)
    (wordPrefix (columnSum d L) 5) hmiddle
  obtain ⟨hW,_hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd hL hconf
  have hrow := (List.all_eq_true.mp checked_rows.1)
    (wordPrefix (columnSum d L) 5) hmiddle
  have hknown := (List.all_eq_true.mp hrow)
    (wordPrefix (columnSum e W) 5) hmem
  have htime := known_time_le 0 n (t-1) hn e W he (by omega) hknown
  omega

theorem numeric_after_three_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcut
  have hc : wordPrefix (columnSum d L) 5 ∈ directCuts ∨
      wordPrefix (columnSum d L) 5 ∈ freshCuts := by
    simpa only [cutRoots,List.mem_append] using hcut
  rcases hc with hdirect | hfresh
  · have hknown := (List.all_eq_true.mp checked_direct_cuts)
      (wordPrefix (columnSum d L) 5) hdirect
    have htime := known_time_le 2 n t hn d L hd hL hknown
    omega
  · obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    have hconf := (List.all_eq_true.mp checked_fresh_shapes)
      (wordPrefix (columnSum d L) 5) hfresh
    obtain ⟨hW,_hw,hmem⟩ :=
      same_predecessor_mem n t (by omega) e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.2.1)
      (wordPrefix (columnSum d L) 5) hfresh
    have hallowed := (List.all_eq_true.mp hrow)
      (wordPrefix (columnSum e W) 5) hmem
    have halts : wordPrefix (columnSum e W) 5 ∈ middleRoots ∨
        knownRankLe 1 (wordPrefix (columnSum e W) 5) = true :=
      of_decide_eq_true hallowed
    rcases halts with hmiddle | hknown
    · exact numeric_after_two_no_middle n (t-1) hn (by omega) e W he
        (by omega) hmiddle
    · have htime := known_time_le 1 n (t-1) hn e W he (by omega) hknown
      omega

theorem numeric_after_four_growth
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ growthTargets) :
    6 ≤ W ∧ wordPrefix (columnSum d L) 5 ∈ retainedTargets ∧
      columnSum e W 0 = 18 ∧ carry (columnSum e W) W = 1 ∧
      L = W+1 ∧
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ retainedPairs := by
  have hconf := (List.all_eq_true.mp checked_target_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
  obtain ⟨hW,hw,hmem⟩ :=
    same_predecessor_mem n t (by omega) e d W L he hd hL hconf
  have hrow := (List.all_eq_true.mp checked_rows.2.2)
    (wordPrefix (columnSum d L) 5) hcurrent
  have hallowed := (List.all_eq_true.mp hrow)
    (wordPrefix (columnSum e W) 5) hmem
  have hpairs :
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ retainedPairs := by
    have halts : wordPrefix (columnSum e W) 5 ∈ cutRoots ∨
        (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ retainedPairs :=
      of_decide_eq_true hallowed
    rcases halts with hcut | hgood
    · exact False.elim
        (numeric_after_three_no_cut_prefix n (t-1) hn (by omega) e W he (by omega) hcut)
    · exact hgood
  have hinfo : wordPrefix (columnSum d L) 5 ∈ retainedTargets ∧
      (wordPrefix (columnSum e W) 5)[0]! = 18 :=
    of_decide_eq_true ((List.all_eq_true.mp checked_pairs)
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) hpairs)
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hq0 : q 0 = 18 := hinfo.2
  have hback := carry_bounded q W ha.2.2.1 (W-1) (Nat.sub_le W 1)
  have hlast := (folded_carry_transition q W 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hlast
  have hg : carry q W = 1 := by omega
  have hwidth : nextWidth q W = W+1 := by simp [nextWidth,hg]
  exact ⟨hW,hinfo.1,hq0,hg,hw.symm.trans hwidth,hpairs⟩

theorem actual196_growth
    (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ growthTargets) :
    6 ≤ W ∧ wordPrefix (columnSum d L) 5 ∈ retainedTargets ∧
      columnSum e W 0 = 18 ∧ carry (columnSum e W) W = 1 ∧
      L = W+1 ∧
      (wordPrefix (columnSum d L) 5,wordPrefix (columnSum e W) 5) ∈ retainedPairs := by
  have hconf := (List.all_eq_true.mp checked_target_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd) hL hconf
  obtain ⟨f,N,hf,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d N L hf hd
  have ht : 4 ≤ t := by omega
  exact numeric_after_four_growth 196 t (by decide) ht e d W L he hd hL hcurrent

#print axioms checked_rows
#print axioms numeric_after_three_no_cut_prefix
#print axioms numeric_after_four_growth
#print axioms actual196_growth

/-- Public access to the unchanged private middle-root exclusion. -/
theorem numeric_after_two_no_middle_export
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ middleRoots := by
  exact numeric_after_two_no_middle n t hn ht d L hd hL

#print axioms numeric_after_two_no_middle_export
end P196.Direct196Nongrowth.ElevenGrandparentGrowth
