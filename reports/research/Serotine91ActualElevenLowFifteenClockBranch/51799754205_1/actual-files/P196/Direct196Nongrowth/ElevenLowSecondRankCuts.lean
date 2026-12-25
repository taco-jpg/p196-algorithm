import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Four additional exclusions below the surviving low growth source.
All14 new rows come from the existing saved e3b graph; maximum rank3.
The accepted generic rank transport is reused without any new induction.
This draft remains uncompiled until its original strict verification.
-/
namespace P196.Direct196Nongrowth.ElevenLowSecondRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def rankTree : RankTree :=
  (RankTree.node 3483683 [7,13,17,1,14] 2
  (RankTree.node 2914274 [3,6,16,14,16] 1
  (RankTree.node 2732961 [1,18,8,10,1] 0
  (RankTree.node 2698444 [1,13,7,17,7] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2732963 [1,18,8,10,3] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2983311 [3,16,18,0,7] 1
  (RankTree.node 2983308 [3,16,18,0,4] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3483678 [7,13,17,1,9] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 4484427 [15,7,15,4,9] 3
  (RankTree.node 3512767 [7,18,2,12,9] 0
  (RankTree.node 3512762 [7,18,2,12,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3514377 [7,18,7,2,4] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4546158 [15,16,15,4,9] 1
  (RankTree.node 4542909 [15,16,6,4,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))

def cutRoots : List Word := [[3,6,16,14,16],[15,7,15,4,9],[15,16,6,4,9],[15,16,15,4,9]]

private theorem row_000 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7] 0 = true := by
  decide

private theorem row_001 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1] 0 = true := by
  decide

private theorem row_002 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3] 0 = true := by
  decide

private theorem row_003 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16] 1 = true := by
  decide

private theorem row_004 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4] 1 = true := by
  decide

private theorem row_005 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7] 1 = true := by
  decide

private theorem row_006 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9] 2 = true := by
  decide

private theorem row_007 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14] 2 = true := by
  decide

private theorem row_008 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4] 0 = true := by
  decide

private theorem row_009 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9] 0 = true := by
  decide

private theorem row_010 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4] 0 = true := by
  decide

private theorem row_011 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9] 3 = true := by
  decide

private theorem row_012 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9] 1 = true := by
  decide

private theorem row_013 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9] 1 = true := by
  decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact ⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, ⟨True.intro, row_002, True.intro⟩⟩, row_003, ⟨⟨True.intro, row_004, True.intro⟩, row_005, ⟨True.intro, row_006, True.intro⟩⟩⟩, row_007, ⟨⟨⟨True.intro, row_008, True.intro⟩, row_009, ⟨True.intro, row_010, True.intro⟩⟩, row_011, ⟨⟨True.intro, row_012, True.intro⟩, row_013, True.intro⟩⟩⟩

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by
  decide

private theorem checked_initials : cutRoots.all (checkInitial rankTree 3) = true := by
  decide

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

theorem numeric_after_four_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr3⟩ := checkInitial_sound hc
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

theorem actual196_no_cut_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hcurrent
  obtain ⟨r,hr,_hr3⟩ := checkInitial_sound hc
  have hconf := (lookup_all checked_widths hr).2
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd) hL hconf
  obtain ⟨f,N,hf,_hl,hh⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d f L N hd hf).1
  have ht : 4 ≤ t := by omega
  exact (numeric_after_four_no_cut_prefix 196 t (by decide) ht d L hd hL) hcurrent

#print axioms checked_rows
#print axioms numeric_after_four_no_cut_prefix
#print axioms actual196_no_cut_prefix

end P196.Direct196Nongrowth.ElevenLowSecondRankCuts
