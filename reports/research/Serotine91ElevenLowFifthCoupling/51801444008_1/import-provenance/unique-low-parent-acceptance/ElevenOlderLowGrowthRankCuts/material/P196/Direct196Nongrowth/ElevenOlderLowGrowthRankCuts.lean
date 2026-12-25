import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Eleven exclusions among the twelve low-branch growth sources.
The 59 new rows are a closed forest extracted only from the saved e3b/eea
five-column graph. No old rank row is rechecked; the accepted generic
numeric_time_le_rank theorem supplies the orbit transport.
The source draft remains uncompiled until its original strict verification.
-/
namespace P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def rankTree : RankTree :=
  (RankTree.node 3352093 [6,13,13,10,18] 2
  (RankTree.node 2732995 [1,18,8,11,16] 0
  (RankTree.node 2706196 [1,14,10,7,7] 0
  (RankTree.node 2698445 [1,13,7,17,8] 0
  (RankTree.node 2672090 [1,9,10,17,6] 0
  (RankTree.node 2672089 [1,9,10,17,5] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2672111 [1,9,10,18,8] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2706194 [1,14,10,7,5] 0
  (RankTree.node 2698467 [1,13,7,18,11] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2706195 [1,14,10,7,6] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2706604 [1,14,11,9,16] 0
  (RankTree.node 2706602 [1,14,11,9,14] 0
  (RankTree.node 2706217 [1,14,10,8,9] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2706603 [1,14,11,9,15] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2732993 [1,18,8,11,14] 0
  (RankTree.node 2732588 [1,18,7,9,8] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2930246 [3,9,4,0,9] 1
  (RankTree.node 2929450 [3,9,1,15,11] 1
  (RankTree.node 2914276 [3,6,16,14,18] 1
  (RankTree.node 2732997 [1,18,8,11,18] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2914318 [3,6,16,17,3] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2929453 [3,9,1,15,14] 1
  (RankTree.node 2929452 [3,9,1,15,13] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2929495 [3,9,1,17,18] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2983370 [3,16,18,3,9] 1
  (RankTree.node 2930251 [3,9,4,0,14] 1
  (RankTree.node 2930249 [3,9,4,0,12] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2982579 [3,16,15,18,16] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2983378 [3,16,18,3,17] 1
  (RankTree.node 2983375 [3,16,18,3,14] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 4221229 [13,7,8,2,18] 3
  (RankTree.node 3382873 [6,18,3,15,18] 2
  (RankTree.node 3353794 [6,13,18,5,9] 0
  (RankTree.node 3353699 [6,13,18,0,9] 0
  (RankTree.node 3352178 [6,13,13,15,8] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3353704 [6,13,18,0,14] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3382787 [6,18,3,11,8] 2
  (RankTree.node 3382783 [6,18,3,11,4] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3382788 [6,18,3,11,9] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 3483811 [7,13,17,8,9] 2
  (RankTree.node 3384403 [6,18,8,1,9] 2
  (RankTree.node 3384398 [6,18,8,1,4] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3482201 [7,13,12,18,14] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3514510 [7,18,7,9,4] 0
  (RankTree.node 3483816 [7,13,17,8,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 4286200 [13,16,17,2,9] 3
  (RankTree.node 4224649 [13,7,17,11,18] 1
  (RankTree.node 4224469 [13,7,17,2,9] 1
  (RankTree.node 4221400 [13,7,8,11,18] 5
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4224478 [13,7,17,2,18] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4282960 [13,16,8,2,18] 3
  (RankTree.node 4282951 [13,16,8,2,9] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4283131 [13,16,8,11,18] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 4484693 [15,7,15,18,9] 3
  (RankTree.node 4286380 [13,16,17,11,18] 0
  (RankTree.node 4286209 [13,16,17,2,18] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4481444 [15,7,6,18,9] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4546424 [15,16,15,18,9] 1
  (RankTree.node 4543175 [15,16,6,18,9] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))

def cutRoots : List Word := [[13,7,8,2,18],[13,7,8,11,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]]

private theorem row_000 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,17,5] 0 = true := by
  decide

private theorem row_001 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,17,6] 0 = true := by
  decide

private theorem row_002 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,18,8] 0 = true := by
  decide

private theorem row_003 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,8] 0 = true := by
  decide

private theorem row_004 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,18,11] 0 = true := by
  decide

private theorem row_005 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,5] 0 = true := by
  decide

private theorem row_006 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,6] 0 = true := by
  decide

private theorem row_007 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,7] 0 = true := by
  decide

private theorem row_008 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,8,9] 0 = true := by
  decide

private theorem row_009 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,14] 0 = true := by
  decide

private theorem row_010 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,15] 0 = true := by
  decide

private theorem row_011 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,16] 0 = true := by
  decide

private theorem row_012 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,9,8] 0 = true := by
  decide

private theorem row_013 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,14] 0 = true := by
  decide

private theorem row_014 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,16] 0 = true := by
  decide

private theorem row_015 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,18] 0 = true := by
  decide

private theorem row_016 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,18] 1 = true := by
  decide

private theorem row_017 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,17,3] 1 = true := by
  decide

private theorem row_018 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,11] 1 = true := by
  decide

private theorem row_019 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,13] 1 = true := by
  decide

private theorem row_020 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,14] 1 = true := by
  decide

private theorem row_021 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,17,18] 1 = true := by
  decide

private theorem row_022 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,9] 1 = true := by
  decide

private theorem row_023 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,12] 1 = true := by
  decide

private theorem row_024 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,14] 1 = true := by
  decide

private theorem row_025 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,18,16] 1 = true := by
  decide

private theorem row_026 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,9] 1 = true := by
  decide

private theorem row_027 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,14] 1 = true := by
  decide

private theorem row_028 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,17] 1 = true := by
  decide

private theorem row_029 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,18] 2 = true := by
  decide

private theorem row_030 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,15,8] 4 = true := by
  decide

private theorem row_031 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,9] 0 = true := by
  decide

private theorem row_032 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,14] 0 = true := by
  decide

private theorem row_033 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,5,9] 0 = true := by
  decide

private theorem row_034 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,4] 2 = true := by
  decide

private theorem row_035 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,8] 2 = true := by
  decide

private theorem row_036 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,9] 2 = true := by
  decide

private theorem row_037 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,15,18] 2 = true := by
  decide

private theorem row_038 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,8,1,4] 2 = true := by
  decide

private theorem row_039 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,8,1,9] 2 = true := by
  decide

private theorem row_040 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,18,14] 2 = true := by
  decide

private theorem row_041 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,8,9] 2 = true := by
  decide

private theorem row_042 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,8,14] 2 = true := by
  decide

private theorem row_043 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,9,4] 0 = true := by
  decide

private theorem row_044 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,8,2,18] 3 = true := by
  decide

private theorem row_045 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,8,11,18] 5 = true := by
  decide

private theorem row_046 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,9] 1 = true := by
  decide

private theorem row_047 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,18] 0 = true := by
  decide

private theorem row_048 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,11,18] 1 = true := by
  decide

private theorem row_049 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,2,9] 3 = true := by
  decide

private theorem row_050 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,2,18] 3 = true := by
  decide

private theorem row_051 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,11,18] 3 = true := by
  decide

private theorem row_052 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,2,9] 3 = true := by
  decide

private theorem row_053 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,2,18] 3 = true := by
  decide

private theorem row_054 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,11,18] 0 = true := by
  decide

private theorem row_055 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,18,9] 3 = true := by
  decide

private theorem row_056 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,18,9] 3 = true := by
  decide

private theorem row_057 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,18,9] 0 = true := by
  decide

private theorem row_058 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,18,9] 1 = true := by
  decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, ⟨True.intro, row_002, True.intro⟩⟩, row_003, ⟨⟨True.intro, row_004, True.intro⟩, row_005, ⟨True.intro, row_006, True.intro⟩⟩⟩, row_007, ⟨⟨⟨True.intro, row_008, True.intro⟩, row_009, ⟨True.intro, row_010, True.intro⟩⟩, row_011, ⟨⟨True.intro, row_012, True.intro⟩, row_013, True.intro⟩⟩⟩, row_014, ⟨⟨⟨⟨True.intro, row_015, True.intro⟩, row_016, ⟨True.intro, row_017, True.intro⟩⟩, row_018, ⟨⟨True.intro, row_019, True.intro⟩, row_020, ⟨True.intro, row_021, True.intro⟩⟩⟩, row_022, ⟨⟨⟨True.intro, row_023, True.intro⟩, row_024, ⟨True.intro, row_025, True.intro⟩⟩, row_026, ⟨⟨True.intro, row_027, True.intro⟩, row_028, True.intro⟩⟩⟩⟩, row_029, ⟨⟨⟨⟨⟨True.intro, row_030, True.intro⟩, row_031, ⟨True.intro, row_032, True.intro⟩⟩, row_033, ⟨⟨True.intro, row_034, True.intro⟩, row_035, ⟨True.intro, row_036, True.intro⟩⟩⟩, row_037, ⟨⟨⟨True.intro, row_038, True.intro⟩, row_039, ⟨True.intro, row_040, True.intro⟩⟩, row_041, ⟨⟨True.intro, row_042, True.intro⟩, row_043, True.intro⟩⟩⟩, row_044, ⟨⟨⟨⟨True.intro, row_045, True.intro⟩, row_046, ⟨True.intro, row_047, True.intro⟩⟩, row_048, ⟨⟨True.intro, row_049, True.intro⟩, row_050, ⟨True.intro, row_051, True.intro⟩⟩⟩, row_052, ⟨⟨⟨True.intro, row_053, True.intro⟩, row_054, ⟨True.intro, row_055, True.intro⟩⟩, row_056, ⟨⟨True.intro, row_057, True.intro⟩, row_058, True.intro⟩⟩⟩⟩⟩

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by
  decide

private theorem checked_initials : cutRoots.all (checkInitial rankTree 5) = true := by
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

theorem numeric_after_six_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr5⟩ := checkInitial_sound hc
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
  obtain ⟨r,hr,_hr5⟩ := checkInitial_sound hc
  have hconf := (lookup_all checked_widths hr).2
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd) hL hconf
  obtain ⟨f,N,hf,_hl,hh⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d f L N hd hf).1
  have ht : 6 ≤ t := by omega
  exact (numeric_after_six_no_cut_prefix 196 t (by decide) ht d L hd hL) hcurrent

#print axioms checked_rows
#print axioms numeric_after_six_no_cut_prefix
#print axioms actual196_no_cut_prefix

end P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts
