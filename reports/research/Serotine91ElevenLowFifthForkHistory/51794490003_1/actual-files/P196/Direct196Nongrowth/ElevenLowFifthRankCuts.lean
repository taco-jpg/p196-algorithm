import P196.Direct196Nongrowth.ElevenLowFourthRankCuts

/-!
Ten fifth-fork alternatives have a44-row saved closure.
Only32 new transition rows are checked; twelve old rows are reused through
the accepted87-row checked_rows and rank transport. Private width data
is projected separately because the old width lemma is not public.
-/
namespace P196.Direct196Nongrowth.ElevenLowFifthRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def levelZero : List Word := [[1,1,16,12,0],[1,1,16,12,4],[1,12,8,1,9],[2,3,13,5,0]]
def levelOne : List Word := [[2,3,13,5,1],[2,3,13,5,10],[3,4,17,3,9],[3,7,6,16,11],[3,7,6,18,16],[3,7,6,18,18],[4,7,6,11,0]]
def levelTwo : List Word := [[4,7,6,11,2],[4,7,6,12,1],[6,9,14,3,3],[6,9,14,7,13],[6,9,14,7,17],[6,9,14,7,18],[6,14,13,13,2],[6,14,13,13,3],[6,14,13,17,12],[6,14,13,17,13],[6,14,13,17,17],[8,14,13,2,1],[8,14,13,2,2]]
def levelThree : List Word := [[8,14,13,2,6],[8,14,13,4,4],[13,9,8,7,6],[13,9,8,7,7],[13,9,8,16,6],[13,9,8,16,7],[13,9,8,16,15],[13,9,8,16,16]]
def lowerOne : List Word := levelZero ++ levelOne
def lowerTwo : List Word := levelZero ++ (levelOne ++ levelTwo)
def cutRoots : List Word := [[13,9,8,7,7],[13,9,8,16,7],[13,9,8,16,16],[8,14,13,2,2],[8,14,13,2,6],[13,9,8,7,6],[13,9,8,16,6],[13,9,8,16,15],[8,14,13,2,1],[8,14,13,4,4]]

def knownRankAtMost (k : Nat) (w : Word) : Bool :=
  match lookup ElevenLowFourthRankCuts.rankTree w with
  | none => false
  | some r => decide (r ≤ k)

private theorem row_000 :
    (SevenColumn.prefixPredecessors [1,1,16,12,0]).all (fun _ => false) = true := by
  decide

private theorem row_001 :
    (SevenColumn.prefixPredecessors [1,1,16,12,4]).all (fun _ => false) = true := by
  decide

private theorem row_002 :
    (SevenColumn.prefixPredecessors [1,12,8,1,9]).all (fun _ => false) = true := by
  decide

private theorem row_003 :
    (SevenColumn.prefixPredecessors [2,3,13,5,0]).all (fun _ => false) = true := by
  decide

private theorem row_004 :
    (SevenColumn.prefixPredecessors [2,3,13,5,1]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_005 :
    (SevenColumn.prefixPredecessors [2,3,13,5,10]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_006 :
    (SevenColumn.prefixPredecessors [3,4,17,3,9]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_007 :
    (SevenColumn.prefixPredecessors [3,7,6,16,11]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_008 :
    (SevenColumn.prefixPredecessors [3,7,6,18,16]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_009 :
    (SevenColumn.prefixPredecessors [3,7,6,18,18]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_010 :
    (SevenColumn.prefixPredecessors [4,7,6,11,0]).all 
      (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w) = true := by
  decide

private theorem row_011 :
    (SevenColumn.prefixPredecessors [4,7,6,11,2]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_012 :
    (SevenColumn.prefixPredecessors [4,7,6,12,1]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_013 :
    (SevenColumn.prefixPredecessors [6,9,14,3,3]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_014 :
    (SevenColumn.prefixPredecessors [6,9,14,7,13]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_015 :
    (SevenColumn.prefixPredecessors [6,9,14,7,17]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_016 :
    (SevenColumn.prefixPredecessors [6,9,14,7,18]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_017 :
    (SevenColumn.prefixPredecessors [6,14,13,13,2]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_018 :
    (SevenColumn.prefixPredecessors [6,14,13,13,3]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_019 :
    (SevenColumn.prefixPredecessors [6,14,13,17,12]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_020 :
    (SevenColumn.prefixPredecessors [6,14,13,17,13]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_021 :
    (SevenColumn.prefixPredecessors [6,14,13,17,17]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_022 :
    (SevenColumn.prefixPredecessors [8,14,13,2,1]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_023 :
    (SevenColumn.prefixPredecessors [8,14,13,2,2]).all 
      (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w) = true := by
  decide

private theorem row_024 :
    (SevenColumn.prefixPredecessors [8,14,13,2,6]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_025 :
    (SevenColumn.prefixPredecessors [8,14,13,4,4]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_026 :
    (SevenColumn.prefixPredecessors [13,9,8,7,6]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_027 :
    (SevenColumn.prefixPredecessors [13,9,8,7,7]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_028 :
    (SevenColumn.prefixPredecessors [13,9,8,16,6]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_029 :
    (SevenColumn.prefixPredecessors [13,9,8,16,7]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_030 :
    (SevenColumn.prefixPredecessors [13,9,8,16,15]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

private theorem row_031 :
    (SevenColumn.prefixPredecessors [13,9,8,16,16]).all 
      (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w) = true := by
  decide

theorem checked_rows :
    levelZero.all (fun p =>
      (SevenColumn.prefixPredecessors p).all (fun _ => false)) = true ∧
    levelOne.all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ levelZero) || knownRankAtMost 0 w)) = true ∧
    levelTwo.all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ lowerOne) || knownRankAtMost 1 w)) = true ∧
    levelThree.all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ lowerTwo) || knownRankAtMost 2 w)) = true := by
  refine ⟨?_,?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [levelZero,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact row_000
    · exact row_001
    · exact row_002
    · exact row_003
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [levelOne,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_004
    · exact row_005
    · exact row_006
    · exact row_007
    · exact row_008
    · exact row_009
    · exact row_010
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [levelTwo,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_011
    · exact row_012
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
  · apply List.all_eq_true.mpr
    intro p hp
    simp only [levelThree,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_024
    · exact row_025
    · exact row_026
    · exact row_027
    · exact row_028
    · exact row_029
    · exact row_030
    · exact row_031

private theorem checked_zero_shapes :
    levelZero.all shortWidthConflict = true := by decide

private theorem checked_one_shapes :
    levelOne.all shortWidthConflict = true := by decide

private theorem checked_two_shapes :
    levelTwo.all shortWidthConflict = true := by decide

private theorem checked_three_shapes :
    levelThree.all shortWidthConflict = true := by decide

private theorem checked_root_shapes :
    cutRoots.all shortWidthConflict = true := by decide

private theorem checked_cuts :
    cutRoots.all (fun w => decide (w ∈ levelTwo ∨ w ∈ levelThree)) = true := by decide

private theorem checked_old_widths :
    ElevenLowFourthRankCuts.rankTree.All
      (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by decide

private theorem known_time_le
    (n t k : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hk : knownRankAtMost k (wordPrefix (columnSum d L) 5) = true) :
    t ≤ k := by
  unfold knownRankAtMost at hk
  cases hl : lookup ElevenLowFourthRankCuts.rankTree
      (wordPrefix (columnSum d L) 5) with
  | none =>
    have hfalse : false = true := by simpa only [hl] using hk
    cases hfalse
  | some r =>
    have hrb : decide (r ≤ k) = true := by simpa only [hl] using hk
    have hr : r ≤ k := of_decide_eq_true hrb
    exact Nat.le_trans
      (EarlierFiveAncestryCuts.numeric_time_le_rank
        ElevenLowFourthRankCuts.rankTree
        ElevenLowFourthRankCuts.checked_rows checked_old_widths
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

private theorem zero_time_le
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ levelZero) :
    t ≤ 0 := by
  by_cases hz : t = 0
  · omega
  · have ht : 1 ≤ t := by omega
    have hconf := (List.all_eq_true.mp checked_zero_shapes)
      (wordPrefix (columnSum d L) 5) hcurrent
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨_hW,_hw,hmem⟩ :=
      same_predecessor_mem n t ht e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.1)
      (wordPrefix (columnSum d L) 5) hcurrent
    have hfalse : false = true :=
      (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
    cases hfalse

private theorem one_time_le
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ levelOne) :
    t ≤ 1 := by
  by_cases hz : t = 0
  · omega
  · have ht : 1 ≤ t := by omega
    have hconf := (List.all_eq_true.mp checked_one_shapes)
      (wordPrefix (columnSum d L) 5) hcurrent
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨hW,_hw,hmem⟩ :=
      same_predecessor_mem n t ht e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.2.1)
      (wordPrefix (columnSum d L) 5) hcurrent
    have hk := (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
    rcases Bool.or_eq_true_iff.mp hk with hnew | hold
    · have hp : wordPrefix (columnSum e W) 5 ∈ levelZero := of_decide_eq_true hnew
      have htime := zero_time_le n (t-1) hn e W he (by omega) hp
      omega
    · have htime := known_time_le n (t-1) 0 hn e W he (by omega) hold
      omega

private theorem two_time_le
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ levelTwo) :
    t ≤ 2 := by
  by_cases hz : t = 0
  · omega
  · have ht : 1 ≤ t := by omega
    have hconf := (List.all_eq_true.mp checked_two_shapes)
      (wordPrefix (columnSum d L) 5) hcurrent
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨hW,_hw,hmem⟩ :=
      same_predecessor_mem n t ht e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.2.2.1)
      (wordPrefix (columnSum d L) 5) hcurrent
    have hk := (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
    rcases Bool.or_eq_true_iff.mp hk with hnew | hold
    · have hp : wordPrefix (columnSum e W) 5 ∈ lowerOne := of_decide_eq_true hnew
      simp only [lowerOne,List.mem_append] at hp
      rcases hp with h0 | h1
      · have htime := zero_time_le n (t-1) hn e W he (by omega) h0
        omega
      · have htime := one_time_le n (t-1) hn e W he (by omega) h1
        omega
    · have htime := known_time_le n (t-1) 1 hn e W he (by omega) hold
      omega

private theorem three_time_le
    (n t : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 ∈ levelThree) :
    t ≤ 3 := by
  by_cases hz : t = 0
  · omega
  · have ht : 1 ≤ t := by omega
    have hconf := (List.all_eq_true.mp checked_three_shapes)
      (wordPrefix (columnSum d L) 5) hcurrent
    obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
    obtain ⟨hW,_hw,hmem⟩ :=
      same_predecessor_mem n t ht e d W L he hd hL hconf
    have hrow := (List.all_eq_true.mp checked_rows.2.2.2)
      (wordPrefix (columnSum d L) 5) hcurrent
    have hk := (List.all_eq_true.mp hrow) (wordPrefix (columnSum e W) 5) hmem
    rcases Bool.or_eq_true_iff.mp hk with hnew | hold
    · have hp : wordPrefix (columnSum e W) 5 ∈ lowerTwo := of_decide_eq_true hnew
      simp only [lowerTwo,List.mem_append] at hp
      rcases hp with h0 | h1 | h2
      · have htime := zero_time_le n (t-1) hn e W he (by omega) h0
        omega
      · have htime := one_time_le n (t-1) hn e W he (by omega) h1
        omega
      · have htime := two_time_le n (t-1) hn e W he (by omega) h2
        omega
    · have htime := known_time_le n (t-1) 2 hn e W he (by omega) hold
      omega

theorem numeric_after_four_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hchoice := of_decide_eq_true
    ((List.all_eq_true.mp checked_cuts) (wordPrefix (columnSum d L) 5) hcurrent)
  rcases hchoice with htwo | hthree
  · have htime := two_time_le n t hn d L hd hL htwo
    omega
  · have htime := three_time_le n t hn d L hd hL hthree
    omega

theorem actual196_no_cut_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hconf := (List.all_eq_true.mp checked_root_shapes)
    (wordPrefix (columnSum d L) 5) hcurrent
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

end P196.Direct196Nongrowth.ElevenLowFifthRankCuts
