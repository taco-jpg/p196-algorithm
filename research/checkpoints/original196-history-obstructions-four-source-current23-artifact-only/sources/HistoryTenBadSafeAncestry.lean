import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02

/-!
Exact safe-history boundary for the fixed width17 singleton-Bad target.
Each predecessor cover is checked separately through the unchanged complete
original inverse, including both overflow ports and every terminal center.
No literal196 membership is asserted in this module.
-/
namespace P196.OriginalCountObserver.HistoryTenBadSafeAncestry

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def target : Word := ⟨[4, 4, 4, 4, 4, 4, 4, 4], some 0⟩

/-- Every predecessor is the SAME original word used by the next edge.
The terminal word itself may be Bad. -/
def SafePredecessors : Nat → Word → Prop
  | 0, _ => True
  | n + 1, w =>
      ∃ p : Word, ModElevenReady p ∧
        ¬ BadWord (width p) (columns p) ∧
        stepWord p = w ∧ SafePredecessors n p

private theorem finiteBad_of_bad {w : Word}
    (h : BadWord (width w) (columns w)) : FiniteBad w := by
  rcases h with h | ⟨hh, h⟩
  · exact Or.inl (fun i => h i.val i.isLt)
  · exact Or.inr ⟨hh, fun i => h i.val i.isLt⟩

#check finiteBad_of_bad

private theorem not_bad_of_not_finite {w : Word}
    (h : ¬ FiniteBad w) : ¬ BadWord (width w) (columns w) :=
  fun hb => h (finiteBad_of_bad hb)

#check not_bad_of_not_finite

private theorem exclude_from_parent_cover
    (n : Nat) (w : Word) (ps : List Word)
    (hcover : (predecessors w).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ps)) = true)
    (hchildren : ∀ p, p ∈ ps → ¬ SafePredecessors n p) :
    ¬ SafePredecessors (n + 1) w := by
  rintro ⟨p, hp, hsafe, he, hh⟩
  have hm : p ∈ predecessors w :=
    ready_predecessor_mem p w hp.1 he
  have hc : V p % 11 = 0 → FiniteBad p ∨ p ∈ ps :=
    of_decide_eq_true (List.all_eq_true.mp hcover p hm)
  rcases hc hp.2 with hb | hmem
  · exact hsafe (finiteBad_sound hb)
  · exact hchildren p hmem hh

#check exclude_from_parent_cover

private def word_000 : Word := ⟨[13, 0, 4, 0, 4, 0, 4, 0], none⟩

private def word_001 : Word := ⟨[3, 5, 0, 15, 0, 5, 3, 0], none⟩

private def word_002 : Word := ⟨[6, 10, 1, 10, 1, 10, 6, 0], none⟩

private def word_003 : Word := ⟨[13, 0, 4, 0, 4, 0, 13, 0], none⟩

private def word_004 : Word := ⟨[13, 0, 4, 0, 4, 0, 13, 9], none⟩

private def word_005 : Word := ⟨[6, 10, 1, 10, 6, 0, 2, 0], none⟩

private def word_006 : Word := ⟨[13, 0, 4, 0, 13, 0, 4, 0], none⟩

private def word_007 : Word := ⟨[13, 0, 4, 0, 13, 0, 13, 0], none⟩

private def word_008 : Word := ⟨[6, 10, 1, 10, 6, 0, 6, 14], none⟩

private def word_009 : Word := ⟨[13, 0, 4, 0, 13, 0, 13, 9], none⟩

private def word_010 : Word := ⟨[1, 12, 9, 17, 0, 16, 3, 7], none⟩

private def word_011 : Word := ⟨[3, 5, 0, 15, 2, 12, 7, 14], none⟩

private def word_012 : Word := ⟨[6, 10, 1, 10, 6, 4, 16, 9], none⟩

private def word_013 : Word := ⟨[13, 0, 4, 0, 13, 9, 13, 0], none⟩

private def word_014 : Word := ⟨[13, 0, 4, 0, 13, 9, 13, 9], none⟩

private def word_015 : Word := ⟨[6, 10, 6, 0, 2, 0, 2, 0], none⟩

private def word_016 : Word := ⟨[13, 0, 13, 0, 4, 0, 4, 0], none⟩

private def word_017 : Word := ⟨[13, 0, 13, 0, 4, 0, 13, 0], none⟩

private def word_018 : Word := ⟨[6, 10, 6, 0, 2, 0, 6, 14], none⟩

private def word_019 : Word := ⟨[13, 0, 13, 0, 4, 0, 13, 9], none⟩

private def word_020 : Word := ⟨[13, 0, 13, 0, 13, 0, 4, 0], none⟩

private def word_021 : Word := ⟨[6, 10, 6, 0, 6, 10, 6, 0], none⟩

private def word_022 : Word := ⟨[13, 0, 13, 0, 13, 0, 13, 0], none⟩

private def word_023 : Word := ⟨[13, 0, 13, 0, 13, 0, 13, 9], none⟩

private def word_024 : Word := ⟨[3, 5, 3, 0, 3, 4, 18, 4], none⟩

private def word_025 : Word := ⟨[6, 10, 6, 0, 6, 9, 16, 9], none⟩

private def word_026 : Word := ⟨[13, 0, 13, 0, 13, 9, 13, 0], none⟩

private def word_027 : Word := ⟨[6, 10, 6, 0, 6, 14, 16, 4], none⟩

private def word_028 : Word := ⟨[13, 0, 13, 0, 13, 9, 13, 9], none⟩

private def word_029 : Word := ⟨[6, 10, 6, 4, 16, 9, 11, 9], none⟩

private def word_030 : Word := ⟨[13, 0, 13, 9, 13, 0, 4, 0], none⟩

private def word_031 : Word := ⟨[13, 0, 13, 9, 13, 0, 13, 0], none⟩

private def word_032 : Word := ⟨[6, 10, 6, 4, 16, 9, 16, 4], none⟩

private def word_033 : Word := ⟨[13, 0, 13, 9, 13, 0, 13, 9], none⟩

private def word_034 : Word := ⟨[6, 10, 6, 4, 16, 14, 6, 0], none⟩

private def word_035 : Word := ⟨[13, 0, 13, 9, 13, 9, 13, 0], none⟩

private def word_036 : Word := ⟨[13, 0, 13, 9, 13, 9, 13, 9], none⟩

private def word_037 : Word := ⟨[3, 4, 18, 4, 5, 14, 15, 4], none⟩

private def word_038 : Word := ⟨[6, 9, 16, 9, 11, 9, 11, 9], none⟩

private def word_039 : Word := ⟨[13, 9, 13, 0, 4, 0, 4, 0], none⟩

private def word_040 : Word := ⟨[13, 9, 13, 0, 4, 0, 13, 0], none⟩

private def word_041 : Word := ⟨[1, 12, 8, 12, 2, 7, 8, 15], none⟩

private def word_042 : Word := ⟨[3, 4, 18, 4, 5, 14, 17, 11], none⟩

private def word_043 : Word := ⟨[6, 9, 16, 9, 11, 9, 16, 4], none⟩

private def word_044 : Word := ⟨[13, 9, 13, 0, 4, 0, 13, 9], none⟩

private def word_045 : Word := ⟨[13, 9, 13, 0, 13, 0, 4, 0], none⟩

private def word_046 : Word := ⟨[13, 9, 13, 0, 13, 0, 13, 0], none⟩

private def word_047 : Word := ⟨[13, 9, 13, 0, 13, 0, 13, 9], none⟩

private def word_048 : Word := ⟨[1, 12, 8, 14, 13, 6, 16, 4], none⟩

private def word_049 : Word := ⟨[3, 4, 18, 9, 7, 14, 12, 9], none⟩

private def word_050 : Word := ⟨[6, 9, 16, 9, 16, 9, 6, 0], none⟩

private def word_051 : Word := ⟨[13, 9, 13, 0, 13, 9, 13, 0], none⟩

private def word_052 : Word := ⟨[3, 4, 18, 4, 8, 2, 3, 7], none⟩

private def word_053 : Word := ⟨[6, 9, 16, 9, 16, 4, 6, 14], none⟩

private def word_054 : Word := ⟨[13, 9, 13, 0, 13, 9, 13, 9], none⟩

private def word_055 : Word := ⟨[6, 9, 16, 14, 6, 0, 2, 0], none⟩

private def word_056 : Word := ⟨[6, 14, 16, 9, 6, 0, 2, 0], none⟩

private def word_057 : Word := ⟨[13, 9, 13, 9, 13, 0, 4, 0], none⟩

private def word_058 : Word := ⟨[6, 14, 16, 4, 6, 10, 6, 0], none⟩

private def word_059 : Word := ⟨[13, 9, 13, 9, 13, 0, 13, 0], none⟩

private def word_060 : Word := ⟨[6, 9, 16, 14, 6, 0, 6, 14], none⟩

private def word_061 : Word := ⟨[6, 14, 16, 9, 6, 0, 6, 14], none⟩

private def word_062 : Word := ⟨[13, 9, 13, 9, 13, 0, 13, 9], none⟩

private def word_063 : Word := ⟨[3, 4, 18, 6, 13, 1, 18, 4], none⟩

private def word_064 : Word := ⟨[6, 9, 16, 14, 6, 4, 16, 9], none⟩

private def word_065 : Word := ⟨[3, 7, 8, 2, 3, 4, 18, 4], none⟩

private def word_066 : Word := ⟨[6, 14, 16, 4, 6, 9, 16, 9], none⟩

private def word_067 : Word := ⟨[1, 13, 13, 11, 16, 0, 9, 2], none⟩

private def word_068 : Word := ⟨[3, 7, 8, 4, 13, 1, 18, 4], none⟩

private def word_069 : Word := ⟨[6, 14, 16, 9, 6, 4, 16, 9], none⟩

private def word_070 : Word := ⟨[13, 9, 13, 9, 13, 9, 13, 0], none⟩

private def word_071 : Word := ⟨[6, 14, 16, 4, 6, 14, 16, 4], none⟩

private def word_072 : Word := ⟨[13, 9, 13, 9, 13, 9, 13, 9], none⟩

private def word_073 : Word := ⟨[4, 4, 4, 4, 4, 4, 4, 4], some 0⟩

private theorem cover_000 :
    (predecessors word_000).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_000

private theorem excluded_000 : ¬ SafePredecessors 4 word_000 := by
  apply exclude_from_parent_cover 3 word_000 ([] : List Word) cover_000
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_000

private theorem cover_001 :
    (predecessors word_001).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_001

private theorem excluded_001 : ¬ SafePredecessors 2 word_001 := by
  apply exclude_from_parent_cover 1 word_001 ([] : List Word) cover_001
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_001

private theorem cover_002 :
    (predecessors word_002).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_001] : List Word))) = true := by
  decide +kernel

#check cover_002

private theorem excluded_002 : ¬ SafePredecessors 3 word_002 := by
  apply exclude_from_parent_cover 2 word_002 ([word_001] : List Word) cover_002
  intro p hp
  have he : p = word_001 := List.mem_singleton.mp hp
  subst p
  exact excluded_001

#check excluded_002

private theorem cover_003 :
    (predecessors word_003).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_002] : List Word))) = true := by
  decide +kernel

#check cover_003

private theorem excluded_003 : ¬ SafePredecessors 4 word_003 := by
  apply exclude_from_parent_cover 3 word_003 ([word_002] : List Word) cover_003
  intro p hp
  have he : p = word_002 := List.mem_singleton.mp hp
  subst p
  exact excluded_002

#check excluded_003

private theorem cover_004 :
    (predecessors word_004).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_004

private theorem excluded_004 : ¬ SafePredecessors 4 word_004 := by
  apply exclude_from_parent_cover 3 word_004 ([] : List Word) cover_004
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_004

private theorem cover_005 :
    (predecessors word_005).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_005

private theorem excluded_005 : ¬ SafePredecessors 3 word_005 := by
  apply exclude_from_parent_cover 2 word_005 ([] : List Word) cover_005
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_005

private theorem cover_006 :
    (predecessors word_006).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_005] : List Word))) = true := by
  decide +kernel

#check cover_006

private theorem excluded_006 : ¬ SafePredecessors 4 word_006 := by
  apply exclude_from_parent_cover 3 word_006 ([word_005] : List Word) cover_006
  intro p hp
  have he : p = word_005 := List.mem_singleton.mp hp
  subst p
  exact excluded_005

#check excluded_006

private theorem cover_007 :
    (predecessors word_007).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_007

private theorem excluded_007 : ¬ SafePredecessors 4 word_007 := by
  apply exclude_from_parent_cover 3 word_007 ([] : List Word) cover_007
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_007

private theorem cover_008 :
    (predecessors word_008).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_008

private theorem excluded_008 : ¬ SafePredecessors 3 word_008 := by
  apply exclude_from_parent_cover 2 word_008 ([] : List Word) cover_008
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_008

private theorem cover_009 :
    (predecessors word_009).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_008] : List Word))) = true := by
  decide +kernel

#check cover_009

private theorem excluded_009 : ¬ SafePredecessors 4 word_009 := by
  apply exclude_from_parent_cover 3 word_009 ([word_008] : List Word) cover_009
  intro p hp
  have he : p = word_008 := List.mem_singleton.mp hp
  subst p
  exact excluded_008

#check excluded_009

private theorem cover_010 :
    (predecessors word_010).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_010

private theorem excluded_010 : ¬ SafePredecessors 1 word_010 := by
  apply exclude_from_parent_cover 0 word_010 ([] : List Word) cover_010
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_010

private theorem cover_011 :
    (predecessors word_011).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_010] : List Word))) = true := by
  decide +kernel

#check cover_011

private theorem excluded_011 : ¬ SafePredecessors 2 word_011 := by
  apply exclude_from_parent_cover 1 word_011 ([word_010] : List Word) cover_011
  intro p hp
  have he : p = word_010 := List.mem_singleton.mp hp
  subst p
  exact excluded_010

#check excluded_011

private theorem cover_012 :
    (predecessors word_012).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_011] : List Word))) = true := by
  decide +kernel

#check cover_012

private theorem excluded_012 : ¬ SafePredecessors 3 word_012 := by
  apply exclude_from_parent_cover 2 word_012 ([word_011] : List Word) cover_012
  intro p hp
  have he : p = word_011 := List.mem_singleton.mp hp
  subst p
  exact excluded_011

#check excluded_012

private theorem cover_013 :
    (predecessors word_013).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_012] : List Word))) = true := by
  decide +kernel

#check cover_013

private theorem excluded_013 : ¬ SafePredecessors 4 word_013 := by
  apply exclude_from_parent_cover 3 word_013 ([word_012] : List Word) cover_013
  intro p hp
  have he : p = word_012 := List.mem_singleton.mp hp
  subst p
  exact excluded_012

#check excluded_013

private theorem cover_014 :
    (predecessors word_014).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_014

private theorem excluded_014 : ¬ SafePredecessors 4 word_014 := by
  apply exclude_from_parent_cover 3 word_014 ([] : List Word) cover_014
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_014

private theorem cover_015 :
    (predecessors word_015).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_015

private theorem excluded_015 : ¬ SafePredecessors 3 word_015 := by
  apply exclude_from_parent_cover 2 word_015 ([] : List Word) cover_015
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_015

private theorem cover_016 :
    (predecessors word_016).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_015] : List Word))) = true := by
  decide +kernel

#check cover_016

private theorem excluded_016 : ¬ SafePredecessors 4 word_016 := by
  apply exclude_from_parent_cover 3 word_016 ([word_015] : List Word) cover_016
  intro p hp
  have he : p = word_015 := List.mem_singleton.mp hp
  subst p
  exact excluded_015

#check excluded_016

private theorem cover_017 :
    (predecessors word_017).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_017

private theorem excluded_017 : ¬ SafePredecessors 4 word_017 := by
  apply exclude_from_parent_cover 3 word_017 ([] : List Word) cover_017
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_017

private theorem cover_018 :
    (predecessors word_018).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_018

private theorem excluded_018 : ¬ SafePredecessors 3 word_018 := by
  apply exclude_from_parent_cover 2 word_018 ([] : List Word) cover_018
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_018

private theorem cover_019 :
    (predecessors word_019).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_018] : List Word))) = true := by
  decide +kernel

#check cover_019

private theorem excluded_019 : ¬ SafePredecessors 4 word_019 := by
  apply exclude_from_parent_cover 3 word_019 ([word_018] : List Word) cover_019
  intro p hp
  have he : p = word_018 := List.mem_singleton.mp hp
  subst p
  exact excluded_018

#check excluded_019

private theorem cover_020 :
    (predecessors word_020).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_020

private theorem excluded_020 : ¬ SafePredecessors 4 word_020 := by
  apply exclude_from_parent_cover 3 word_020 ([] : List Word) cover_020
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_020

private theorem cover_021 :
    (predecessors word_021).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_021

private theorem excluded_021 : ¬ SafePredecessors 3 word_021 := by
  apply exclude_from_parent_cover 2 word_021 ([] : List Word) cover_021
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_021

private theorem cover_022 :
    (predecessors word_022).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_021] : List Word))) = true := by
  decide +kernel

#check cover_022

private theorem excluded_022 : ¬ SafePredecessors 4 word_022 := by
  apply exclude_from_parent_cover 3 word_022 ([word_021] : List Word) cover_022
  intro p hp
  have he : p = word_021 := List.mem_singleton.mp hp
  subst p
  exact excluded_021

#check excluded_022

private theorem cover_023 :
    (predecessors word_023).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_023

private theorem excluded_023 : ¬ SafePredecessors 4 word_023 := by
  apply exclude_from_parent_cover 3 word_023 ([] : List Word) cover_023
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_023

private theorem cover_024 :
    (predecessors word_024).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_024

private theorem excluded_024 : ¬ SafePredecessors 2 word_024 := by
  apply exclude_from_parent_cover 1 word_024 ([] : List Word) cover_024
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_024

private theorem cover_025 :
    (predecessors word_025).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_024] : List Word))) = true := by
  decide +kernel

#check cover_025

private theorem excluded_025 : ¬ SafePredecessors 3 word_025 := by
  apply exclude_from_parent_cover 2 word_025 ([word_024] : List Word) cover_025
  intro p hp
  have he : p = word_024 := List.mem_singleton.mp hp
  subst p
  exact excluded_024

#check excluded_025

private theorem cover_026 :
    (predecessors word_026).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_025] : List Word))) = true := by
  decide +kernel

#check cover_026

private theorem excluded_026 : ¬ SafePredecessors 4 word_026 := by
  apply exclude_from_parent_cover 3 word_026 ([word_025] : List Word) cover_026
  intro p hp
  have he : p = word_025 := List.mem_singleton.mp hp
  subst p
  exact excluded_025

#check excluded_026

private theorem cover_027 :
    (predecessors word_027).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_027

private theorem excluded_027 : ¬ SafePredecessors 3 word_027 := by
  apply exclude_from_parent_cover 2 word_027 ([] : List Word) cover_027
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_027

private theorem cover_028 :
    (predecessors word_028).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_027] : List Word))) = true := by
  decide +kernel

#check cover_028

private theorem excluded_028 : ¬ SafePredecessors 4 word_028 := by
  apply exclude_from_parent_cover 3 word_028 ([word_027] : List Word) cover_028
  intro p hp
  have he : p = word_027 := List.mem_singleton.mp hp
  subst p
  exact excluded_027

#check excluded_028

private theorem cover_029 :
    (predecessors word_029).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_029

private theorem excluded_029 : ¬ SafePredecessors 3 word_029 := by
  apply exclude_from_parent_cover 2 word_029 ([] : List Word) cover_029
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_029

private theorem cover_030 :
    (predecessors word_030).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_029] : List Word))) = true := by
  decide +kernel

#check cover_030

private theorem excluded_030 : ¬ SafePredecessors 4 word_030 := by
  apply exclude_from_parent_cover 3 word_030 ([word_029] : List Word) cover_030
  intro p hp
  have he : p = word_029 := List.mem_singleton.mp hp
  subst p
  exact excluded_029

#check excluded_030

private theorem cover_031 :
    (predecessors word_031).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_031

private theorem excluded_031 : ¬ SafePredecessors 4 word_031 := by
  apply exclude_from_parent_cover 3 word_031 ([] : List Word) cover_031
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_031

private theorem cover_032 :
    (predecessors word_032).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_032

private theorem excluded_032 : ¬ SafePredecessors 3 word_032 := by
  apply exclude_from_parent_cover 2 word_032 ([] : List Word) cover_032
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_032

private theorem cover_033 :
    (predecessors word_033).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_032] : List Word))) = true := by
  decide +kernel

#check cover_033

private theorem excluded_033 : ¬ SafePredecessors 4 word_033 := by
  apply exclude_from_parent_cover 3 word_033 ([word_032] : List Word) cover_033
  intro p hp
  have he : p = word_032 := List.mem_singleton.mp hp
  subst p
  exact excluded_032

#check excluded_033

private theorem cover_034 :
    (predecessors word_034).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_034

private theorem excluded_034 : ¬ SafePredecessors 3 word_034 := by
  apply exclude_from_parent_cover 2 word_034 ([] : List Word) cover_034
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_034

private theorem cover_035 :
    (predecessors word_035).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_034] : List Word))) = true := by
  decide +kernel

#check cover_035

private theorem excluded_035 : ¬ SafePredecessors 4 word_035 := by
  apply exclude_from_parent_cover 3 word_035 ([word_034] : List Word) cover_035
  intro p hp
  have he : p = word_034 := List.mem_singleton.mp hp
  subst p
  exact excluded_034

#check excluded_035

private theorem cover_036 :
    (predecessors word_036).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_036

private theorem excluded_036 : ¬ SafePredecessors 4 word_036 := by
  apply exclude_from_parent_cover 3 word_036 ([] : List Word) cover_036
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_036

private theorem cover_037 :
    (predecessors word_037).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_037

private theorem excluded_037 : ¬ SafePredecessors 2 word_037 := by
  apply exclude_from_parent_cover 1 word_037 ([] : List Word) cover_037
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_037

private theorem cover_038 :
    (predecessors word_038).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_037] : List Word))) = true := by
  decide +kernel

#check cover_038

private theorem excluded_038 : ¬ SafePredecessors 3 word_038 := by
  apply exclude_from_parent_cover 2 word_038 ([word_037] : List Word) cover_038
  intro p hp
  have he : p = word_037 := List.mem_singleton.mp hp
  subst p
  exact excluded_037

#check excluded_038

private theorem cover_039 :
    (predecessors word_039).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_038] : List Word))) = true := by
  decide +kernel

#check cover_039

private theorem excluded_039 : ¬ SafePredecessors 4 word_039 := by
  apply exclude_from_parent_cover 3 word_039 ([word_038] : List Word) cover_039
  intro p hp
  have he : p = word_038 := List.mem_singleton.mp hp
  subst p
  exact excluded_038

#check excluded_039

private theorem cover_040 :
    (predecessors word_040).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_040

private theorem excluded_040 : ¬ SafePredecessors 4 word_040 := by
  apply exclude_from_parent_cover 3 word_040 ([] : List Word) cover_040
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_040

private theorem cover_041 :
    (predecessors word_041).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_041

private theorem excluded_041 : ¬ SafePredecessors 1 word_041 := by
  apply exclude_from_parent_cover 0 word_041 ([] : List Word) cover_041
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_041

private theorem cover_042 :
    (predecessors word_042).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_041] : List Word))) = true := by
  decide +kernel

#check cover_042

private theorem excluded_042 : ¬ SafePredecessors 2 word_042 := by
  apply exclude_from_parent_cover 1 word_042 ([word_041] : List Word) cover_042
  intro p hp
  have he : p = word_041 := List.mem_singleton.mp hp
  subst p
  exact excluded_041

#check excluded_042

private theorem cover_043 :
    (predecessors word_043).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_042] : List Word))) = true := by
  decide +kernel

#check cover_043

private theorem excluded_043 : ¬ SafePredecessors 3 word_043 := by
  apply exclude_from_parent_cover 2 word_043 ([word_042] : List Word) cover_043
  intro p hp
  have he : p = word_042 := List.mem_singleton.mp hp
  subst p
  exact excluded_042

#check excluded_043

private theorem cover_044 :
    (predecessors word_044).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_043] : List Word))) = true := by
  decide +kernel

#check cover_044

private theorem excluded_044 : ¬ SafePredecessors 4 word_044 := by
  apply exclude_from_parent_cover 3 word_044 ([word_043] : List Word) cover_044
  intro p hp
  have he : p = word_043 := List.mem_singleton.mp hp
  subst p
  exact excluded_043

#check excluded_044

private theorem cover_045 :
    (predecessors word_045).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_045

private theorem excluded_045 : ¬ SafePredecessors 4 word_045 := by
  apply exclude_from_parent_cover 3 word_045 ([] : List Word) cover_045
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_045

private theorem cover_046 :
    (predecessors word_046).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_046

private theorem excluded_046 : ¬ SafePredecessors 4 word_046 := by
  apply exclude_from_parent_cover 3 word_046 ([] : List Word) cover_046
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_046

private theorem cover_047 :
    (predecessors word_047).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_047

private theorem excluded_047 : ¬ SafePredecessors 4 word_047 := by
  apply exclude_from_parent_cover 3 word_047 ([] : List Word) cover_047
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_047

private theorem cover_048 :
    (predecessors word_048).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_048

private theorem excluded_048 : ¬ SafePredecessors 1 word_048 := by
  apply exclude_from_parent_cover 0 word_048 ([] : List Word) cover_048
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_048

private theorem cover_049 :
    (predecessors word_049).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_048] : List Word))) = true := by
  decide +kernel

#check cover_049

private theorem excluded_049 : ¬ SafePredecessors 2 word_049 := by
  apply exclude_from_parent_cover 1 word_049 ([word_048] : List Word) cover_049
  intro p hp
  have he : p = word_048 := List.mem_singleton.mp hp
  subst p
  exact excluded_048

#check excluded_049

private theorem cover_050 :
    (predecessors word_050).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_049] : List Word))) = true := by
  decide +kernel

#check cover_050

private theorem excluded_050 : ¬ SafePredecessors 3 word_050 := by
  apply exclude_from_parent_cover 2 word_050 ([word_049] : List Word) cover_050
  intro p hp
  have he : p = word_049 := List.mem_singleton.mp hp
  subst p
  exact excluded_049

#check excluded_050

private theorem cover_051 :
    (predecessors word_051).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_050] : List Word))) = true := by
  decide +kernel

#check cover_051

private theorem excluded_051 : ¬ SafePredecessors 4 word_051 := by
  apply exclude_from_parent_cover 3 word_051 ([word_050] : List Word) cover_051
  intro p hp
  have he : p = word_050 := List.mem_singleton.mp hp
  subst p
  exact excluded_050

#check excluded_051

private theorem cover_052 :
    (predecessors word_052).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_052

private theorem excluded_052 : ¬ SafePredecessors 2 word_052 := by
  apply exclude_from_parent_cover 1 word_052 ([] : List Word) cover_052
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_052

private theorem cover_053 :
    (predecessors word_053).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_052] : List Word))) = true := by
  decide +kernel

#check cover_053

private theorem excluded_053 : ¬ SafePredecessors 3 word_053 := by
  apply exclude_from_parent_cover 2 word_053 ([word_052] : List Word) cover_053
  intro p hp
  have he : p = word_052 := List.mem_singleton.mp hp
  subst p
  exact excluded_052

#check excluded_053

private theorem cover_054 :
    (predecessors word_054).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_053] : List Word))) = true := by
  decide +kernel

#check cover_054

private theorem excluded_054 : ¬ SafePredecessors 4 word_054 := by
  apply exclude_from_parent_cover 3 word_054 ([word_053] : List Word) cover_054
  intro p hp
  have he : p = word_053 := List.mem_singleton.mp hp
  subst p
  exact excluded_053

#check excluded_054

private theorem cover_055 :
    (predecessors word_055).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_055

private theorem excluded_055 : ¬ SafePredecessors 3 word_055 := by
  apply exclude_from_parent_cover 2 word_055 ([] : List Word) cover_055
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_055

private theorem cover_056 :
    (predecessors word_056).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_056

private theorem excluded_056 : ¬ SafePredecessors 3 word_056 := by
  apply exclude_from_parent_cover 2 word_056 ([] : List Word) cover_056
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_056

private theorem cover_057 :
    (predecessors word_057).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_055, word_056] : List Word))) = true := by
  decide +kernel

#check cover_057

private theorem excluded_057 : ¬ SafePredecessors 4 word_057 := by
  apply exclude_from_parent_cover 3 word_057 ([word_055, word_056] : List Word) cover_057
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact excluded_055
  · exact excluded_056

#check excluded_057

private theorem cover_058 :
    (predecessors word_058).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_058

private theorem excluded_058 : ¬ SafePredecessors 3 word_058 := by
  apply exclude_from_parent_cover 2 word_058 ([] : List Word) cover_058
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_058

private theorem cover_059 :
    (predecessors word_059).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_058] : List Word))) = true := by
  decide +kernel

#check cover_059

private theorem excluded_059 : ¬ SafePredecessors 4 word_059 := by
  apply exclude_from_parent_cover 3 word_059 ([word_058] : List Word) cover_059
  intro p hp
  have he : p = word_058 := List.mem_singleton.mp hp
  subst p
  exact excluded_058

#check excluded_059

private theorem cover_060 :
    (predecessors word_060).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_060

private theorem excluded_060 : ¬ SafePredecessors 3 word_060 := by
  apply exclude_from_parent_cover 2 word_060 ([] : List Word) cover_060
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_060

private theorem cover_061 :
    (predecessors word_061).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_061

private theorem excluded_061 : ¬ SafePredecessors 3 word_061 := by
  apply exclude_from_parent_cover 2 word_061 ([] : List Word) cover_061
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_061

private theorem cover_062 :
    (predecessors word_062).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_060, word_061] : List Word))) = true := by
  decide +kernel

#check cover_062

private theorem excluded_062 : ¬ SafePredecessors 4 word_062 := by
  apply exclude_from_parent_cover 3 word_062 ([word_060, word_061] : List Word) cover_062
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact excluded_060
  · exact excluded_061

#check excluded_062

private theorem cover_063 :
    (predecessors word_063).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_063

private theorem excluded_063 : ¬ SafePredecessors 2 word_063 := by
  apply exclude_from_parent_cover 1 word_063 ([] : List Word) cover_063
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_063

private theorem cover_064 :
    (predecessors word_064).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_063] : List Word))) = true := by
  decide +kernel

#check cover_064

private theorem excluded_064 : ¬ SafePredecessors 3 word_064 := by
  apply exclude_from_parent_cover 2 word_064 ([word_063] : List Word) cover_064
  intro p hp
  have he : p = word_063 := List.mem_singleton.mp hp
  subst p
  exact excluded_063

#check excluded_064

private theorem cover_065 :
    (predecessors word_065).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_065

private theorem excluded_065 : ¬ SafePredecessors 2 word_065 := by
  apply exclude_from_parent_cover 1 word_065 ([] : List Word) cover_065
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_065

private theorem cover_066 :
    (predecessors word_066).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_065] : List Word))) = true := by
  decide +kernel

#check cover_066

private theorem excluded_066 : ¬ SafePredecessors 3 word_066 := by
  apply exclude_from_parent_cover 2 word_066 ([word_065] : List Word) cover_066
  intro p hp
  have he : p = word_065 := List.mem_singleton.mp hp
  subst p
  exact excluded_065

#check excluded_066

private theorem cover_067 :
    (predecessors word_067).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_067

private theorem excluded_067 : ¬ SafePredecessors 1 word_067 := by
  apply exclude_from_parent_cover 0 word_067 ([] : List Word) cover_067
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_067

private theorem cover_068 :
    (predecessors word_068).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_067] : List Word))) = true := by
  decide +kernel

#check cover_068

private theorem excluded_068 : ¬ SafePredecessors 2 word_068 := by
  apply exclude_from_parent_cover 1 word_068 ([word_067] : List Word) cover_068
  intro p hp
  have he : p = word_067 := List.mem_singleton.mp hp
  subst p
  exact excluded_067

#check excluded_068

private theorem cover_069 :
    (predecessors word_069).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_068] : List Word))) = true := by
  decide +kernel

#check cover_069

private theorem excluded_069 : ¬ SafePredecessors 3 word_069 := by
  apply exclude_from_parent_cover 2 word_069 ([word_068] : List Word) cover_069
  intro p hp
  have he : p = word_068 := List.mem_singleton.mp hp
  subst p
  exact excluded_068

#check excluded_069

private theorem cover_070 :
    (predecessors word_070).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_064, word_066, word_069] : List Word))) = true := by
  decide +kernel

#check cover_070

private theorem excluded_070 : ¬ SafePredecessors 4 word_070 := by
  apply exclude_from_parent_cover 3 word_070 ([word_064, word_066, word_069] : List Word) cover_070
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact excluded_064
  · exact excluded_066
  · exact excluded_069

#check excluded_070

private theorem cover_071 :
    (predecessors word_071).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([] : List Word))) = true := by
  decide +kernel

#check cover_071

private theorem excluded_071 : ¬ SafePredecessors 3 word_071 := by
  apply exclude_from_parent_cover 2 word_071 ([] : List Word) cover_071
  intro p hp
  exact False.elim (List.not_mem_nil hp)

#check excluded_071

private theorem cover_072 :
    (predecessors word_072).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_071] : List Word))) = true := by
  decide +kernel

#check cover_072

private theorem excluded_072 : ¬ SafePredecessors 4 word_072 := by
  apply exclude_from_parent_cover 3 word_072 ([word_071] : List Word) cover_072
  intro p hp
  have he : p = word_071 := List.mem_singleton.mp hp
  subst p
  exact excluded_071

#check excluded_072

private theorem cover_073 :
    (predecessors word_073).all
      (fun p => decide (V p % 11 = 0 → FiniteBad p ∨ p ∈ ([word_000, word_003, word_004, word_006, word_007, word_009, word_013, word_014, word_016, word_017, word_019, word_020, word_022, word_023, word_026, word_028, word_030, word_031, word_033, word_035, word_036, word_039, word_040, word_044, word_045, word_046, word_047, word_051, word_054, word_057, word_059, word_062, word_070, word_072] : List Word))) = true := by
  decide +kernel

#check cover_073

private theorem excluded_073 : ¬ SafePredecessors 5 word_073 := by
  apply exclude_from_parent_cover 4 word_073 ([word_000, word_003, word_004, word_006, word_007, word_009, word_013, word_014, word_016, word_017, word_019, word_020, word_022, word_023, word_026, word_028, word_030, word_031, word_033, word_035, word_036, word_039, word_040, word_044, word_045, word_046, word_047, word_051, word_054, word_057, word_059, word_062, word_070, word_072] : List Word) cover_073
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_000
  · exact excluded_003
  · exact excluded_004
  · exact excluded_006
  · exact excluded_007
  · exact excluded_009
  · exact excluded_013
  · exact excluded_014
  · exact excluded_016
  · exact excluded_017
  · exact excluded_019
  · exact excluded_020
  · exact excluded_022
  · exact excluded_023
  · exact excluded_026
  · exact excluded_028
  · exact excluded_030
  · exact excluded_031
  · exact excluded_033
  · exact excluded_035
  · exact excluded_036
  · exact excluded_039
  · exact excluded_040
  · exact excluded_044
  · exact excluded_045
  · exact excluded_046
  · exact excluded_047
  · exact excluded_051
  · exact excluded_054
  · exact excluded_057
  · exact excluded_059
  · exact excluded_062
  · exact excluded_070
  · exact excluded_072

#check excluded_073

theorem target_ready : Ready target := by
  decide +kernel

#check target_ready

theorem target_bad : BadWord (width target) (columns target) := by
  exact finiteBad_sound (show FiniteBad target from by decide +kernel)

#check target_bad

theorem target_no_safe_five : ¬ SafePredecessors 5 target := by
  exact excluded_073

#check target_no_safe_five

private theorem truncate_safe
    (m n : Nat) (w : Word) (hm : m ≤ n)
    (h : SafePredecessors n w) : SafePredecessors m w := by
  induction m generalizing n w with
  | zero => trivial
  | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
          rcases h with ⟨p, hp, hs, he, hh⟩
          exact ⟨p, hp, hs, he, ih n p (by omega) hh⟩

#check truncate_safe

theorem target_safe_depth_bound (n : Nat)
    (h : SafePredecessors n target) : n ≤ 4 := by
  by_cases hn : n ≤ 4
  · exact hn
  · have h5 : 5 ≤ n := by omega
    exact False.elim (target_no_safe_five (truncate_safe 5 n target h5 h))

#check target_safe_depth_bound

theorem target_no_safe_ten : ¬ SafePredecessors 10 target := by
  intro h
  have hb := target_safe_depth_bound 10 h
  omega

#check target_no_safe_ten

private def sharp_0 : Word := ⟨[1, 12, 9, 17, 0, 16, 3, 7], none⟩

private def sharp_1 : Word := ⟨[3, 5, 0, 15, 2, 12, 7, 14], none⟩

private def sharp_2 : Word := ⟨[6, 10, 1, 10, 6, 4, 16, 9], none⟩

private def sharp_3 : Word := ⟨[13, 0, 4, 0, 13, 9, 13, 0], none⟩

private theorem sharp_edge_0 :
    ModElevenReady sharp_0 ∧ ¬ FiniteBad sharp_0 ∧
      stepWord sharp_0 = sharp_1 := by
  decide +kernel

#check sharp_edge_0

private theorem sharp_edge_1 :
    ModElevenReady sharp_1 ∧ ¬ FiniteBad sharp_1 ∧
      stepWord sharp_1 = sharp_2 := by
  decide +kernel

#check sharp_edge_1

private theorem sharp_edge_2 :
    ModElevenReady sharp_2 ∧ ¬ FiniteBad sharp_2 ∧
      stepWord sharp_2 = sharp_3 := by
  decide +kernel

#check sharp_edge_2

private theorem sharp_edge_3 :
    ModElevenReady sharp_3 ∧ ¬ FiniteBad sharp_3 ∧
      stepWord sharp_3 = target := by
  decide +kernel

#check sharp_edge_3

theorem target_has_safe_four : SafePredecessors 4 target := by
  exact ⟨sharp_3, sharp_edge_3.1,
    not_bad_of_not_finite sharp_edge_3.2.1, sharp_edge_3.2.2,
    sharp_2, sharp_edge_2.1,
    not_bad_of_not_finite sharp_edge_2.2.1, sharp_edge_2.2.2,
    sharp_1, sharp_edge_1.1,
    not_bad_of_not_finite sharp_edge_1.2.1, sharp_edge_1.2.2,
    sharp_0, sharp_edge_0.1,
    not_bad_of_not_finite sharp_edge_0.2.1, sharp_edge_0.2.2,
    True.intro⟩

#check target_has_safe_four

/-- The bound is exact for genuine original mod11-valid histories. -/
theorem target_safe_depth_exact :
    SafePredecessors 4 target ∧
      ∀ n : Nat, SafePredecessors n target → n ≤ 4 :=
  ⟨target_has_safe_four, target_safe_depth_bound⟩

#check target_safe_depth_exact

#print axioms target_ready
#print axioms target_bad
#print axioms target_no_safe_five
#print axioms target_safe_depth_bound
#print axioms target_no_safe_ten
#print axioms target_has_safe_four
#print axioms target_safe_depth_exact

end P196.OriginalCountObserver.HistoryTenBadSafeAncestry
