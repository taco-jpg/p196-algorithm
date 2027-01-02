import P196.OriginalCountObserver.HistoryTenBadSafeAncestry

/-! The first positive zero-padding case of the seed89 candidate.
This word has five SAME safe mod11-valid predecessors, but no sixth
mod11-valid predecessor history. All original overflow/center cases
are retained by the imported complete inverse. No literal196 claim,
full-signature claim, or eventual-width claim is made. -/
namespace P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def paddedWord (k : Nat) : Word :=
  ⟨[8, 8, 1, 3, 2] ++ List.replicate (k + 1) 0, some 0⟩

private def word_000 : Word := ⟨[8, 10, 0, 1, 0, 0, 0], none⟩

private def word_001 : Word := ⟨[17, 0, 1, 2, 0, 0, 0], none⟩

private def word_002 : Word := ⟨[17, 0, 1, 11, 0, 0, 0], none⟩

private def word_003 : Word := ⟨[2, 2, 10, 0, 14, 16, 17], none⟩

private def word_004 : Word := ⟨[4, 5, 0, 2, 9, 14, 16], none⟩

private def word_005 : Word := ⟨[8, 10, 0, 5, 9, 9, 14], none⟩

private def word_006 : Word := ⟨[8, 10, 0, 5, 14, 14, 4], none⟩

private def word_007 : Word := ⟨[17, 0, 1, 11, 9, 9, 9], none⟩

private def word_008 : Word := ⟨[17, 0, 10, 2, 0, 0, 0], none⟩

private def word_009 : Word := ⟨[1, 1, 5, 11, 11, 16, 17], none⟩

private def word_010 : Word := ⟨[2, 2, 11, 3, 4, 14, 16], none⟩

private def word_011 : Word := ⟨[4, 5, 2, 7, 9, 9, 14], none⟩

private def word_012 : Word := ⟨[1, 1, 5, 11, 13, 3, 1], none⟩

private def word_013 : Word := ⟨[2, 2, 11, 3, 7, 7, 2], none⟩

private def word_014 : Word := ⟨[4, 5, 2, 7, 14, 14, 4], none⟩

private def word_015 : Word := ⟨[8, 10, 4, 15, 9, 9, 9], none⟩

private def word_016 : Word := ⟨[17, 0, 10, 11, 0, 0, 0], none⟩

private def word_017 : Word := ⟨[4, 5, 2, 7, 17, 4, 2], none⟩

private def word_018 : Word := ⟨[8, 10, 4, 15, 14, 9, 4], none⟩

private def word_019 : Word := ⟨[17, 0, 10, 11, 9, 9, 9], none⟩

private def word_020 : Word := ⟨[2, 3, 13, 12, 1, 14, 16], none⟩

private def word_021 : Word := ⟨[4, 7, 7, 5, 4, 9, 14], none⟩

private def word_022 : Word := ⟨[8, 14, 14, 10, 9, 9, 9], none⟩

private def word_023 : Word := ⟨[17, 9, 10, 2, 0, 0, 0], none⟩

private def word_024 : Word := ⟨[8, 9, 15, 5, 0, 0, 0], none⟩

private def word_025 : Word := ⟨[17, 9, 10, 11, 0, 0, 0], none⟩

private def word_026 : Word := ⟨[2, 2, 8, 16, 0, 7, 8], none⟩

private def word_027 : Word := ⟨[4, 4, 17, 12, 1, 14, 16], none⟩

private def word_028 : Word := ⟨[8, 9, 15, 5, 4, 9, 14], none⟩

private def word_029 : Word := ⟨[8, 14, 14, 15, 4, 4, 14], none⟩

private def word_030 : Word := ⟨[1, 1, 16, 16, 9, 2, 17], none⟩

private def word_031 : Word := ⟨[2, 3, 13, 13, 9, 6, 15], none⟩

private def word_032 : Word := ⟨[13, 3, 13, 3, 15, 8], some 12⟩

private def word_033 : Word := ⟨[4, 7, 7, 7, 9, 14, 11], none⟩

private def word_034 : Word := ⟨[8, 14, 14, 15, 9, 9, 4], none⟩

private def word_035 : Word := ⟨[17, 9, 10, 11, 9, 9, 9], none⟩

private def word_036 : Word := ⟨[8, 8, 1, 3, 2, 0, 0], some 0⟩

private theorem cover_word_000 :
    (predecessors word_000).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_000 : historyCheck 4 word_000 = false := by
  apply h10_false_from_parent_cover 3 word_000 ([] : List Word) cover_word_000
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_001 :
    (predecessors word_001).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_000] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_001 : historyCheck 5 word_001 = false := by
  apply h10_false_from_parent_cover 4 word_001 ([word_000] : List Word) cover_word_001
  intro p hp
  have he : p = word_000 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_000

private theorem cover_word_002 :
    (predecessors word_002).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_002 : historyCheck 5 word_002 = false := by
  apply h10_false_from_parent_cover 4 word_002 ([] : List Word) cover_word_002
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_003 :
    (predecessors word_003).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_003 : historyCheck 2 word_003 = false := by
  apply h10_false_from_parent_cover 1 word_003 ([] : List Word) cover_word_003
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_004 :
    (predecessors word_004).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_003] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_004 : historyCheck 3 word_004 = false := by
  apply h10_false_from_parent_cover 2 word_004 ([word_003] : List Word) cover_word_004
  intro p hp
  have he : p = word_003 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_003

private theorem cover_word_005 :
    (predecessors word_005).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_004] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_005 : historyCheck 4 word_005 = false := by
  apply h10_false_from_parent_cover 3 word_005 ([word_004] : List Word) cover_word_005
  intro p hp
  have he : p = word_004 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_004

private theorem cover_word_006 :
    (predecessors word_006).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_006 : historyCheck 4 word_006 = false := by
  apply h10_false_from_parent_cover 3 word_006 ([] : List Word) cover_word_006
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_007 :
    (predecessors word_007).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_005, word_006] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_007 : historyCheck 5 word_007 = false := by
  apply h10_false_from_parent_cover 4 word_007 ([word_005, word_006] : List Word) cover_word_007
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact excluded_word_005
  · exact excluded_word_006

private theorem cover_word_008 :
    (predecessors word_008).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_008 : historyCheck 5 word_008 = false := by
  apply h10_false_from_parent_cover 4 word_008 ([] : List Word) cover_word_008
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_009 :
    (predecessors word_009).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_009 : historyCheck 1 word_009 = false := by
  apply h10_false_from_parent_cover 0 word_009 ([] : List Word) cover_word_009
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_010 :
    (predecessors word_010).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_009] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_010 : historyCheck 2 word_010 = false := by
  apply h10_false_from_parent_cover 1 word_010 ([word_009] : List Word) cover_word_010
  intro p hp
  have he : p = word_009 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_009

private theorem cover_word_011 :
    (predecessors word_011).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_010] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_011 : historyCheck 3 word_011 = false := by
  apply h10_false_from_parent_cover 2 word_011 ([word_010] : List Word) cover_word_011
  intro p hp
  have he : p = word_010 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_010

private theorem cover_word_012 :
    (predecessors word_012).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_012 : historyCheck 1 word_012 = false := by
  apply h10_false_from_parent_cover 0 word_012 ([] : List Word) cover_word_012
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_013 :
    (predecessors word_013).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_012] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_013 : historyCheck 2 word_013 = false := by
  apply h10_false_from_parent_cover 1 word_013 ([word_012] : List Word) cover_word_013
  intro p hp
  have he : p = word_012 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_012

private theorem cover_word_014 :
    (predecessors word_014).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_013] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_014 : historyCheck 3 word_014 = false := by
  apply h10_false_from_parent_cover 2 word_014 ([word_013] : List Word) cover_word_014
  intro p hp
  have he : p = word_013 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_013

private theorem cover_word_015 :
    (predecessors word_015).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_011, word_014] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_015 : historyCheck 4 word_015 = false := by
  apply h10_false_from_parent_cover 3 word_015 ([word_011, word_014] : List Word) cover_word_015
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact excluded_word_011
  · exact excluded_word_014

private theorem cover_word_016 :
    (predecessors word_016).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_015] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_016 : historyCheck 5 word_016 = false := by
  apply h10_false_from_parent_cover 4 word_016 ([word_015] : List Word) cover_word_016
  intro p hp
  have he : p = word_015 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_015

private theorem cover_word_017 :
    (predecessors word_017).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_017 : historyCheck 3 word_017 = false := by
  apply h10_false_from_parent_cover 2 word_017 ([] : List Word) cover_word_017
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_018 :
    (predecessors word_018).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_017] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_018 : historyCheck 4 word_018 = false := by
  apply h10_false_from_parent_cover 3 word_018 ([word_017] : List Word) cover_word_018
  intro p hp
  have he : p = word_017 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_017

private theorem cover_word_019 :
    (predecessors word_019).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_018] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_019 : historyCheck 5 word_019 = false := by
  apply h10_false_from_parent_cover 4 word_019 ([word_018] : List Word) cover_word_019
  intro p hp
  have he : p = word_018 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_018

private theorem cover_word_020 :
    (predecessors word_020).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_020 : historyCheck 2 word_020 = false := by
  apply h10_false_from_parent_cover 1 word_020 ([] : List Word) cover_word_020
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_021 :
    (predecessors word_021).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_020] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_021 : historyCheck 3 word_021 = false := by
  apply h10_false_from_parent_cover 2 word_021 ([word_020] : List Word) cover_word_021
  intro p hp
  have he : p = word_020 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_020

private theorem cover_word_022 :
    (predecessors word_022).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_021] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_022 : historyCheck 4 word_022 = false := by
  apply h10_false_from_parent_cover 3 word_022 ([word_021] : List Word) cover_word_022
  intro p hp
  have he : p = word_021 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_021

private theorem cover_word_023 :
    (predecessors word_023).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_022] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_023 : historyCheck 5 word_023 = false := by
  apply h10_false_from_parent_cover 4 word_023 ([word_022] : List Word) cover_word_023
  intro p hp
  have he : p = word_022 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_022

private theorem cover_word_024 :
    (predecessors word_024).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_024 : historyCheck 4 word_024 = false := by
  apply h10_false_from_parent_cover 3 word_024 ([] : List Word) cover_word_024
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_025 :
    (predecessors word_025).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_024] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_025 : historyCheck 5 word_025 = false := by
  apply h10_false_from_parent_cover 4 word_025 ([word_024] : List Word) cover_word_025
  intro p hp
  have he : p = word_024 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_024

private theorem cover_word_026 :
    (predecessors word_026).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_026 : historyCheck 2 word_026 = false := by
  apply h10_false_from_parent_cover 1 word_026 ([] : List Word) cover_word_026
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_027 :
    (predecessors word_027).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_026] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_027 : historyCheck 3 word_027 = false := by
  apply h10_false_from_parent_cover 2 word_027 ([word_026] : List Word) cover_word_027
  intro p hp
  have he : p = word_026 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_026

private theorem cover_word_028 :
    (predecessors word_028).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_027] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_028 : historyCheck 4 word_028 = false := by
  apply h10_false_from_parent_cover 3 word_028 ([word_027] : List Word) cover_word_028
  intro p hp
  have he : p = word_027 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_027

private theorem cover_word_029 :
    (predecessors word_029).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_029 : historyCheck 4 word_029 = false := by
  apply h10_false_from_parent_cover 3 word_029 ([] : List Word) cover_word_029
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_030 :
    (predecessors word_030).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_030 : historyCheck 1 word_030 = false := by
  apply h10_false_from_parent_cover 0 word_030 ([] : List Word) cover_word_030
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_031 :
    (predecessors word_031).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_030] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_031 : historyCheck 2 word_031 = false := by
  apply h10_false_from_parent_cover 1 word_031 ([word_030] : List Word) cover_word_031
  intro p hp
  have he : p = word_030 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_030

private theorem cover_word_032 :
    (predecessors word_032).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_032 : historyCheck 2 word_032 = false := by
  apply h10_false_from_parent_cover 1 word_032 ([] : List Word) cover_word_032
  intro p hp
  exact False.elim (List.not_mem_nil hp)

private theorem cover_word_033 :
    (predecessors word_033).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_031, word_032] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_033 : historyCheck 3 word_033 = false := by
  apply h10_false_from_parent_cover 2 word_033 ([word_031, word_032] : List Word) cover_word_033
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact excluded_word_031
  · exact excluded_word_032

private theorem cover_word_034 :
    (predecessors word_034).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_033] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_034 : historyCheck 4 word_034 = false := by
  apply h10_false_from_parent_cover 3 word_034 ([word_033] : List Word) cover_word_034
  intro p hp
  have he : p = word_033 := List.mem_singleton.mp hp
  subst p
  exact excluded_word_033

private theorem cover_word_035 :
    (predecessors word_035).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_028, word_029, word_034] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_035 : historyCheck 5 word_035 = false := by
  apply h10_false_from_parent_cover 4 word_035 ([word_028, word_029, word_034] : List Word) cover_word_035
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact excluded_word_028
  · exact excluded_word_029
  · exact excluded_word_034

private theorem cover_word_036 :
    (predecessors word_036).all
      (fun p => decide (V p % 11 = 0 → p ∈ ([word_001, word_002, word_007, word_008, word_016, word_019, word_023, word_025, word_035] : List Word))) = true := by
  decide +kernel

private theorem excluded_word_036 : historyCheck 6 word_036 = false := by
  apply h10_false_from_parent_cover 5 word_036 ([word_001, word_002, word_007, word_008, word_016, word_019, word_023, word_025, word_035] : List Word) cover_word_036
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excluded_word_001
  · exact excluded_word_002
  · exact excluded_word_007
  · exact excluded_word_008
  · exact excluded_word_016
  · exact excluded_word_019
  · exact excluded_word_023
  · exact excluded_word_025
  · exact excluded_word_035

private theorem safe_word_016 : ¬ BadWord (width word_016) (columns word_016) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word_016 0 ≤ 9 := by decide
    exact hn (hlow 0 (by decide))
  · have hn : columns word_016 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem safe_word_015 : ¬ BadWord (width word_015) (columns word_015) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word_015 1 ≤ 9 := by decide
    exact hn (hlow 1 (by decide))
  · have hn : columns word_015 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem safe_word_011 : ¬ BadWord (width word_011) (columns word_011) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word_011 6 ≤ 9 := by decide
    exact hn (hlow 6 (by decide))
  · have hn : columns word_011 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem safe_word_010 : ¬ BadWord (width word_010) (columns word_010) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word_010 2 ≤ 9 := by decide
    exact hn (hlow 2 (by decide))
  · have hn : columns word_010 0 ≠ 11 := by decide
    exact hn hspecial.1

private theorem safe_word_009 : ¬ BadWord (width word_009) (columns word_009) := by
  rintro (hlow | hspecial)
  · have hn : ¬ columns word_009 3 ≤ 9 := by decide
    exact hn (hlow 3 (by decide))
  · have hn : columns word_009 0 ≠ 11 := by decide
    exact hn hspecial.1

theorem first_padded_shape_bad :
    ModElevenReady (paddedWord 1) ∧
    (paddedWord 1).pairs.length = 7 ∧
    width (paddedWord 1) = 15 ∧
    BadWord (width (paddedWord 1)) (columns (paddedWord 1)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact finiteBad_sound (by decide : FiniteBad (paddedWord 1))

theorem first_padded_history_five : ModElevenHistory 5 (paddedWord 1) := by
  refine ⟨word_016, by decide, by decide,
    word_015, by decide, by decide,
    word_011, by decide, by decide,
    word_010, by decide, by decide,
    word_009, by decide, by decide, ?_⟩
  change ModElevenReady word_009
  decide

theorem first_padded_safe_five : SafePredecessors 5 (paddedWord 1) := by
  exact ⟨word_016, by decide, safe_word_016, by decide,
    word_015, by decide, safe_word_015, by decide,
    word_011, by decide, safe_word_011, by decide,
    word_010, by decide, safe_word_010, by decide,
    word_009, by decide, safe_word_009, by decide, True.intro⟩

theorem first_padded_no_six : ¬ ModElevenHistory 6 (paddedWord 1) := by
  intro h
  have ht : historyCheck 6 (paddedWord 1) = true :=
    (history_check_exact 6 (paddedWord 1)).mpr h
  have hf : historyCheck 6 (paddedWord 1) = false := excluded_word_036
  have hb : false = true := hf.symm.trans ht
  cases hb

theorem first_padded_no_ten : ¬ ModElevenHistory 10 (paddedWord 1) := by
  rintro ⟨p9, hp9, he9, p8, hp8, he8, p7, hp7, he7, p6, hp6, he6, hh⟩
  have h7 : ModElevenHistory 6 p7 := by
    rw [← he6]
    exact history_forward_closed 6 p6 hh
  have h8 : ModElevenHistory 6 p8 := by
    rw [← he7]
    exact history_forward_closed 6 p7 h7
  have h9 : ModElevenHistory 6 p9 := by
    rw [← he8]
    exact history_forward_closed 6 p8 h8
  apply first_padded_no_six
  rw [← he9]
  exact history_forward_closed 6 p9 h9

#print axioms first_padded_shape_bad
#print axioms first_padded_history_five
#print axioms first_padded_safe_five
#print axioms first_padded_no_six
#print axioms first_padded_no_ten

end P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary
