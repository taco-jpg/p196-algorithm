import P196.Actual196AZeroTagTwoSmallReturnFinite

/-! First-return certificates. The old catalogue forces its sole surviving
case5 leaf9; four genuine older-prefix alternatives then exclude its return.
Columns after the first sixteen are unrestricted. -/

namespace Actual196AZeroTagTwoFirstReturnFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Original
open Actual196AZeroTagTwoFourteenClock
open Actual196AZeroTagTwoSmallReturnFinite

private theorem filtered_certificate_mem (j k i wanted : Nat)
    (s t : List Cell) (next : List (List Cell))
    (hc : FilteredCertificate j k i wanted s next)
    (hn : NextW3 j k i wanted s t) : t∈next := by
  obtain ⟨a,ha,hm⟩ := hn
  exact hc a ha (wanted,t) hm rfl

local instance filteredCertificateDecidable (j k i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (FilteredCertificate j k i wanted s next) :=
  Actual196AZeroTagTwoSmallReturnFinite.filteredCertificateDecidable j k i wanted s next

attribute [local irreducible] FilteredCertificate

private theorem row_1_0_0_step_0 :
    FilteredCertificate 1 0 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 0 1) := by
  decide +kernel

private theorem level_1_0_0_step (s : List Cell)
    (hs : s ∈ level 1 0 0) :
    FilteredCertificate 1 0 1 9 s (level 1 0 1) := by
  change s ∈ [start 1 0] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_0_0_step_0

private theorem row_1_0_1_step_0 :
    FilteredCertificate 1 0 2 9 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 0 2) := by
  decide +kernel

private theorem level_1_0_1_step (s : List Cell)
    (hs : s ∈ level 1 0 1) :
    FilteredCertificate 1 0 2 9 s (level 1 0 2) := by
  change s ∈ [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_0_1_step_0

private theorem level_1_0_2_step (s : List Cell)
    (hs : s ∈ level 1 0 2) :
    FilteredCertificate 1 0 3 9 s (level 1 0 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_1_0_step_0 :
    FilteredCertificate 1 1 1 9 [⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 1 1) := by
  decide +kernel

private theorem level_1_1_0_step (s : List Cell)
    (hs : s ∈ level 1 1 0) :
    FilteredCertificate 1 1 1 9 s (level 1 1 1) := by
  change s ∈ [start 1 1] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_1_0_step_0

private theorem row_1_1_1_step_0 :
    FilteredCertificate 1 1 2 9 [⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 1 2) := by
  decide +kernel

private theorem level_1_1_1_step (s : List Cell)
    (hs : s ∈ level 1 1 1) :
    FilteredCertificate 1 1 2 9 s (level 1 1 2) := by
  change s ∈ [[⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_1_1_step_0

private theorem level_1_1_2_step (s : List Cell)
    (hs : s ∈ level 1 1 2) :
    FilteredCertificate 1 1 3 9 s (level 1 1 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_2_0_step_0 :
    FilteredCertificate 1 2 1 9 [⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 2 1) := by
  decide +kernel

private theorem level_1_2_0_step (s : List Cell)
    (hs : s ∈ level 1 2 0) :
    FilteredCertificate 1 2 1 9 s (level 1 2 1) := by
  change s ∈ [start 1 2] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_2_0_step_0

private theorem row_1_2_1_step_0 :
    FilteredCertificate 1 2 2 9 [⟨0,0,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 2 2) := by
  decide +kernel

private theorem level_1_2_1_step (s : List Cell)
    (hs : s ∈ level 1 2 1) :
    FilteredCertificate 1 2 2 9 s (level 1 2 2) := by
  change s ∈ [[⟨0,0,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_2_1_step_0

private theorem level_1_2_2_step (s : List Cell)
    (hs : s ∈ level 1 2 2) :
    FilteredCertificate 1 2 3 9 s (level 1 2 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_3_0_step_0 :
    FilteredCertificate 1 3 1 9 [⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 3 1) := by
  decide +kernel

private theorem level_1_3_0_step (s : List Cell)
    (hs : s ∈ level 1 3 0) :
    FilteredCertificate 1 3 1 9 s (level 1 3 1) := by
  change s ∈ [start 1 3] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_3_0_step_0

private theorem row_1_3_1_step_0 :
    FilteredCertificate 1 3 2 9 [⟨9,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 3 2) := by
  decide +kernel

private theorem level_1_3_1_step (s : List Cell)
    (hs : s ∈ level 1 3 1) :
    FilteredCertificate 1 3 2 9 s (level 1 3 2) := by
  change s ∈ [[⟨9,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_3_1_step_0

private theorem level_1_3_2_step (s : List Cell)
    (hs : s ∈ level 1 3 2) :
    FilteredCertificate 1 3 3 9 s (level 1 3 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_4_0_step_0 :
    FilteredCertificate 1 4 1 9 [⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 4 1) := by
  decide +kernel

private theorem level_1_4_0_step (s : List Cell)
    (hs : s ∈ level 1 4 0) :
    FilteredCertificate 1 4 1 9 s (level 1 4 1) := by
  change s ∈ [start 1 4] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_4_0_step_0

private theorem row_1_4_1_step_0 :
    FilteredCertificate 1 4 2 9 [⟨5,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 4 2) := by
  decide +kernel

private theorem level_1_4_1_step (s : List Cell)
    (hs : s ∈ level 1 4 1) :
    FilteredCertificate 1 4 2 9 s (level 1 4 2) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_4_1_step_0

private theorem level_1_4_2_step (s : List Cell)
    (hs : s ∈ level 1 4 2) :
    FilteredCertificate 1 4 3 9 s (level 1 4 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_5_0_step_0 :
    FilteredCertificate 1 5 1 9 [⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 5 1) := by
  decide +kernel

private theorem level_1_5_0_step (s : List Cell)
    (hs : s ∈ level 1 5 0) :
    FilteredCertificate 1 5 1 9 s (level 1 5 1) := by
  change s ∈ [start 1 5] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_5_0_step_0

private theorem row_1_5_1_step_0 :
    FilteredCertificate 1 5 2 9 [⟨14,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 5 2) := by
  decide +kernel

private theorem level_1_5_1_step (s : List Cell)
    (hs : s ∈ level 1 5 1) :
    FilteredCertificate 1 5 2 9 s (level 1 5 2) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_5_1_step_0

private theorem level_1_5_2_step (s : List Cell)
    (hs : s ∈ level 1 5 2) :
    FilteredCertificate 1 5 3 9 s (level 1 5 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_6_0_step_0 :
    FilteredCertificate 1 6 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 6 1) := by
  decide +kernel

private theorem level_1_6_0_step (s : List Cell)
    (hs : s ∈ level 1 6 0) :
    FilteredCertificate 1 6 1 9 s (level 1 6 1) := by
  change s ∈ [start 1 6] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_6_0_step_0

private theorem row_1_6_1_step_0 :
    FilteredCertificate 1 6 2 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 6 2) := by
  decide +kernel

private theorem level_1_6_1_step (s : List Cell)
    (hs : s ∈ level 1 6 1) :
    FilteredCertificate 1 6 2 9 s (level 1 6 2) := by
  change s ∈ [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_6_1_step_0

private theorem level_1_6_2_step (s : List Cell)
    (hs : s ∈ level 1 6 2) :
    FilteredCertificate 1 6 3 9 s (level 1 6 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_7_0_step_0 :
    FilteredCertificate 1 7 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 7 1) := by
  decide +kernel

private theorem level_1_7_0_step (s : List Cell)
    (hs : s ∈ level 1 7 0) :
    FilteredCertificate 1 7 1 9 s (level 1 7 1) := by
  change s ∈ [start 1 7] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_7_0_step_0

private theorem row_1_7_1_step_0 :
    FilteredCertificate 1 7 2 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 7 2) := by
  decide +kernel

private theorem level_1_7_1_step (s : List Cell)
    (hs : s ∈ level 1 7 1) :
    FilteredCertificate 1 7 2 9 s (level 1 7 2) := by
  change s ∈ [[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_7_1_step_0

private theorem level_1_7_2_step (s : List Cell)
    (hs : s ∈ level 1 7 2) :
    FilteredCertificate 1 7 3 9 s (level 1 7 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_8_0_step_0 :
    FilteredCertificate 1 8 1 9 [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 8 1) := by
  decide +kernel

private theorem level_1_8_0_step (s : List Cell)
    (hs : s ∈ level 1 8 0) :
    FilteredCertificate 1 8 1 9 s (level 1 8 1) := by
  change s ∈ [start 1 8] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_8_0_step_0

private theorem row_1_8_1_step_0 :
    FilteredCertificate 1 8 2 9 [⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 8 2) := by
  decide +kernel

private theorem level_1_8_1_step (s : List Cell)
    (hs : s ∈ level 1 8 1) :
    FilteredCertificate 1 8 2 9 s (level 1 8 2) := by
  change s ∈ [[⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_8_1_step_0

private theorem level_1_8_2_step (s : List Cell)
    (hs : s ∈ level 1 8 2) :
    FilteredCertificate 1 8 3 9 s (level 1 8 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_9_0_step_0 :
    FilteredCertificate 1 9 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 9 1) := by
  decide +kernel

private theorem level_1_9_0_step (s : List Cell)
    (hs : s ∈ level 1 9 0) :
    FilteredCertificate 1 9 1 9 s (level 1 9 1) := by
  change s ∈ [start 1 9] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_9_0_step_0

private theorem row_1_9_1_step_0 :
    FilteredCertificate 1 9 2 9 [⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 9 2) := by
  decide +kernel

private theorem level_1_9_1_step (s : List Cell)
    (hs : s ∈ level 1 9 1) :
    FilteredCertificate 1 9 2 9 s (level 1 9 2) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_9_1_step_0

private theorem row_1_9_2_step_0 :
    FilteredCertificate 1 9 3 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_1 :
    FilteredCertificate 1 9 3 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_2 :
    FilteredCertificate 1 9 3 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_3 :
    FilteredCertificate 1 9 3 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_4 :
    FilteredCertificate 1 9 3 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_5 :
    FilteredCertificate 1 9 3 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_6 :
    FilteredCertificate 1 9 3 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem row_1_9_2_step_7 :
    FilteredCertificate 1 9 3 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 9 3) := by
  decide +kernel

private theorem level_1_9_2_step (s : List Cell)
    (hs : s ∈ level 1 9 2) :
    FilteredCertificate 1 9 3 9 s (level 1 9 3) := by
  change s ∈ [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_9_2_step_0
  · exact row_1_9_2_step_1
  · exact row_1_9_2_step_2
  · exact row_1_9_2_step_3
  · exact row_1_9_2_step_4
  · exact row_1_9_2_step_5
  · exact row_1_9_2_step_6
  · exact row_1_9_2_step_7

private theorem row_1_10_0_step_0 :
    FilteredCertificate 1 10 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 10 1) := by
  decide +kernel

private theorem level_1_10_0_step (s : List Cell)
    (hs : s ∈ level 1 10 0) :
    FilteredCertificate 1 10 1 9 s (level 1 10 1) := by
  change s ∈ [start 1 10] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_10_0_step_0

private theorem row_1_10_1_step_0 :
    FilteredCertificate 1 10 2 9 [⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 10 2) := by
  decide +kernel

private theorem level_1_10_1_step (s : List Cell)
    (hs : s ∈ level 1 10 1) :
    FilteredCertificate 1 10 2 9 s (level 1 10 2) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_10_1_step_0

private theorem level_1_10_2_step (s : List Cell)
    (hs : s ∈ level 1 10 2) :
    FilteredCertificate 1 10 3 9 s (level 1 10 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_11_0_step_0 :
    FilteredCertificate 1 11 1 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 11 1) := by
  decide +kernel

private theorem level_1_11_0_step (s : List Cell)
    (hs : s ∈ level 1 11 0) :
    FilteredCertificate 1 11 1 9 s (level 1 11 1) := by
  change s ∈ [start 1 11] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_11_0_step_0

private theorem row_1_11_1_step_0 :
    FilteredCertificate 1 11 2 9 [⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 11 2) := by
  decide +kernel

private theorem level_1_11_1_step (s : List Cell)
    (hs : s ∈ level 1 11 1) :
    FilteredCertificate 1 11 2 9 s (level 1 11 2) := by
  change s ∈ [[⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_11_1_step_0

private theorem row_1_11_2_step_0 :
    FilteredCertificate 1 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_1 :
    FilteredCertificate 1 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_2 :
    FilteredCertificate 1 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_3 :
    FilteredCertificate 1 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_4 :
    FilteredCertificate 1 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_5 :
    FilteredCertificate 1 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_6 :
    FilteredCertificate 1 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem row_1_11_2_step_7 :
    FilteredCertificate 1 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 11 3) := by
  decide +kernel

private theorem level_1_11_2_step (s : List Cell)
    (hs : s ∈ level 1 11 2) :
    FilteredCertificate 1 11 3 9 s (level 1 11 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_11_2_step_0
  · exact row_1_11_2_step_1
  · exact row_1_11_2_step_2
  · exact row_1_11_2_step_3
  · exact row_1_11_2_step_4
  · exact row_1_11_2_step_5
  · exact row_1_11_2_step_6
  · exact row_1_11_2_step_7

private theorem row_1_12_0_step_0 :
    FilteredCertificate 1 12 1 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 12 1) := by
  decide +kernel

private theorem level_1_12_0_step (s : List Cell)
    (hs : s ∈ level 1 12 0) :
    FilteredCertificate 1 12 1 9 s (level 1 12 1) := by
  change s ∈ [start 1 12] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_12_0_step_0

private theorem row_1_12_1_step_0 :
    FilteredCertificate 1 12 2 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 12 2) := by
  decide +kernel

private theorem level_1_12_1_step (s : List Cell)
    (hs : s ∈ level 1 12 1) :
    FilteredCertificate 1 12 2 9 s (level 1 12 2) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_12_1_step_0

private theorem row_1_12_2_step_0 :
    FilteredCertificate 1 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_1 :
    FilteredCertificate 1 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_2 :
    FilteredCertificate 1 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_3 :
    FilteredCertificate 1 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_4 :
    FilteredCertificate 1 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_5 :
    FilteredCertificate 1 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_6 :
    FilteredCertificate 1 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem row_1_12_2_step_7 :
    FilteredCertificate 1 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 12 3) := by
  decide +kernel

private theorem level_1_12_2_step (s : List Cell)
    (hs : s ∈ level 1 12 2) :
    FilteredCertificate 1 12 3 9 s (level 1 12 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_12_2_step_0
  · exact row_1_12_2_step_1
  · exact row_1_12_2_step_2
  · exact row_1_12_2_step_3
  · exact row_1_12_2_step_4
  · exact row_1_12_2_step_5
  · exact row_1_12_2_step_6
  · exact row_1_12_2_step_7

private theorem row_5_0_0_step_0 :
    FilteredCertificate 5 0 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 0 1) := by
  decide +kernel

private theorem level_5_0_0_step (s : List Cell)
    (hs : s ∈ level 5 0 0) :
    FilteredCertificate 5 0 1 9 s (level 5 0 1) := by
  change s ∈ [start 5 0] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_0_0_step_0

private theorem row_5_0_1_step_0 :
    FilteredCertificate 5 0 2 9 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 0 2) := by
  decide +kernel

private theorem level_5_0_1_step (s : List Cell)
    (hs : s ∈ level 5 0 1) :
    FilteredCertificate 5 0 2 9 s (level 5 0 2) := by
  change s ∈ [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_0_1_step_0

private theorem level_5_0_2_step (s : List Cell)
    (hs : s ∈ level 5 0 2) :
    FilteredCertificate 5 0 3 9 s (level 5 0 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_1_0_step_0 :
    FilteredCertificate 5 1 1 9 [⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 1 1) := by
  decide +kernel

private theorem level_5_1_0_step (s : List Cell)
    (hs : s ∈ level 5 1 0) :
    FilteredCertificate 5 1 1 9 s (level 5 1 1) := by
  change s ∈ [start 5 1] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_1_0_step_0

private theorem row_5_1_1_step_0 :
    FilteredCertificate 5 1 2 9 [⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 1 2) := by
  decide +kernel

private theorem level_5_1_1_step (s : List Cell)
    (hs : s ∈ level 5 1 1) :
    FilteredCertificate 5 1 2 9 s (level 5 1 2) := by
  change s ∈ [[⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_1_1_step_0

private theorem level_5_1_2_step (s : List Cell)
    (hs : s ∈ level 5 1 2) :
    FilteredCertificate 5 1 3 9 s (level 5 1 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_2_0_step_0 :
    FilteredCertificate 5 2 1 9 [⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 2 1) := by
  decide +kernel

private theorem level_5_2_0_step (s : List Cell)
    (hs : s ∈ level 5 2 0) :
    FilteredCertificate 5 2 1 9 s (level 5 2 1) := by
  change s ∈ [start 5 2] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_2_0_step_0

private theorem row_5_2_1_step_0 :
    FilteredCertificate 5 2 2 9 [⟨0,0,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 2 2) := by
  decide +kernel

private theorem level_5_2_1_step (s : List Cell)
    (hs : s ∈ level 5 2 1) :
    FilteredCertificate 5 2 2 9 s (level 5 2 2) := by
  change s ∈ [[⟨0,0,0⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_2_1_step_0

private theorem level_5_2_2_step (s : List Cell)
    (hs : s ∈ level 5 2 2) :
    FilteredCertificate 5 2 3 9 s (level 5 2 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_3_0_step_0 :
    FilteredCertificate 5 3 1 9 [⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 3 1) := by
  decide +kernel

private theorem level_5_3_0_step (s : List Cell)
    (hs : s ∈ level 5 3 0) :
    FilteredCertificate 5 3 1 9 s (level 5 3 1) := by
  change s ∈ [start 5 3] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_3_0_step_0

private theorem row_5_3_1_step_0 :
    FilteredCertificate 5 3 2 9 [⟨9,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 3 2) := by
  decide +kernel

private theorem level_5_3_1_step (s : List Cell)
    (hs : s ∈ level 5 3 1) :
    FilteredCertificate 5 3 2 9 s (level 5 3 2) := by
  change s ∈ [[⟨9,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_3_1_step_0

private theorem level_5_3_2_step (s : List Cell)
    (hs : s ∈ level 5 3 2) :
    FilteredCertificate 5 3 3 9 s (level 5 3 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_4_0_step_0 :
    FilteredCertificate 5 4 1 9 [⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 4 1) := by
  decide +kernel

private theorem level_5_4_0_step (s : List Cell)
    (hs : s ∈ level 5 4 0) :
    FilteredCertificate 5 4 1 9 s (level 5 4 1) := by
  change s ∈ [start 5 4] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_4_0_step_0

private theorem row_5_4_1_step_0 :
    FilteredCertificate 5 4 2 9 [⟨5,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 4 2) := by
  decide +kernel

private theorem level_5_4_1_step (s : List Cell)
    (hs : s ∈ level 5 4 1) :
    FilteredCertificate 5 4 2 9 s (level 5 4 2) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_4_1_step_0

private theorem level_5_4_2_step (s : List Cell)
    (hs : s ∈ level 5 4 2) :
    FilteredCertificate 5 4 3 9 s (level 5 4 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_5_0_step_0 :
    FilteredCertificate 5 5 1 9 [⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 5 1) := by
  decide +kernel

private theorem level_5_5_0_step (s : List Cell)
    (hs : s ∈ level 5 5 0) :
    FilteredCertificate 5 5 1 9 s (level 5 5 1) := by
  change s ∈ [start 5 5] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_5_0_step_0

private theorem row_5_5_1_step_0 :
    FilteredCertificate 5 5 2 9 [⟨14,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 5 2) := by
  decide +kernel

private theorem level_5_5_1_step (s : List Cell)
    (hs : s ∈ level 5 5 1) :
    FilteredCertificate 5 5 2 9 s (level 5 5 2) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_5_1_step_0

private theorem level_5_5_2_step (s : List Cell)
    (hs : s ∈ level 5 5 2) :
    FilteredCertificate 5 5 3 9 s (level 5 5 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_6_0_step_0 :
    FilteredCertificate 5 6 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 6 1) := by
  decide +kernel

private theorem level_5_6_0_step (s : List Cell)
    (hs : s ∈ level 5 6 0) :
    FilteredCertificate 5 6 1 9 s (level 5 6 1) := by
  change s ∈ [start 5 6] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_6_0_step_0

private theorem row_5_6_1_step_0 :
    FilteredCertificate 5 6 2 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 6 2) := by
  decide +kernel

private theorem level_5_6_1_step (s : List Cell)
    (hs : s ∈ level 5 6 1) :
    FilteredCertificate 5 6 2 9 s (level 5 6 2) := by
  change s ∈ [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_6_1_step_0

private theorem level_5_6_2_step (s : List Cell)
    (hs : s ∈ level 5 6 2) :
    FilteredCertificate 5 6 3 9 s (level 5 6 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_7_0_step_0 :
    FilteredCertificate 5 7 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 7 1) := by
  decide +kernel

private theorem level_5_7_0_step (s : List Cell)
    (hs : s ∈ level 5 7 0) :
    FilteredCertificate 5 7 1 9 s (level 5 7 1) := by
  change s ∈ [start 5 7] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_7_0_step_0

private theorem row_5_7_1_step_0 :
    FilteredCertificate 5 7 2 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 7 2) := by
  decide +kernel

private theorem level_5_7_1_step (s : List Cell)
    (hs : s ∈ level 5 7 1) :
    FilteredCertificate 5 7 2 9 s (level 5 7 2) := by
  change s ∈ [[⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_7_1_step_0

private theorem level_5_7_2_step (s : List Cell)
    (hs : s ∈ level 5 7 2) :
    FilteredCertificate 5 7 3 9 s (level 5 7 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_8_0_step_0 :
    FilteredCertificate 5 8 1 9 [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 8 1) := by
  decide +kernel

private theorem level_5_8_0_step (s : List Cell)
    (hs : s ∈ level 5 8 0) :
    FilteredCertificate 5 8 1 9 s (level 5 8 1) := by
  change s ∈ [start 5 8] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_8_0_step_0

private theorem row_5_8_1_step_0 :
    FilteredCertificate 5 8 2 9 [⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 8 2) := by
  decide +kernel

private theorem level_5_8_1_step (s : List Cell)
    (hs : s ∈ level 5 8 1) :
    FilteredCertificate 5 8 2 9 s (level 5 8 2) := by
  change s ∈ [[⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_8_1_step_0

private theorem level_5_8_2_step (s : List Cell)
    (hs : s ∈ level 5 8 2) :
    FilteredCertificate 5 8 3 9 s (level 5 8 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_9_0_step_0 :
    FilteredCertificate 5 9 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 9 1) := by
  decide +kernel

private theorem level_5_9_0_step (s : List Cell)
    (hs : s ∈ level 5 9 0) :
    FilteredCertificate 5 9 1 9 s (level 5 9 1) := by
  change s ∈ [start 5 9] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_9_0_step_0

private theorem row_5_9_1_step_0 :
    FilteredCertificate 5 9 2 9 [⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 9 2) := by
  decide +kernel

private theorem level_5_9_1_step (s : List Cell)
    (hs : s ∈ level 5 9 1) :
    FilteredCertificate 5 9 2 9 s (level 5 9 2) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_9_1_step_0

private theorem row_5_9_2_step_0 :
    FilteredCertificate 5 9 3 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_1 :
    FilteredCertificate 5 9 3 9 [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_2 :
    FilteredCertificate 5 9 3 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_3 :
    FilteredCertificate 5 9 3 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_4 :
    FilteredCertificate 5 9 3 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_5 :
    FilteredCertificate 5 9 3 9 [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_6 :
    FilteredCertificate 5 9 3 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem row_5_9_2_step_7 :
    FilteredCertificate 5 9 3 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 9 3) := by
  decide +kernel

private theorem level_5_9_2_step (s : List Cell)
    (hs : s ∈ level 5 9 2) :
    FilteredCertificate 5 9 3 9 s (level 5 9 3) := by
  change s ∈ [[⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_5_9_2_step_0
  · exact row_5_9_2_step_1
  · exact row_5_9_2_step_2
  · exact row_5_9_2_step_3
  · exact row_5_9_2_step_4
  · exact row_5_9_2_step_5
  · exact row_5_9_2_step_6
  · exact row_5_9_2_step_7

private theorem row_5_10_0_step_0 :
    FilteredCertificate 5 10 1 9 [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 10 1) := by
  decide +kernel

private theorem level_5_10_0_step (s : List Cell)
    (hs : s ∈ level 5 10 0) :
    FilteredCertificate 5 10 1 9 s (level 5 10 1) := by
  change s ∈ [start 5 10] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_10_0_step_0

private theorem row_5_10_1_step_0 :
    FilteredCertificate 5 10 2 9 [⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 10 2) := by
  decide +kernel

private theorem level_5_10_1_step (s : List Cell)
    (hs : s ∈ level 5 10 1) :
    FilteredCertificate 5 10 2 9 s (level 5 10 2) := by
  change s ∈ [[⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_10_1_step_0

private theorem level_5_10_2_step (s : List Cell)
    (hs : s ∈ level 5 10 2) :
    FilteredCertificate 5 10 3 9 s (level 5 10 3) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_11_0_step_0 :
    FilteredCertificate 5 11 1 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 11 1) := by
  decide +kernel

private theorem level_5_11_0_step (s : List Cell)
    (hs : s ∈ level 5 11 0) :
    FilteredCertificate 5 11 1 9 s (level 5 11 1) := by
  change s ∈ [start 5 11] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_11_0_step_0

private theorem row_5_11_1_step_0 :
    FilteredCertificate 5 11 2 9 [⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 11 2) := by
  decide +kernel

private theorem level_5_11_1_step (s : List Cell)
    (hs : s ∈ level 5 11 1) :
    FilteredCertificate 5 11 2 9 s (level 5 11 2) := by
  change s ∈ [[⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_11_1_step_0

private theorem row_5_11_2_step_0 :
    FilteredCertificate 5 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_1 :
    FilteredCertificate 5 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_2 :
    FilteredCertificate 5 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_3 :
    FilteredCertificate 5 11 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_4 :
    FilteredCertificate 5 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_5 :
    FilteredCertificate 5 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_6 :
    FilteredCertificate 5 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem row_5_11_2_step_7 :
    FilteredCertificate 5 11 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 11 3) := by
  decide +kernel

private theorem level_5_11_2_step (s : List Cell)
    (hs : s ∈ level 5 11 2) :
    FilteredCertificate 5 11 3 9 s (level 5 11 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_5_11_2_step_0
  · exact row_5_11_2_step_1
  · exact row_5_11_2_step_2
  · exact row_5_11_2_step_3
  · exact row_5_11_2_step_4
  · exact row_5_11_2_step_5
  · exact row_5_11_2_step_6
  · exact row_5_11_2_step_7

private theorem row_5_12_0_step_0 :
    FilteredCertificate 5 12 1 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 5 12 1) := by
  decide +kernel

private theorem level_5_12_0_step (s : List Cell)
    (hs : s ∈ level 5 12 0) :
    FilteredCertificate 5 12 1 9 s (level 5 12 1) := by
  change s ∈ [start 5 12] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_12_0_step_0

private theorem row_5_12_1_step_0 :
    FilteredCertificate 5 12 2 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 5 12 2) := by
  decide +kernel

private theorem level_5_12_1_step (s : List Cell)
    (hs : s ∈ level 5 12 1) :
    FilteredCertificate 5 12 2 9 s (level 5 12 2) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_5_12_1_step_0

private theorem row_5_12_2_step_0 :
    FilteredCertificate 5 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_1 :
    FilteredCertificate 5 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_2 :
    FilteredCertificate 5 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_3 :
    FilteredCertificate 5 12 3 9 [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_4 :
    FilteredCertificate 5 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_5 :
    FilteredCertificate 5 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_6 :
    FilteredCertificate 5 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem row_5_12_2_step_7 :
    FilteredCertificate 5 12 3 9 [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 5 12 3) := by
  decide +kernel

private theorem level_5_12_2_step (s : List Cell)
    (hs : s ∈ level 5 12 2) :
    FilteredCertificate 5 12 3 9 s (level 5 12 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_5_12_2_step_0
  · exact row_5_12_2_step_1
  · exact row_5_12_2_step_2
  · exact row_5_12_2_step_3
  · exact row_5_12_2_step_4
  · exact row_5_12_2_step_5
  · exact row_5_12_2_step_6
  · exact row_5_12_2_step_7

private theorem step_three (j k n : Nat) (s : List Cell)
    (hj : j=1 ∨ j=5) (hk : k≤12) (hn : n<3)
    (hs : s∈level j k n) :
    FilteredCertificate j k (n+1) 9 s (level j k (n+1)) := by
  rcases hj with rfl | rfl
  · have hkc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_0_0_step s hs
      · exact level_1_0_1_step s hs
      · exact level_1_0_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_1_0_step s hs
      · exact level_1_1_1_step s hs
      · exact level_1_1_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_2_0_step s hs
      · exact level_1_2_1_step s hs
      · exact level_1_2_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_3_0_step s hs
      · exact level_1_3_1_step s hs
      · exact level_1_3_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_4_0_step s hs
      · exact level_1_4_1_step s hs
      · exact level_1_4_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_5_0_step s hs
      · exact level_1_5_1_step s hs
      · exact level_1_5_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_6_0_step s hs
      · exact level_1_6_1_step s hs
      · exact level_1_6_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_7_0_step s hs
      · exact level_1_7_1_step s hs
      · exact level_1_7_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_8_0_step s hs
      · exact level_1_8_1_step s hs
      · exact level_1_8_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_9_0_step s hs
      · exact level_1_9_1_step s hs
      · exact level_1_9_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_10_0_step s hs
      · exact level_1_10_1_step s hs
      · exact level_1_10_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_11_0_step s hs
      · exact level_1_11_1_step s hs
      · exact level_1_11_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_1_12_0_step s hs
      · exact level_1_12_1_step s hs
      · exact level_1_12_2_step s hs
  · have hkc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_0_0_step s hs
      · exact level_5_0_1_step s hs
      · exact level_5_0_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_1_0_step s hs
      · exact level_5_1_1_step s hs
      · exact level_5_1_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_2_0_step s hs
      · exact level_5_2_1_step s hs
      · exact level_5_2_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_3_0_step s hs
      · exact level_5_3_1_step s hs
      · exact level_5_3_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_4_0_step s hs
      · exact level_5_4_1_step s hs
      · exact level_5_4_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_5_0_step s hs
      · exact level_5_5_1_step s hs
      · exact level_5_5_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_6_0_step s hs
      · exact level_5_6_1_step s hs
      · exact level_5_6_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_7_0_step s hs
      · exact level_5_7_1_step s hs
      · exact level_5_7_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_8_0_step s hs
      · exact level_5_8_1_step s hs
      · exact level_5_8_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_9_0_step s hs
      · exact level_5_9_1_step s hs
      · exact level_5_9_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_10_0_step s hs
      · exact level_5_10_1_step s hs
      · exact level_5_10_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_11_0_step s hs
      · exact level_5_11_1_step s hs
      · exact level_5_11_2_step s hs
    · have hnc : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases hnc with rfl | rfl | rfl
      · exact level_5_12_0_step s hs
      · exact level_5_12_1_step s hs
      · exact level_5_12_2_step s hs

private theorem empty_third (j k : Nat) (hj : j=1 ∨ j=5)
    (hk : k≤12) (hnot : ¬(j=5 ∧ k=9)) : level j k 3=[] := by
  rcases hj with rfl | rfl
  · have hkc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have hkc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hnot ⟨rfl,rfl⟩)
    · rfl
    · rfl
    · rfl

theorem three_nines_forces_last_leaf (j k : Nat) (hj : j=1 ∨ j=5) (hk : k≤12)
    (f : Nat → List Cell) (h0 : f 0=start j k)
    (hn : ∀ i,i<3 → NextW3 j k (i+1) 9 (f i) (f (i+1))) :
    j=5 ∧ k=9 := by
  by_cases hnot : j=5 ∧ k=9
  · exact hnot
  · apply False.elim
    have hmem : ∀ i,i≤3 → f i∈level j k i := by
      intro i
      induction i with
      | zero =>
          intro _
          have hkcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
          rcases hj with rfl | rfl
          · rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change f 0 ∈ [start 1 0]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 1]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 2]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 3]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 4]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 5]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 6]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 7]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 8]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 9]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 10]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 11]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 1 12]
              exact List.mem_singleton.mpr h0
          · rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · change f 0 ∈ [start 5 0]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 1]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 2]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 3]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 4]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 5]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 6]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 7]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 8]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 9]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 10]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 11]
              exact List.mem_singleton.mpr h0
            · change f 0 ∈ [start 5 12]
              exact List.mem_singleton.mpr h0
      | succ i ih =>
          intro hi
          exact filtered_certificate_mem j k (i+1) 9 (f i) (f (i+1))
            (level j k (i+1))
            (step_three j k i (f i) hj hk (by omega) (ih (by omega)))
            (hn i (by omega))
    have hbad := hmem 3 (Nat.le_refl 3)
    rw [empty_third j k hj hk hnot] at hbad
    exact List.not_mem_nil hbad

end Original

namespace BaseOther
open Actual196AZeroTagTwoFourteenClock

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) :=
  Actual196AZeroTagTwoFourteenClock.certificateDecidable rs i wanted s next

attribute [local irreducible] Certificate


private theorem row_2_0_0 :
    Certificate (spec 2) 1 9 [⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 2 1) := by
  decide +kernel

private theorem level_2_0_certificate (s : List Cell)
    (hs : s ∈ level 2 0) :
    Certificate (spec 2) 1 9 s (level 2 1) := by
  change s ∈ [initial 2] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_2_0_0

private theorem row_2_1_0 :
    Certificate (spec 2) 2 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 2 2) := by
  decide +kernel

private theorem level_2_1_certificate (s : List Cell)
    (hs : s ∈ level 2 1) :
    Certificate (spec 2) 2 9 s (level 2 2) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_2_1_0

private theorem row_2_2_0 :
    Certificate (spec 2) 3 9 [⟨5,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 2 3) := by
  decide +kernel

private theorem row_2_2_1 :
    Certificate (spec 2) 3 9 [⟨5,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 2 3) := by
  decide +kernel

private theorem row_2_2_2 :
    Certificate (spec 2) 3 9 [⟨14,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 2 3) := by
  decide +kernel

private theorem row_2_2_3 :
    Certificate (spec 2) 3 9 [⟨14,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 2 3) := by
  decide +kernel

private theorem level_2_2_certificate (s : List Cell)
    (hs : s ∈ level 2 2) :
    Certificate (spec 2) 3 9 s (level 2 3) := by
  change s ∈ [[⟨5,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨5,0,0⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨14,1,1⟩,⟨0,0,0⟩,⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact row_2_2_0
  · exact row_2_2_1
  · exact row_2_2_2
  · exact row_2_2_3

private theorem row_3_0_0 :
    Certificate (spec 3) 1 9 [⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 3 1) := by
  decide +kernel

private theorem level_3_0_certificate (s : List Cell)
    (hs : s ∈ level 3 0) :
    Certificate (spec 3) 1 9 s (level 3 1) := by
  change s ∈ [initial 3] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_3_0_0

private theorem row_3_1_0 :
    Certificate (spec 3) 2 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 3 2) := by
  decide +kernel

private theorem row_3_1_1 :
    Certificate (spec 3) 2 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 3 2) := by
  decide +kernel

private theorem level_3_1_certificate (s : List Cell)
    (hs : s ∈ level 3 1) :
    Certificate (spec 3) 2 9 s (level 3 2) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact row_3_1_0
  · exact row_3_1_1

private theorem row_3_2_0 :
    Certificate (spec 3) 3 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 3 3) := by
  decide +kernel

private theorem row_3_2_1 :
    Certificate (spec 3) 3 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 3 3) := by
  decide +kernel

private theorem row_3_2_2 :
    Certificate (spec 3) 3 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 3 3) := by
  decide +kernel

private theorem row_3_2_3 :
    Certificate (spec 3) 3 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 3 3) := by
  decide +kernel

private theorem level_3_2_certificate (s : List Cell)
    (hs : s ∈ level 3 2) :
    Certificate (spec 3) 3 9 s (level 3 3) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact row_3_2_0
  · exact row_3_2_1
  · exact row_3_2_2
  · exact row_3_2_3

private theorem row_4_0_0 :
    Certificate (spec 4) 1 9 [⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 4 1) := by
  decide +kernel

private theorem level_4_0_certificate (s : List Cell)
    (hs : s ∈ level 4 0) :
    Certificate (spec 4) 1 9 s (level 4 1) := by
  change s ∈ [initial 4] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_4_0_0

private theorem row_4_1_0 :
    Certificate (spec 4) 2 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 4 2) := by
  decide +kernel

private theorem level_4_1_certificate (s : List Cell)
    (hs : s ∈ level 4 1) :
    Certificate (spec 4) 2 9 s (level 4 2) := by
  change s ∈ [[⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_4_1_0

private theorem row_4_2_0 :
    Certificate (spec 4) 3 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 4 3) := by
  decide +kernel

private theorem row_4_2_1 :
    Certificate (spec 4) 3 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 4 3) := by
  decide +kernel

private theorem row_4_2_2 :
    Certificate (spec 4) 3 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 4 3) := by
  decide +kernel

private theorem row_4_2_3 :
    Certificate (spec 4) 3 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 4 3) := by
  decide +kernel

private theorem level_4_2_certificate (s : List Cell)
    (hs : s ∈ level 4 2) :
    Certificate (spec 4) 3 9 s (level 4 3) := by
  change s ∈ [[⟨3,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨3,0,0⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨12,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨12,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact row_4_2_0
  · exact row_4_2_1
  · exact row_4_2_2
  · exact row_4_2_3

private theorem step_three (j n : Nat) (s : List Cell)
    (hj : j=2 ∨ j=3 ∨ j=4) (hn : n<3) (hs : s∈level j n) :
    Certificate (spec j) (n+1) 9 s (level j (n+1)) := by
  rcases hj with rfl | rfl | rfl
  · have hc : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact level_2_0_certificate s hs
    · exact level_2_1_certificate s hs
    · exact level_2_2_certificate s hs
  · have hc : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact level_3_0_certificate s hs
    · exact level_3_1_certificate s hs
    · exact level_3_2_certificate s hs
  · have hc : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact level_4_0_certificate s hs
    · exact level_4_1_certificate s hs
    · exact level_4_2_certificate s hs

theorem no_three_nines (j : Nat) (hj : j=2 ∨ j=3 ∨ j=4)
    (f : Nat → List Cell) (h0 : f 0=initial j)
    (hn : ∀ i,i<3 → Next (spec j) (i+1) 9 (f i) (f (i+1))) : False := by
  have hmem : ∀ i,i≤3 → f i∈level j i := by
    intro i
    induction i with
    | zero =>
        intro _
        rcases hj with rfl | rfl | rfl
        · change f 0 ∈ [initial 2]
          exact List.mem_singleton.mpr h0
        · change f 0 ∈ [initial 3]
          exact List.mem_singleton.mpr h0
        · change f 0 ∈ [initial 4]
          exact List.mem_singleton.mpr h0
    | succ i ih =>
        intro hi
        exact certificate_mem (spec j) (i+1) 9 (f i) (f (i+1))
          (level j (i+1))
          (step_three j i (f i) hj (by omega) (ih (by omega)))
          (hn i (by omega))
  have hbad := hmem 3 (Nat.le_refl 3)
  rcases hj with rfl | rfl | rfl
  · change f 3 ∈ ([] : List (List Cell)) at hbad
    exact List.not_mem_nil hbad
  · change f 3 ∈ ([] : List (List Cell)) at hbad
    exact List.not_mem_nil hbad
  · change f 3 ∈ ([] : List (List Cell)) at hbad
    exact List.not_mem_nil hbad

end BaseOther

namespace Extended
open Actual196AZeroTagTwoFourteenClock

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) :=
  Actual196AZeroTagTwoFourteenClock.certificateDecidable rs i wanted s next

attribute [local irreducible] Certificate


def extra : Nat → List Spec
  | 0 => [⟨1,[14,7]⟩,⟨0,[5,12]⟩]
  | 1 => [⟨1,[14,16]⟩,⟨0,[5,12]⟩]
  | 2 => [⟨1,[10,7]⟩,⟨0,[1,8]⟩,⟨0,[2,16]⟩,⟨0,[5,12]⟩]
  | 3 => [⟨1,[10,16]⟩,⟨0,[1,8]⟩,⟨0,[2,16]⟩,⟨0,[5,12]⟩]
  | _ => []

def extraInitial : Nat → List Cell
  | 0 => [⟨14,1,1⟩,⟨0,0,1⟩]
  | 1 => [⟨14,1,1⟩,⟨0,0,1⟩]
  | 2 => [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
  | 3 => [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
  | _ => []

def rows (k : Nat) : List Spec :=
  extra k++Actual196AZeroTagTwoSmallReturnFinite.rows 5 9

def start (k : Nat) : List Cell :=
  extraInitial k++Actual196AZeroTagTwoSmallReturnFinite.start 5 9

def level : Nat → Nat → List (List Cell)
  | k,0 => [start k]
  | 0,1 => [[⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]
  | 0,2 => [[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]
  | 0,3 => [[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 1,1 => [[⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]
  | 1,2 => [[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]
  | 1,3 => [[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]]
  | 2,1 => [[⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]
  | 3,1 => [[⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]
  | _,_ => []

private theorem row_0_0_step_0 :
    Certificate (rows 0) 1 9 [⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 0 1) := by
  decide +kernel

private theorem level_0_0_step (s : List Cell)
    (hs : s∈level 0 0) :
    Certificate (rows 0) 1 9 s (level 0 1) := by
  change s ∈ [start 0] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_0_0_step_0

private theorem row_0_1_step_0 :
    Certificate (rows 0) 2 9 [⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 0 2) := by
  decide +kernel

private theorem level_0_1_step (s : List Cell)
    (hs : s∈level 0 1) :
    Certificate (rows 0) 2 9 s (level 0 2) := by
  change s ∈ [[⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_0_1_step_0

private theorem row_0_2_step_0 :
    Certificate (rows 0) 3 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_1 :
    Certificate (rows 0) 3 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_2 :
    Certificate (rows 0) 3 9 [⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_3 :
    Certificate (rows 0) 3 9 [⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_4 :
    Certificate (rows 0) 3 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_5 :
    Certificate (rows 0) 3 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_6 :
    Certificate (rows 0) 3 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_7 :
    Certificate (rows 0) 3 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_8 :
    Certificate (rows 0) 3 9 [⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_9 :
    Certificate (rows 0) 3 9 [⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_10 :
    Certificate (rows 0) 3 9 [⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_11 :
    Certificate (rows 0) 3 9 [⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_12 :
    Certificate (rows 0) 3 9 [⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_13 :
    Certificate (rows 0) 3 9 [⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_14 :
    Certificate (rows 0) 3 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_step_15 :
    Certificate (rows 0) 3 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem level_0_2_step (s : List Cell)
    (hs : s∈level 0 2) :
    Certificate (rows 0) 3 9 s (level 0 3) := by
  change s ∈ [[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0_2_step_0
  · exact row_0_2_step_1
  · exact row_0_2_step_2
  · exact row_0_2_step_3
  · exact row_0_2_step_4
  · exact row_0_2_step_5
  · exact row_0_2_step_6
  · exact row_0_2_step_7
  · exact row_0_2_step_8
  · exact row_0_2_step_9
  · exact row_0_2_step_10
  · exact row_0_2_step_11
  · exact row_0_2_step_12
  · exact row_0_2_step_13
  · exact row_0_2_step_14
  · exact row_0_2_step_15

private theorem row_0_3_return_0 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_1 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_2 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_3 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_4 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_5 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_6 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_7 :
    Certificate (rows 0) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_8 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_9 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_10 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_11 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_12 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_13 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_14 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_0_3_return_15 :
    Certificate (rows 0) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem level_0_3_return (s : List Cell)
    (hs : s∈level 0 3) :
    Certificate (rows 0) 4 16 s [] := by
  change s ∈ [[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0_3_return_0
  · exact row_0_3_return_1
  · exact row_0_3_return_2
  · exact row_0_3_return_3
  · exact row_0_3_return_4
  · exact row_0_3_return_5
  · exact row_0_3_return_6
  · exact row_0_3_return_7
  · exact row_0_3_return_8
  · exact row_0_3_return_9
  · exact row_0_3_return_10
  · exact row_0_3_return_11
  · exact row_0_3_return_12
  · exact row_0_3_return_13
  · exact row_0_3_return_14
  · exact row_0_3_return_15

private theorem row_1_0_step_0 :
    Certificate (rows 1) 1 9 [⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 1 1) := by
  decide +kernel

private theorem level_1_0_step (s : List Cell)
    (hs : s∈level 1 0) :
    Certificate (rows 1) 1 9 s (level 1 1) := by
  change s ∈ [start 1] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_0_step_0

private theorem row_1_1_step_0 :
    Certificate (rows 1) 2 9 [⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 1 2) := by
  decide +kernel

private theorem level_1_1_step (s : List Cell)
    (hs : s∈level 1 1) :
    Certificate (rows 1) 2 9 s (level 1 2) := by
  change s ∈ [[⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_1_1_step_0

private theorem row_1_2_step_0 :
    Certificate (rows 1) 3 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_1 :
    Certificate (rows 1) 3 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_2 :
    Certificate (rows 1) 3 9 [⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_3 :
    Certificate (rows 1) 3 9 [⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_4 :
    Certificate (rows 1) 3 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_5 :
    Certificate (rows 1) 3 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_6 :
    Certificate (rows 1) 3 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_7 :
    Certificate (rows 1) 3 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_8 :
    Certificate (rows 1) 3 9 [⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_9 :
    Certificate (rows 1) 3 9 [⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_10 :
    Certificate (rows 1) 3 9 [⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_11 :
    Certificate (rows 1) 3 9 [⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_12 :
    Certificate (rows 1) 3 9 [⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_13 :
    Certificate (rows 1) 3 9 [⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_14 :
    Certificate (rows 1) 3 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 1 3) := by
  decide +kernel

private theorem row_1_2_step_15 :
    Certificate (rows 1) 3 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 1 3) := by
  decide +kernel

private theorem level_1_2_step (s : List Cell)
    (hs : s∈level 1 2) :
    Certificate (rows 1) 3 9 s (level 1 3) := by
  change s ∈ [[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨4,0,0⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨8,0,0⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨12,1,1⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨13,1,1⟩,⟨0,1,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨17,1,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨13,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_2_step_0
  · exact row_1_2_step_1
  · exact row_1_2_step_2
  · exact row_1_2_step_3
  · exact row_1_2_step_4
  · exact row_1_2_step_5
  · exact row_1_2_step_6
  · exact row_1_2_step_7
  · exact row_1_2_step_8
  · exact row_1_2_step_9
  · exact row_1_2_step_10
  · exact row_1_2_step_11
  · exact row_1_2_step_12
  · exact row_1_2_step_13
  · exact row_1_2_step_14
  · exact row_1_2_step_15

private theorem row_1_3_return_0 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_1 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_2 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_3 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_4 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_5 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_6 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_7 :
    Certificate (rows 1) 4 16 [⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_8 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_9 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_10 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_11 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_12 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_13 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_14 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_1_3_return_15 :
    Certificate (rows 1) 4 16 [⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem level_1_3_return (s : List Cell)
    (hs : s∈level 1 3) :
    Certificate (rows 1) 4 16 s [] := by
  change s ∈ [[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨6,0,0⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨6,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],[⟨15,1,1⟩,⟨0,1,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨7,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_3_return_0
  · exact row_1_3_return_1
  · exact row_1_3_return_2
  · exact row_1_3_return_3
  · exact row_1_3_return_4
  · exact row_1_3_return_5
  · exact row_1_3_return_6
  · exact row_1_3_return_7
  · exact row_1_3_return_8
  · exact row_1_3_return_9
  · exact row_1_3_return_10
  · exact row_1_3_return_11
  · exact row_1_3_return_12
  · exact row_1_3_return_13
  · exact row_1_3_return_14
  · exact row_1_3_return_15

private theorem row_2_0_step_0 :
    Certificate (rows 2) 1 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 2 1) := by
  decide +kernel

private theorem level_2_0_step (s : List Cell)
    (hs : s∈level 2 0) :
    Certificate (rows 2) 1 9 s (level 2 1) := by
  change s ∈ [start 2] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_2_0_step_0

private theorem row_2_1_step_0 :
    Certificate (rows 2) 2 9 [⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 2 2) := by
  decide +kernel

private theorem level_2_1_step (s : List Cell)
    (hs : s∈level 2 1) :
    Certificate (rows 2) 2 9 s (level 2 2) := by
  change s ∈ [[⟨7,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_2_1_step_0

private theorem level_2_2_step (s : List Cell)
    (hs : s∈level 2 2) :
    Certificate (rows 2) 3 9 s (level 2 3) := by
  change s∈[] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem level_2_3_return (s : List Cell)
    (hs : s∈level 2 3) :
    Certificate (rows 2) 4 16 s [] := by
  change s∈[] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_3_0_step_0 :
    Certificate (rows 3) 1 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 3 1) := by
  decide +kernel

private theorem level_3_0_step (s : List Cell)
    (hs : s∈level 3 0) :
    Certificate (rows 3) 1 9 s (level 3 1) := by
  change s ∈ [start 3] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_3_0_step_0

private theorem row_3_1_step_0 :
    Certificate (rows 3) 2 9 [⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 3 2) := by
  decide +kernel

private theorem level_3_1_step (s : List Cell)
    (hs : s∈level 3 1) :
    Certificate (rows 3) 2 9 s (level 3 2) := by
  change s ∈ [[⟨16,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_3_1_step_0

private theorem level_3_2_step (s : List Cell)
    (hs : s∈level 3 2) :
    Certificate (rows 3) 3 9 s (level 3 3) := by
  change s∈[] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem level_3_3_return (s : List Cell)
    (hs : s∈level 3 3) :
    Certificate (rows 3) 4 16 s [] := by
  change s∈[] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem step_three (k n : Nat) (s : List Cell)
    (hk : k≤3) (hn : n<3) (hs : s∈level k n) :
    Certificate (rows k) (n+1) 9 s (level k (n+1)) := by
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have hn3 : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hn3 with rfl | rfl | rfl
    · exact level_0_0_step s hs
    · exact level_0_1_step s hs
    · exact level_0_2_step s hs
  · have hn3 : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hn3 with rfl | rfl | rfl
    · exact level_1_0_step s hs
    · exact level_1_1_step s hs
    · exact level_1_2_step s hs
  · have hn3 : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hn3 with rfl | rfl | rfl
    · exact level_2_0_step s hs
    · exact level_2_1_step s hs
    · exact level_2_2_step s hs
  · have hn3 : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hn3 with rfl | rfl | rfl
    · exact level_3_0_step s hs
    · exact level_3_1_step s hs
    · exact level_3_2_step s hs

private theorem return_four (k : Nat) (s : List Cell)
    (hk : k≤3) (hs : s∈level k 3) :
    Certificate (rows k) 4 16 s [] := by
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact level_0_3_return s hs
  · exact level_1_3_return s hs
  · exact level_2_3_return s hs
  · exact level_3_3_return s hs

theorem no_third_nine_return (k : Nat) (hk : k≤3)
    (f : Nat → List Cell) (h0 : f 0=start k)
    (hn : ∀ i,i<3 → Next (rows k) (i+1) 9 (f i) (f (i+1)))
    (htail : Next (rows k) 4 16 (f 3) (f 4)) : False := by
  have hmem : ∀ i,i≤3 → f i∈level k i := by
    intro i
    induction i with
    | zero =>
        intro _
        have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · change f 0 ∈ [start 0]
          exact List.mem_singleton.mpr h0
        · change f 0 ∈ [start 1]
          exact List.mem_singleton.mpr h0
        · change f 0 ∈ [start 2]
          exact List.mem_singleton.mpr h0
        · change f 0 ∈ [start 3]
          exact List.mem_singleton.mpr h0
    | succ i ih =>
        intro hi
        exact certificate_mem (rows k) (i+1) 9 (f i) (f (i+1))
          (level k (i+1))
          (step_three k i (f i) hk (by omega) (ih (by omega)))
          (hn i (by omega))
  have hbad := certificate_mem (rows k) 4 16 (f 3) (f 4) []
    (return_four k (f 3) hk (hmem 3 (Nat.le_refl 3))) htail
  exact List.not_mem_nil hbad

end Extended

#print axioms Original.three_nines_forces_last_leaf
#print axioms BaseOther.no_three_nines
#print axioms Extended.no_third_nine_return
end Actual196AZeroTagTwoFirstReturnFinite
