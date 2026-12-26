import P196.Actual196AZeroTagTwoFourteenClock

/-! Short-return certificates for the four branches outside [16,10].
The step declarations are exact copies of the previously reviewed finite
clock. Only the four column-five return certificates are new. -/

namespace Actual196AZeroTagTwoOtherSmallReturnFinite
open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) :=
  Actual196AZeroTagTwoFourteenClock.certificateDecidable rs i wanted s next

attribute [local irreducible] Certificate

private theorem row_0_0_0 :
    Certificate (spec 0) 1 9 [⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] (level 0 1) := by
  decide +kernel

private theorem level_0_0_certificate (s : List Cell)
    (hs : s ∈ level 0 0) :
    Certificate (spec 0) 1 9 s (level 0 1) := by
  change s ∈ [initial 0] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact row_0_0_0

private theorem row_0_1_0 :
    Certificate (spec 0) 2 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 0 2) := by
  decide +kernel

private theorem row_0_1_1 :
    Certificate (spec 0) 2 9 [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] (level 0 2) := by
  decide +kernel

private theorem level_0_1_certificate (s : List Cell)
    (hs : s ∈ level 0 1) :
    Certificate (spec 0) 2 9 s (level 0 2) := by
  change s ∈ [[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩],
      [⟨17,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨5,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact row_0_1_0
  · exact row_0_1_1

private theorem row_0_2_0 :
    Certificate (spec 0) 3 9 [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_1 :
    Certificate (spec 0) 3 9 [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_2 :
    Certificate (spec 0) 3 9 [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] (level 0 3) := by
  decide +kernel

private theorem row_0_2_3 :
    Certificate (spec 0) 3 9 [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] (level 0 3) := by
  decide +kernel

private theorem level_0_2_certificate (s : List Cell)
    (hs : s ∈ level 0 2) :
    Certificate (spec 0) 3 9 s (level 0 3) := by
  change s ∈ [[⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨7,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],
      [⟨16,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact row_0_2_0
  · exact row_0_2_1
  · exact row_0_2_2
  · exact row_0_2_3

private theorem row_0_3_0 :
    Certificate (spec 0) 4 9 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩] (level 0 4) := by
  decide +kernel

private theorem row_0_3_1 :
    Certificate (spec 0) 4 9 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩] (level 0 4) := by
  decide +kernel

private theorem level_0_3_certificate (s : List Cell)
    (hs : s ∈ level 0 3) :
    Certificate (spec 0) 4 9 s (level 0 4) := by
  change s ∈ [[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩],
      [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact row_0_3_0
  · exact row_0_3_1

private theorem row_0_4_0 :
    Certificate (spec 0) 5 9 [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] (level 0 5) := by
  decide +kernel

private theorem row_0_4_1 :
    Certificate (spec 0) 5 9 [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 0 5) := by
  decide +kernel

private theorem row_0_4_2 :
    Certificate (spec 0) 5 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] (level 0 5) := by
  decide +kernel

private theorem row_0_4_3 :
    Certificate (spec 0) 5 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩] (level 0 5) := by
  decide +kernel

private theorem level_0_4_certificate (s : List Cell)
    (hs : s ∈ level 0 4) :
    Certificate (spec 0) 5 9 s (level 0 5) := by
  change s ∈ [[⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩],
      [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩],
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩],
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact row_0_4_0
  · exact row_0_4_1
  · exact row_0_4_2
  · exact row_0_4_3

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

private theorem level_2_3_certificate (s : List Cell)
    (hs : s ∈ level 2 3) :
    Certificate (spec 2) 4 9 s (level 2 4) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem level_2_4_certificate (s : List Cell)
    (hs : s ∈ level 2 4) :
    Certificate (spec 2) 5 9 s (level 2 5) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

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

private theorem level_3_3_certificate (s : List Cell)
    (hs : s ∈ level 3 3) :
    Certificate (spec 3) 4 9 s (level 3 4) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem level_3_4_certificate (s : List Cell)
    (hs : s ∈ level 3 4) :
    Certificate (spec 3) 5 9 s (level 3 5) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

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

private theorem level_4_3_certificate (s : List Cell)
    (hs : s ∈ level 4 3) :
    Certificate (spec 4) 4 9 s (level 4 4) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem level_4_4_certificate (s : List Cell)
    (hs : s ∈ level 4 4) :
    Certificate (spec 4) 5 9 s (level 4 5) := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem return_0_4_0 :
    Certificate (spec 0) 5 16 [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem return_0_4_1 :
    Certificate (spec 0) 5 16 [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem return_0_4_2 :
    Certificate (spec 0) 5 16 [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem return_0_4_3 :
    Certificate (spec 0) 5 16 [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem short_step (j n : Nat) (s : List Cell)
    (hj : j=0 ∨ j=2 ∨ j=3 ∨ j=4) (hn : n<5)
    (hs : s∈level j n) :
    Certificate (spec j) (n+1) 9 s (level j (n+1)) := by
  rcases hj with rfl | rfl | rfl | rfl
  · have hnc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl
    · exact level_0_0_certificate s hs
    · exact level_0_1_certificate s hs
    · exact level_0_2_certificate s hs
    · exact level_0_3_certificate s hs
    · exact level_0_4_certificate s hs
  · have hnc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl
    · exact level_2_0_certificate s hs
    · exact level_2_1_certificate s hs
    · exact level_2_2_certificate s hs
    · exact level_2_3_certificate s hs
    · exact level_2_4_certificate s hs
  · have hnc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl
    · exact level_3_0_certificate s hs
    · exact level_3_1_certificate s hs
    · exact level_3_2_certificate s hs
    · exact level_3_3_certificate s hs
    · exact level_3_4_certificate s hs
  · have hnc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hnc with rfl | rfl | rfl | rfl | rfl
    · exact level_4_0_certificate s hs
    · exact level_4_1_certificate s hs
    · exact level_4_2_certificate s hs
    · exact level_4_3_certificate s hs
    · exact level_4_4_certificate s hs

private theorem short_return (j n : Nat) (s : List Cell)
    (hj : j=0 ∨ j=2 ∨ j=3 ∨ j=4) (hn : n=4 ∨ n=5)
    (hs : s∈level j n) : Certificate (spec j) (n+1) 16 s [] := by
  rcases hj with rfl | rfl | rfl | rfl
  · rcases hn with rfl | rfl
    · change s ∈ [[⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩],
      [⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩],
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩],
      [⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨11,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩]] at hs
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact return_0_4_0
      · exact return_0_4_1
      · exact return_0_4_2
      · exact return_0_4_3
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)
  · rcases hn with rfl | rfl
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)
  · rcases hn with rfl | rfl
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)
  · rcases hn with rfl | rfl
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)
    · change s ∈ ([] : List (List Cell)) at hs
      exact False.elim (List.not_mem_nil hs)

/-- In these four original cases, four or five nines cannot return sixteen. -/
theorem no_four_or_five_nines (j n : Nat)
    (hj : j=0 ∨ j=2 ∨ j=3 ∨ j=4) (hn : n=4 ∨ n=5)
    (f : Nat → List Cell) (h0 : f 0=initial j)
    (hnext : ∀ i,i<n → Next (spec j) (i+1) 9 (f i) (f (i+1)))
    (htail : Next (spec j) (n+1) 16 (f n) (f (n+1))) : False := by
  have hmem : ∀ i,i≤n → f i∈level j i := by
    intro i
    induction i with
    | zero =>
        intro _
        rcases hj with rfl | rfl | rfl | rfl
        · change f 0 ∈ [initial 0]
          exact List.mem_singleton.mpr h0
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
          (short_step j i (f i) hj (by omega) (ih (by omega)))
          (hnext i (by omega))
  have hbad := certificate_mem (spec j) (n+1) 16 (f n) (f (n+1)) []
    (short_return j n (f n) hj hn (hmem n (Nat.le_refl n))) htail
  exact List.not_mem_nil hbad

#print axioms no_four_or_five_nines
end Actual196AZeroTagTwoOtherSmallReturnFinite
