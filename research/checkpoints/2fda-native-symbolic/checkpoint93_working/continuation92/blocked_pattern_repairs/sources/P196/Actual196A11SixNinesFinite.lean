import P196.Actual196AZeroTagTwoFourteenClock
import P196.Actual196AZeroTenClockGapBound

/-! Conditional certificates for six nines followed by9 or11. -/

namespace Actual196A11SixNinesFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Deep
open Actual196AZeroTagTwoFourteenClock

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) :=
  Actual196AZeroTagTwoFourteenClock.certificateDecidable rs i wanted s next

attribute [local irreducible] Certificate


private theorem case_0 (s : List Cell) (hs : s ∈ level 0 6) :
    Certificate (spec 0) 7 9 s [] ∧ Certificate (spec 0) 7 11 s [] := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_1_0 :
    Certificate (spec 1) 7 9 [⟨4,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨4,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_1 :
    Certificate (spec 1) 7 9 [⟨4,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨4,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_2 :
    Certificate (spec 1) 7 9 [⟨6,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨6,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_3 :
    Certificate (spec 1) 7 9 [⟨13,1,1⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨13,1,1⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,0⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_4 :
    Certificate (spec 1) 7 9 [⟨13,1,1⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨13,1,1⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_5 :
    Certificate (spec 1) 7 9 [⟨15,1,1⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨15,1,1⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_6 :
    Certificate (spec 1) 7 9 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_7 :
    Certificate (spec 1) 7 9 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_8 :
    Certificate (spec 1) 7 9 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_9 :
    Certificate (spec 1) 7 9 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_10 :
    Certificate (spec 1) 7 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_11 :
    Certificate (spec 1) 7 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_12 :
    Certificate (spec 1) 7 9 [⟨4,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨4,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_13 :
    Certificate (spec 1) 7 9 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_14 :
    Certificate (spec 1) 7 9 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_15 :
    Certificate (spec 1) 7 9 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_16 :
    Certificate (spec 1) 7 9 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_17 :
    Certificate (spec 1) 7 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_1_18 :
    Certificate (spec 1) 7 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_1_19 :
    Certificate (spec 1) 7 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 1) 7 11 [⟨8,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem case_1 (s : List Cell) (hs : s ∈ level 1 6) :
    Certificate (spec 1) 7 9 s [] ∧ Certificate (spec 1) 7 11 s [] := by
  simp only [level,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1_0
  · exact row_1_1
  · exact row_1_2
  · exact row_1_3
  · exact row_1_4
  · exact row_1_5
  · exact row_1_6
  · exact row_1_7
  · exact row_1_8
  · exact row_1_9
  · exact row_1_10
  · exact row_1_11
  · exact row_1_12
  · exact row_1_13
  · exact row_1_14
  · exact row_1_15
  · exact row_1_16
  · exact row_1_17
  · exact row_1_18
  · exact row_1_19

private theorem case_2 (s : List Cell) (hs : s ∈ level 2 6) :
    Certificate (spec 2) 7 9 s [] ∧ Certificate (spec 2) 7 11 s [] := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem case_3 (s : List Cell) (hs : s ∈ level 3 6) :
    Certificate (spec 3) 7 9 s [] ∧ Certificate (spec 3) 7 11 s [] := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem case_4 (s : List Cell) (hs : s ∈ level 4 6) :
    Certificate (spec 4) 7 9 s [] ∧ Certificate (spec 4) 7 11 s [] := by
  change s ∈ [] at hs
  exact False.elim (List.not_mem_nil hs)

private theorem row_5_0 :
    Certificate (spec 5) 7 9 [⟨1,0,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨1,0,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_1 :
    Certificate (spec 5) 7 9 [⟨1,0,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨1,0,0⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_2 :
    Certificate (spec 5) 7 9 [⟨1,0,0⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨1,0,0⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_3 :
    Certificate (spec 5) 7 9 [⟨1,0,0⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨1,0,0⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_4 :
    Certificate (spec 5) 7 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨3,0,0⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_5 :
    Certificate (spec 5) 7 9 [⟨3,0,0⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨3,0,0⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_6 :
    Certificate (spec 5) 7 9 [⟨3,0,0⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨3,0,0⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_7 :
    Certificate (spec 5) 7 9 [⟨4,0,0⟩,⟨0,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨4,0,0⟩,⟨0,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_8 :
    Certificate (spec 5) 7 9 [⟨9,0,0⟩,⟨0,1,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨9,0,0⟩,⟨0,1,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_9 :
    Certificate (spec 5) 7 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨10,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_10 :
    Certificate (spec 5) 7 9 [⟨10,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨10,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_11 :
    Certificate (spec 5) 7 9 [⟨10,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨10,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_12 :
    Certificate (spec 5) 7 9 [⟨10,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨10,1,1⟩,⟨0,0,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_13 :
    Certificate (spec 5) 7 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨12,1,1⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_14 :
    Certificate (spec 5) 7 9 [⟨12,1,1⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨12,1,1⟩,⟨0,0,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_15 :
    Certificate (spec 5) 7 9 [⟨12,1,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨12,1,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_16 :
    Certificate (spec 5) 7 9 [⟨13,1,1⟩,⟨0,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨13,1,1⟩,⟨0,0,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_17 :
    Certificate (spec 5) 7 9 [⟨18,1,1⟩,⟨0,1,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨18,1,1⟩,⟨0,1,0⟩,⟨9,0,0⟩,⟨0,1,0⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_18 :
    Certificate (spec 5) 7 9 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_19 :
    Certificate (spec 5) 7 9 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨1,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_20 :
    Certificate (spec 5) 7 9 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_21 :
    Certificate (spec 5) 7 9 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨2,0,0⟩,⟨0,1,0⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_22 :
    Certificate (spec 5) 7 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_23 :
    Certificate (spec 5) 7 9 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨3,0,0⟩,⟨0,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_24 :
    Certificate (spec 5) 7 9 [⟨4,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨4,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_25 :
    Certificate (spec 5) 7 9 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_26 :
    Certificate (spec 5) 7 9 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨6,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,1,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_27 :
    Certificate (spec 5) 7 9 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_28 :
    Certificate (spec 5) 7 9 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨6,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_29 :
    Certificate (spec 5) 7 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩] [] := by
  decide +kernel

private theorem row_5_30 :
    Certificate (spec 5) 7 9 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨8,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_31 :
    Certificate (spec 5) 7 9 [⟨8,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨8,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨0,1,1⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩] [] := by
  decide +kernel

private theorem row_5_32 :
    Certificate (spec 5) 7 9 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨2,0,0⟩,⟨10,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] [] := by
  decide +kernel

private theorem row_5_33 :
    Certificate (spec 5) 7 9 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] [] ∧
    Certificate (spec 5) 7 11 [⟨9,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨18,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] [] := by
  decide +kernel

private theorem case_5 (s : List Cell) (hs : s ∈ level 5 6) :
    Certificate (spec 5) 7 9 s [] ∧ Certificate (spec 5) 7 11 s [] := by
  simp only [level,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_5_0
  · exact row_5_1
  · exact row_5_2
  · exact row_5_3
  · exact row_5_4
  · exact row_5_5
  · exact row_5_6
  · exact row_5_7
  · exact row_5_8
  · exact row_5_9
  · exact row_5_10
  · exact row_5_11
  · exact row_5_12
  · exact row_5_13
  · exact row_5_14
  · exact row_5_15
  · exact row_5_16
  · exact row_5_17
  · exact row_5_18
  · exact row_5_19
  · exact row_5_20
  · exact row_5_21
  · exact row_5_22
  · exact row_5_23
  · exact row_5_24
  · exact row_5_25
  · exact row_5_26
  · exact row_5_27
  · exact row_5_28
  · exact row_5_29
  · exact row_5_30
  · exact row_5_31
  · exact row_5_32
  · exact row_5_33

private theorem tail_certificates (j : Nat) (hj : j ≤ 5) (s : List Cell)
    (hs : s ∈ level j 6) :
    Certificate (spec j) 7 9 s [] ∧ Certificate (spec j) 7 11 s [] := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_0 s hs
  · exact case_1 s hs
  · exact case_2 s hs
  · exact case_3 s hs
  · exact case_4 s hs
  · exact case_5 s hs

theorem no_six_nines_nine_or_eleven (j : Nat) (hj : j ≤ 5) (f : Nat → List Cell)
    (h0 : f 0 = initial j)
    (hnext : ∀ n, n < 6 → Next (spec j) (n+1) 9 (f n) (f (n+1)))
    (htail : Next (spec j) 7 9 (f 6) (f 7) ∨ Next (spec j) 7 11 (f 6) (f 7)) :
    False := by
  have hmem : ∀ n, n ≤ 6 → f n ∈ level j n := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa only [level] using (List.mem_singleton.mpr h0)
    | succ n ih =>
        intro hn
        exact fourteen_prefix_next_mem j n hj (by omega) (f n) (f (n+1))
          (ih (by omega)) (hnext n (by omega))
  have hc := tail_certificates j hj (f 6) (hmem 6 (by decide))
  rcases htail with h9 | h11
  · exact List.not_mem_nil
      (certificate_mem (spec j) 7 9 (f 6) (f 7) [] hc.1 h9)
  · exact List.not_mem_nil
      (certificate_mem (spec j) 7 11 (f 6) (f 7) [] hc.2 h11)

end Deep

namespace Ten
open Actual196AZeroTenClockGapBound

local instance certificateDecidable (i wanted : Nat)
    (s : Frame) (next : List Frame) : Decidable (Certificate i wanted s next) :=
  Actual196AZeroTenClockGapBound.certificateDecidable i wanted s next

attribute [local irreducible] Certificate


private theorem row_0 : Certificate 7 11 (⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem row_1 : Certificate 7 11 (⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem row_2 : Certificate 7 11 (⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem row_3 : Certificate 7 11 (⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩) [] := by
  decide +kernel

private theorem row_4 : Certificate 7 11 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem row_5 : Certificate 7 11 (⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem tail_certificate (s : Frame) (hs : s ∈ level 6) :
    Certificate 7 11 s [] := by
  simp only [level,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5

theorem no_six_nines_eleven (f : Nat → Frame)
    (h0 : f 0 = initial)
    (hnext : ∀ n, n < 6 → Next (n+1) 9 (f n) (f (n+1)))
    (htail : Next 7 11 (f 6) (f 7)) : False := by
  have hmem : ∀ n, n ≤ 6 → f n ∈ level n := by
    intro n
    induction n with
    | zero =>
        intro _
        rw [h0]
        decide +kernel
    | succ n ih =>
        intro hn
        exact ten_next_mem n (by omega) (f n) (f (n+1))
          (ih (by omega)) (hnext n (by omega))
  exact List.not_mem_nil
    (ten_certificate_mem 7 11 (f 6) (f 7) []
      (tail_certificate (f 6) (hmem 6 (by decide))) htail)

end Ten

#print axioms Deep.no_six_nines_nine_or_eleven
#print axioms Ten.no_six_nines_eleven
end Actual196A11SixNinesFinite
