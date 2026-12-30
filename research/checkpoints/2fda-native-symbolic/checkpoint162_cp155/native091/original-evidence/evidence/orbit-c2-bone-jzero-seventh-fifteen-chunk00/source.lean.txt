import P196.Actual196SourceNineE8ThirdTwelveCertificate

/-!
One ordered part of the saved 253-row seven-column certificate.
The accepted SevenAncestorDead framework is imported unchanged.
The new root is [2,8,7,2,3,9,15]. Every predecessor remains in the
original complete prefixPredecessors relation, including both modes.
Each displayed equality is a new kernel obligation. No inverse search
or earlier row proof is performed by this source.
-/
namespace Actual196C2BOneJZeroSeventhFifteenCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead000 : SevenAncestorDead [1,4,3,11,1,4,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,3,11,1,4,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead001 : SevenAncestorDead [5,13,0,5,1,3,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,1,3,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead002 : SevenAncestorDead [5,13,0,5,5,13,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,5,13,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead003 : SevenAncestorDead [5,13,4,15,0,13,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,0,13,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead004 : SevenAncestorDead [5,13,4,15,0,13,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,0,13,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead005 : SevenAncestorDead [5,13,4,15,0,18,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,0,18,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead006 : SevenAncestorDead [5,13,4,15,0,18,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,0,18,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead007 : SevenAncestorDead [5,13,4,15,5,3,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,5,3,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead008 : SevenAncestorDead [2,16,9,12,0,1,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,12,0,1,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead009 : SevenAncestorDead [2,16,9,12,0,4,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,12,0,4,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead010 : SevenAncestorDead [2,16,9,12,0,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,12,0,4,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead011 : SevenAncestorDead [2,16,11,14,14,18,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,14,18,6] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead012 : SevenAncestorDead [2,16,11,14,14,18,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,14,18,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead013 : SevenAncestorDead [2,18,16,14,9,18,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,9,18,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead014 : SevenAncestorDead [2,18,16,14,9,18,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,9,18,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead015 : SevenAncestorDead [1,8,4,9,17,10,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,17,10,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead016 : SevenAncestorDead [1,8,4,14,17,0,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,17,0,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead017 : SevenAncestorDead [1,8,4,9,17,10,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,17,10,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead018 : SevenAncestorDead [1,8,4,14,17,0,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,17,0,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead019 : SevenAncestorDead [1,8,4,9,17,11,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,17,11,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead020 : SevenAncestorDead [1,8,4,14,17,1,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,17,1,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead021 : SevenAncestorDead [1,8,4,9,17,11,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,17,11,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead022 : SevenAncestorDead [1,8,4,9,17,11,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,17,11,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead023 : SevenAncestorDead [1,8,4,14,17,1,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,17,1,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead024 : SevenAncestorDead [1,8,4,9,18,12,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,18,12,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead025 : SevenAncestorDead [1,8,4,14,18,2,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,18,2,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead026 : SevenAncestorDead [1,8,4,9,18,12,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,18,12,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead027 : SevenAncestorDead [1,8,4,14,18,2,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,18,2,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead028 : SevenAncestorDead [1,8,4,9,18,13,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,18,13,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead029 : SevenAncestorDead [1,8,4,14,18,3,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,18,3,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead030 : SevenAncestorDead [1,8,4,9,18,13,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,9,18,13,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead031 : SevenAncestorDead [1,8,4,14,18,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,18,3,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

theorem chunk00_rows_dead :
    SevenAncestorDead [1,4,3,11,1,4,17] ∧
    SevenAncestorDead [5,13,0,5,1,3,18] ∧
    SevenAncestorDead [5,13,0,5,5,13,18] ∧
    SevenAncestorDead [5,13,4,15,0,13,13] ∧
    SevenAncestorDead [5,13,4,15,0,13,18] ∧
    SevenAncestorDead [5,13,4,15,0,18,3] ∧
    SevenAncestorDead [5,13,4,15,0,18,8] ∧
    SevenAncestorDead [5,13,4,15,5,3,18] ∧
    SevenAncestorDead [2,16,9,12,0,1,17] ∧
    SevenAncestorDead [2,16,9,12,0,4,2] ∧
    SevenAncestorDead [2,16,9,12,0,4,4] ∧
    SevenAncestorDead [2,16,11,14,14,18,6] ∧
    SevenAncestorDead [2,16,11,14,14,18,8] ∧
    SevenAncestorDead [2,18,16,14,9,18,11] ∧
    SevenAncestorDead [2,18,16,14,9,18,13] ∧
    SevenAncestorDead [1,8,4,9,17,10,0] ∧
    SevenAncestorDead [1,8,4,14,17,0,1] ∧
    SevenAncestorDead [1,8,4,9,17,10,1] ∧
    SevenAncestorDead [1,8,4,14,17,0,2] ∧
    SevenAncestorDead [1,8,4,9,17,11,3] ∧
    SevenAncestorDead [1,8,4,14,17,1,3] ∧
    SevenAncestorDead [1,8,4,9,17,11,4] ∧
    SevenAncestorDead [1,8,4,9,17,11,9] ∧
    SevenAncestorDead [1,8,4,14,17,1,4] ∧
    SevenAncestorDead [1,8,4,9,18,12,10] ∧
    SevenAncestorDead [1,8,4,14,18,2,10] ∧
    SevenAncestorDead [1,8,4,9,18,12,11] ∧
    SevenAncestorDead [1,8,4,14,18,2,12] ∧
    SevenAncestorDead [1,8,4,9,18,13,12] ∧
    SevenAncestorDead [1,8,4,14,18,3,13] ∧
    SevenAncestorDead [1,8,4,9,18,13,14] ∧
    SevenAncestorDead [1,8,4,14,18,3,9] ∧ True := by
  exact ⟨dead000,dead001,dead002,dead003,dead004,dead005,dead006,dead007,dead008,dead009,dead010,dead011,dead012,dead013,dead014,dead015,dead016,dead017,dead018,dead019,dead020,dead021,dead022,dead023,dead024,dead025,dead026,dead027,dead028,dead029,dead030,dead031,True.intro⟩

#print axioms chunk00_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
