import P196.Actual196SourceNineE8ThirdTwelveCertificate

/-!
One ordered part of the saved 173-row seven-column relation for the third j0 form.
All nine roots [11,8,9,5,12,9,x], 9 <= x <= 17, retain their complete
prefixPredecessors lists. The accepted reflection/descent framework is unchanged.
-/
namespace Actual196C2BOneJZeroCaseThreeCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelveCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem seven_dead000 : SevenAncestorDead [1,14,14,10,13,11,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,10,13,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead001 : SevenAncestorDead [1,14,14,10,13,13,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,10,13,13,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead002 : SevenAncestorDead [1,14,14,9,11,2,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,9,11,2,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead003 : SevenAncestorDead [1,14,14,9,11,2,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,9,11,2,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead004 : SevenAncestorDead [1,14,14,9,11,3,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,9,11,3,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead005 : SevenAncestorDead [1,14,15,13,2,4,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,15,13,2,4,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead006 : SevenAncestorDead [1,14,15,13,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,15,13,2,7,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead007 : SevenAncestorDead [1,14,15,13,2,7,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,15,13,2,7,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead008 : SevenAncestorDead [1,14,15,13,3,11,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,15,13,3,11,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead009 : SevenAncestorDead [1,14,15,13,3,12,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,15,13,3,12,6] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead010 : SevenAncestorDead [1,17,4,5,0,5,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,0,5,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead011 : SevenAncestorDead [1,17,4,5,0,5,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,0,5,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead012 : SevenAncestorDead [1,17,4,5,0,5,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,0,5,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead013 : SevenAncestorDead [1,17,4,5,1,7,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,1,7,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead014 : SevenAncestorDead [1,17,4,5,1,7,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,1,7,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead015 : SevenAncestorDead [1,17,4,5,1,7,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,1,7,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead016 : SevenAncestorDead [1,17,4,5,1,7,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,1,7,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead017 : SevenAncestorDead [1,17,4,5,1,7,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,1,7,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead018 : SevenAncestorDead [1,17,4,5,1,8,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,5,1,8,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead019 : SevenAncestorDead [1,17,4,6,3,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,14,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead020 : SevenAncestorDead [1,17,4,6,3,17,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,17,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead021 : SevenAncestorDead [1,17,4,6,3,17,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,17,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead022 : SevenAncestorDead [1,17,4,6,3,18,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,18,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead023 : SevenAncestorDead [1,17,4,6,3,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,9,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead024 : SevenAncestorDead [1,17,5,8,12,11,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,5,8,12,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead025 : SevenAncestorDead [1,17,5,8,13,14,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,5,8,13,14,6] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead026 : SevenAncestorDead [1,17,5,8,13,15,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,5,8,13,15,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead027 : SevenAncestorDead [1,17,5,8,13,15,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,5,8,13,15,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead028 : SevenAncestorDead [1,17,5,8,13,16,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,5,8,13,16,16] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead029 : SevenAncestorDead [1,17,9,4,10,4,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,10,4,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead030 : SevenAncestorDead [1,17,9,4,10,4,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,10,4,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead031 : SevenAncestorDead [1,17,9,4,10,4,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,10,4,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

theorem seven_chunk00_rows_dead :
    SevenAncestorDead [1,14,14,10,13,11,18] ∧
    SevenAncestorDead [1,14,14,10,13,13,1] ∧
    SevenAncestorDead [1,14,14,9,11,2,1] ∧
    SevenAncestorDead [1,14,14,9,11,2,2] ∧
    SevenAncestorDead [1,14,14,9,11,3,4] ∧
    SevenAncestorDead [1,14,15,13,2,4,18] ∧
    SevenAncestorDead [1,14,15,13,2,7,8] ∧
    SevenAncestorDead [1,14,15,13,2,7,9] ∧
    SevenAncestorDead [1,14,15,13,3,11,1] ∧
    SevenAncestorDead [1,14,15,13,3,12,6] ∧
    SevenAncestorDead [1,17,4,5,0,5,0] ∧
    SevenAncestorDead [1,17,4,5,0,5,2] ∧
    SevenAncestorDead [1,17,4,5,0,5,4] ∧
    SevenAncestorDead [1,17,4,5,1,7,10] ∧
    SevenAncestorDead [1,17,4,5,1,7,11] ∧
    SevenAncestorDead [1,17,4,5,1,7,12] ∧
    SevenAncestorDead [1,17,4,5,1,7,14] ∧
    SevenAncestorDead [1,17,4,5,1,7,9] ∧
    SevenAncestorDead [1,17,4,5,1,8,14] ∧
    SevenAncestorDead [1,17,4,6,3,14,18] ∧
    SevenAncestorDead [1,17,4,6,3,17,7] ∧
    SevenAncestorDead [1,17,4,6,3,17,8] ∧
    SevenAncestorDead [1,17,4,6,3,18,11] ∧
    SevenAncestorDead [1,17,4,6,3,9,18] ∧
    SevenAncestorDead [1,17,5,8,12,11,18] ∧
    SevenAncestorDead [1,17,5,8,13,14,6] ∧
    SevenAncestorDead [1,17,5,8,13,15,11] ∧
    SevenAncestorDead [1,17,5,8,13,15,14] ∧
    SevenAncestorDead [1,17,5,8,13,16,16] ∧
    SevenAncestorDead [1,17,9,4,10,4,10] ∧
    SevenAncestorDead [1,17,9,4,10,4,12] ∧
    SevenAncestorDead [1,17,9,4,10,4,14] ∧ True := by
  exact ⟨seven_dead000,seven_dead001,seven_dead002,seven_dead003,seven_dead004,seven_dead005,seven_dead006,seven_dead007,seven_dead008,seven_dead009,seven_dead010,seven_dead011,seven_dead012,seven_dead013,seven_dead014,seven_dead015,seven_dead016,seven_dead017,seven_dead018,seven_dead019,seven_dead020,seven_dead021,seven_dead022,seven_dead023,seven_dead024,seven_dead025,seven_dead026,seven_dead027,seven_dead028,seven_dead029,seven_dead030,seven_dead031,True.intro⟩

#print axioms seven_chunk00_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
