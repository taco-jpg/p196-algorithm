import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk01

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

private theorem dead064 : SevenAncestorDead [1,9,7,5,18,13,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,18,13,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead065 : SevenAncestorDead [1,9,7,5,18,13,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,18,13,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead066 : SevenAncestorDead [1,9,8,7,4,18,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,4,18,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead067 : SevenAncestorDead [1,9,8,7,4,18,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,4,18,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead068 : SevenAncestorDead [1,9,8,7,6,0,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,6,0,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead069 : SevenAncestorDead [1,9,8,7,6,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,6,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead070 : SevenAncestorDead [1,9,8,7,6,0,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,6,0,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead071 : SevenAncestorDead [1,9,8,7,6,1,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,6,1,16] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead072 : SevenAncestorDead [1,9,8,7,6,1,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,7,6,1,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead073 : SevenAncestorDead [1,9,8,8,7,8,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,7,8,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead074 : SevenAncestorDead [1,9,8,8,7,8,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,7,8,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead075 : SevenAncestorDead [1,9,8,8,7,9,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,7,9,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead076 : SevenAncestorDead [1,9,8,8,7,9,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,7,9,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead077 : SevenAncestorDead [1,9,8,8,8,10,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,8,10,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead078 : SevenAncestorDead [1,9,8,8,8,10,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,8,10,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead079 : SevenAncestorDead [1,9,8,8,8,11,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,8,11,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead080 : SevenAncestorDead [1,9,8,8,8,11,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,8,8,8,11,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead081 : SevenAncestorDead [11,6,1,10,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,2,7,17] = [[5,13,0,5,1,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.1

private theorem dead082 : SevenAncestorDead [11,6,1,10,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,11,7,17] = [[5,13,0,5,5,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.1

private theorem dead083 : SevenAncestorDead [11,6,10,10,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,2,7,8] = [[5,13,4,15,0,13,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.1

private theorem dead084 : SevenAncestorDead [11,6,10,10,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,2,7,17] = [[5,13,4,15,0,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.1

private theorem dead085 : SevenAncestorDead [11,6,10,10,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,2,16,8] = [[5,13,4,15,0,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.1

private theorem dead086 : SevenAncestorDead [11,6,10,10,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,2,16,17] = [[5,13,4,15,0,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.1

private theorem dead087 : SevenAncestorDead [11,6,10,10,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,11,7,17] = [[5,13,4,15,5,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.1

private theorem dead088 : SevenAncestorDead [5,13,0,5,1,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,1,3,14] = [[2,16,9,12,0,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead089 : SevenAncestorDead [5,13,0,5,1,8,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,1,8,4] = [[2,16,9,12,0,4,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead090 : SevenAncestorDead [5,13,0,5,1,8,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,1,8,8] = [[2,16,9,12,0,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead091 : SevenAncestorDead [5,13,4,10,10,17,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,10,17,13] = [[2,16,11,14,14,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead092 : SevenAncestorDead [5,13,4,10,10,17,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,10,17,18] = [[2,16,11,14,14,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead093 : SevenAncestorDead [5,17,14,10,0,18,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,0,18,3] = [[2,18,16,14,9,18,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead094 : SevenAncestorDead [5,17,14,10,0,18,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,0,18,8] = [[2,18,16,14,9,18,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead095 : SevenAncestorDead [2,16,9,9,15,1,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,15,1,2] = [[1,8,4,9,17,10,0],[1,8,4,14,17,0,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chunk02_rows_dead :
    SevenAncestorDead [1,9,7,5,18,13,12] ∧
    SevenAncestorDead [1,9,7,5,18,13,14] ∧
    SevenAncestorDead [1,9,8,7,4,18,2] ∧
    SevenAncestorDead [1,9,8,7,4,18,3] ∧
    SevenAncestorDead [1,9,8,7,6,0,13] ∧
    SevenAncestorDead [1,9,8,7,6,0,9] ∧
    SevenAncestorDead [1,9,8,7,6,0,14] ∧
    SevenAncestorDead [1,9,8,7,6,1,16] ∧
    SevenAncestorDead [1,9,8,7,6,1,17] ∧
    SevenAncestorDead [1,9,8,8,7,8,0] ∧
    SevenAncestorDead [1,9,8,8,7,8,1] ∧
    SevenAncestorDead [1,9,8,8,7,9,3] ∧
    SevenAncestorDead [1,9,8,8,7,9,4] ∧
    SevenAncestorDead [1,9,8,8,8,10,10] ∧
    SevenAncestorDead [1,9,8,8,8,10,11] ∧
    SevenAncestorDead [1,9,8,8,8,11,13] ∧
    SevenAncestorDead [1,9,8,8,8,11,14] ∧
    SevenAncestorDead [11,6,1,10,2,7,17] ∧
    SevenAncestorDead [11,6,1,10,11,7,17] ∧
    SevenAncestorDead [11,6,10,10,2,7,8] ∧
    SevenAncestorDead [11,6,10,10,2,7,17] ∧
    SevenAncestorDead [11,6,10,10,2,16,8] ∧
    SevenAncestorDead [11,6,10,10,2,16,17] ∧
    SevenAncestorDead [11,6,10,10,11,7,17] ∧
    SevenAncestorDead [5,13,0,5,1,3,14] ∧
    SevenAncestorDead [5,13,0,5,1,8,4] ∧
    SevenAncestorDead [5,13,0,5,1,8,8] ∧
    SevenAncestorDead [5,13,4,10,10,17,13] ∧
    SevenAncestorDead [5,13,4,10,10,17,18] ∧
    SevenAncestorDead [5,17,14,10,0,18,3] ∧
    SevenAncestorDead [5,17,14,10,0,18,8] ∧
    SevenAncestorDead [2,16,9,9,15,1,2] ∧ True := by
  exact ⟨dead064,dead065,dead066,dead067,dead068,dead069,dead070,dead071,dead072,dead073,dead074,dead075,dead076,dead077,dead078,dead079,dead080,dead081,dead082,dead083,dead084,dead085,dead086,dead087,dead088,dead089,dead090,dead091,dead092,dead093,dead094,dead095,True.intro⟩

#print axioms chunk02_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
