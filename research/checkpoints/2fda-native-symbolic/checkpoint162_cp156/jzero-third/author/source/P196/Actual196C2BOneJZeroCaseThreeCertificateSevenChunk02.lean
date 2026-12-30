import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk01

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

private theorem seven_dead064 : SevenAncestorDead [1,9,15,0,14,3,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,15,0,14,3,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead065 : SevenAncestorDead [1,9,16,3,2,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,16,3,2,14,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead066 : SevenAncestorDead [1,9,16,3,2,17,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,16,3,2,17,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead067 : SevenAncestorDead [1,9,16,3,2,17,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,16,3,2,17,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead068 : SevenAncestorDead [1,9,16,3,2,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,16,3,2,9,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead069 : SevenAncestorDead [1,9,16,3,4,1,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,16,3,4,1,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead070 : SevenAncestorDead [1,9,16,3,4,2,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,16,3,4,2,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead071 : SevenAncestorDead [14,18,0,11,4,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,11,4,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead072 : SevenAncestorDead [14,18,0,11,4,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,11,4,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead073 : SevenAncestorDead [14,18,9,11,13,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,11,13,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead074 : SevenAncestorDead [14,18,9,11,13,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,11,13,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead075 : SevenAncestorDead [3,9,10,0,1,0,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,0,1,0,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead076 : SevenAncestorDead [3,9,10,0,1,0,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,0,1,0,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead077 : SevenAncestorDead [2,17,1,11,7,12,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,12,1] = [[1,8,10,15,3,6,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead078 : SevenAncestorDead [2,17,1,11,7,12,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,12,2] = [[1,8,10,15,3,6,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead079 : SevenAncestorDead [2,17,1,11,7,12,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,12,3] = [[1,8,10,15,3,6,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead080 : SevenAncestorDead [2,17,1,11,7,14,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,14,11] = [[1,8,10,15,3,7,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead081 : SevenAncestorDead [2,17,1,11,7,14,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,14,12] = [[1,8,10,15,3,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead082 : SevenAncestorDead [2,17,1,11,7,14,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,14,13] = [[1,8,10,15,3,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead083 : SevenAncestorDead [2,17,1,11,7,14,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,14,14] = [[1,8,10,15,3,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead084 : SevenAncestorDead [2,17,1,11,7,9,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,9,12] = [[1,8,10,15,3,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead085 : SevenAncestorDead [2,17,1,11,7,9,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,9,13] = [[1,8,10,15,3,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead086 : SevenAncestorDead [2,17,1,11,7,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,9,14] = [[1,8,10,15,3,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead087 : SevenAncestorDead [2,17,1,11,7,9,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,7,9,9] = [[1,8,10,15,3,4,9],[1,8,10,15,3,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead088 : SevenAncestorDead [2,17,4,1,3,2,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,3,2,4] = [[1,8,12,0,1,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead089 : SevenAncestorDead [2,17,4,1,3,2,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,3,2,7] = [[1,8,12,0,1,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead090 : SevenAncestorDead [2,17,4,1,3,2,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,3,2,8] = [[1,8,12,0,1,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead091 : SevenAncestorDead [2,17,4,1,3,2,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,3,2,9] = [[1,8,12,0,1,11,4],[1,8,12,0,1,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead092 : SevenAncestorDead [2,17,9,0,13,1,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,9,0,13,1,14] = [[1,8,9,10,6,0,17],[1,8,14,9,16,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead093 : SevenAncestorDead [2,17,9,0,13,1,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,9,0,13,1,17] = [[1,8,9,10,6,0,18],[1,8,14,9,16,0,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead094 : SevenAncestorDead [2,17,9,0,13,1,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,9,0,13,1,18] = [[1,8,14,9,16,0,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead095 : SevenAncestorDead [2,17,9,0,13,1,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,9,0,13,1,9] = [[1,8,9,10,6,0,9],[1,8,9,10,6,0,14],[1,8,14,9,16,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem seven_chunk02_rows_dead :
    SevenAncestorDead [1,9,15,0,14,3,2] ∧
    SevenAncestorDead [1,9,16,3,2,14,18] ∧
    SevenAncestorDead [1,9,16,3,2,17,7] ∧
    SevenAncestorDead [1,9,16,3,2,17,8] ∧
    SevenAncestorDead [1,9,16,3,2,9,18] ∧
    SevenAncestorDead [1,9,16,3,4,1,2] ∧
    SevenAncestorDead [1,9,16,3,4,2,7] ∧
    SevenAncestorDead [14,18,0,11,4,0,18] ∧
    SevenAncestorDead [14,18,0,11,4,0,9] ∧
    SevenAncestorDead [14,18,9,11,13,0,18] ∧
    SevenAncestorDead [14,18,9,11,13,0,9] ∧
    SevenAncestorDead [3,9,10,0,1,0,2] ∧
    SevenAncestorDead [3,9,10,0,1,0,4] ∧
    SevenAncestorDead [2,17,1,11,7,12,1] ∧
    SevenAncestorDead [2,17,1,11,7,12,2] ∧
    SevenAncestorDead [2,17,1,11,7,12,3] ∧
    SevenAncestorDead [2,17,1,11,7,14,11] ∧
    SevenAncestorDead [2,17,1,11,7,14,12] ∧
    SevenAncestorDead [2,17,1,11,7,14,13] ∧
    SevenAncestorDead [2,17,1,11,7,14,14] ∧
    SevenAncestorDead [2,17,1,11,7,9,12] ∧
    SevenAncestorDead [2,17,1,11,7,9,13] ∧
    SevenAncestorDead [2,17,1,11,7,9,14] ∧
    SevenAncestorDead [2,17,1,11,7,9,9] ∧
    SevenAncestorDead [2,17,4,1,3,2,4] ∧
    SevenAncestorDead [2,17,4,1,3,2,7] ∧
    SevenAncestorDead [2,17,4,1,3,2,8] ∧
    SevenAncestorDead [2,17,4,1,3,2,9] ∧
    SevenAncestorDead [2,17,9,0,13,1,14] ∧
    SevenAncestorDead [2,17,9,0,13,1,17] ∧
    SevenAncestorDead [2,17,9,0,13,1,18] ∧
    SevenAncestorDead [2,17,9,0,13,1,9] ∧ True := by
  exact ⟨seven_dead064,seven_dead065,seven_dead066,seven_dead067,seven_dead068,seven_dead069,seven_dead070,seven_dead071,seven_dead072,seven_dead073,seven_dead074,seven_dead075,seven_dead076,seven_dead077,seven_dead078,seven_dead079,seven_dead080,seven_dead081,seven_dead082,seven_dead083,seven_dead084,seven_dead085,seven_dead086,seven_dead087,seven_dead088,seven_dead089,seven_dead090,seven_dead091,seven_dead092,seven_dead093,seven_dead094,seven_dead095,True.intro⟩

#print axioms seven_chunk02_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
