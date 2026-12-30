import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk03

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

private theorem dead128 : SevenAncestorDead [2,18,14,11,17,6,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,17,6,4] = [[1,9,7,5,18,12,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead129 : SevenAncestorDead [2,18,14,11,17,8,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,17,8,6] = [[1,9,7,5,18,13,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.1

private theorem dead130 : SevenAncestorDead [2,18,14,11,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,17,8,9] = [[1,9,7,5,18,13,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.1

private theorem dead131 : SevenAncestorDead [2,18,16,14,9,16,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,9,16,6] = [[1,9,8,7,4,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.1

private theorem dead132 : SevenAncestorDead [2,18,16,14,9,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,9,16,8] = [[1,9,8,7,4,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.1

private theorem dead133 : SevenAncestorDead [2,18,16,14,12,1,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,12,1,7] = [[1,9,8,7,6,0,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.1

private theorem dead134 : SevenAncestorDead [2,18,16,14,12,1,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,12,1,9] = [[1,9,8,7,6,0,9],[1,9,8,7,6,0,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.1

private theorem dead135 : SevenAncestorDead [2,18,16,14,12,3,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,12,3,12] = [[1,9,8,7,6,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.1

private theorem dead136 : SevenAncestorDead [2,18,16,14,12,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,14,12,3,14] = [[1,9,8,7,6,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead137 : SevenAncestorDead [2,18,16,16,14,16,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,14,16,1] = [[1,9,8,8,7,8,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead138 : SevenAncestorDead [2,18,16,16,14,16,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,14,16,3] = [[1,9,8,8,7,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead139 : SevenAncestorDead [2,18,16,16,14,18,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,14,18,6] = [[1,9,8,8,7,9,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead140 : SevenAncestorDead [2,18,16,16,14,18,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,14,18,8] = [[1,9,8,8,7,9,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead141 : SevenAncestorDead [2,18,16,16,17,1,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,17,1,2] = [[1,9,8,8,8,10,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead142 : SevenAncestorDead [2,18,16,16,17,1,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,17,1,4] = [[1,9,8,8,8,10,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead143 : SevenAncestorDead [2,18,16,16,17,3,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,17,3,7] = [[1,9,8,8,8,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead144 : SevenAncestorDead [2,18,16,16,17,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,16,16,17,3,9] = [[1,9,8,8,8,11,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead145 : SevenAncestorDead [11,6,1,10,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,2,7,8] = [[5,13,0,5,1,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead146 : SevenAncestorDead [11,6,1,10,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,2,16,8] = [[5,13,0,5,1,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead147 : SevenAncestorDead [11,6,1,10,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,2,16,17] = [[5,13,0,5,1,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead148 : SevenAncestorDead [11,6,10,1,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,2,16,8] = [[5,13,4,10,10,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead149 : SevenAncestorDead [11,6,10,1,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,2,16,17] = [[5,13,4,10,10,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead150 : SevenAncestorDead [11,15,10,1,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,2,16,8] = [[5,17,14,10,0,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead151 : SevenAncestorDead [11,15,10,1,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,2,16,17] = [[5,17,14,10,0,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead152 : SevenAncestorDead [5,13,0,0,11,3,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,11,3,4] = [[2,16,9,9,15,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead153 : SevenAncestorDead [5,13,0,0,11,3,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,11,3,8] = [[2,16,9,9,15,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.1

private theorem dead154 : SevenAncestorDead [5,13,0,0,11,7,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,11,7,14] = [[2,16,9,9,15,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.1

private theorem dead155 : SevenAncestorDead [5,13,0,0,11,7,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,11,7,18] = [[2,16,9,9,15,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.1

private theorem dead156 : SevenAncestorDead [5,13,0,0,15,13,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,15,13,3] = [[2,16,9,9,17,6,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.1

private theorem dead157 : SevenAncestorDead [5,13,0,0,15,13,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,15,13,8] = [[2,16,9,9,17,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.1

private theorem dead158 : SevenAncestorDead [5,13,0,0,15,17,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,15,17,13] = [[2,16,9,9,17,8,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.1

private theorem dead159 : SevenAncestorDead [5,13,0,0,15,17,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,0,15,17,18] = [[2,16,9,9,17,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.1

theorem chunk04_rows_dead :
    SevenAncestorDead [2,18,14,11,17,6,4] ∧
    SevenAncestorDead [2,18,14,11,17,8,6] ∧
    SevenAncestorDead [2,18,14,11,17,8,9] ∧
    SevenAncestorDead [2,18,16,14,9,16,6] ∧
    SevenAncestorDead [2,18,16,14,9,16,8] ∧
    SevenAncestorDead [2,18,16,14,12,1,7] ∧
    SevenAncestorDead [2,18,16,14,12,1,9] ∧
    SevenAncestorDead [2,18,16,14,12,3,12] ∧
    SevenAncestorDead [2,18,16,14,12,3,14] ∧
    SevenAncestorDead [2,18,16,16,14,16,1] ∧
    SevenAncestorDead [2,18,16,16,14,16,3] ∧
    SevenAncestorDead [2,18,16,16,14,18,6] ∧
    SevenAncestorDead [2,18,16,16,14,18,8] ∧
    SevenAncestorDead [2,18,16,16,17,1,2] ∧
    SevenAncestorDead [2,18,16,16,17,1,4] ∧
    SevenAncestorDead [2,18,16,16,17,3,7] ∧
    SevenAncestorDead [2,18,16,16,17,3,9] ∧
    SevenAncestorDead [11,6,1,10,2,7,8] ∧
    SevenAncestorDead [11,6,1,10,2,16,8] ∧
    SevenAncestorDead [11,6,1,10,2,16,17] ∧
    SevenAncestorDead [11,6,10,1,2,16,8] ∧
    SevenAncestorDead [11,6,10,1,2,16,17] ∧
    SevenAncestorDead [11,15,10,1,2,16,8] ∧
    SevenAncestorDead [11,15,10,1,2,16,17] ∧
    SevenAncestorDead [5,13,0,0,11,3,4] ∧
    SevenAncestorDead [5,13,0,0,11,3,8] ∧
    SevenAncestorDead [5,13,0,0,11,7,14] ∧
    SevenAncestorDead [5,13,0,0,11,7,18] ∧
    SevenAncestorDead [5,13,0,0,15,13,3] ∧
    SevenAncestorDead [5,13,0,0,15,13,8] ∧
    SevenAncestorDead [5,13,0,0,15,17,13] ∧
    SevenAncestorDead [5,13,0,0,15,17,18] ∧ True := by
  exact ⟨dead128,dead129,dead130,dead131,dead132,dead133,dead134,dead135,dead136,dead137,dead138,dead139,dead140,dead141,dead142,dead143,dead144,dead145,dead146,dead147,dead148,dead149,dead150,dead151,dead152,dead153,dead154,dead155,dead156,dead157,dead158,dead159,True.intro⟩

#print axioms chunk04_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
