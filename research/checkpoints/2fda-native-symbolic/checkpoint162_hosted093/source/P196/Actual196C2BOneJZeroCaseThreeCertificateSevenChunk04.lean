import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk03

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

private theorem seven_dead128 : SevenAncestorDead [5,14,4,2,16,9,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,9,4] = [[2,17,1,11,7,9,12],[2,17,1,11,7,14,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead129 : SevenAncestorDead [5,14,4,2,16,9,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,9,5] = [[2,17,1,11,7,9,12],[2,17,1,11,7,14,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead130 : SevenAncestorDead [5,14,4,2,16,9,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,9,6] = [[2,17,1,11,7,9,13],[2,17,1,11,7,14,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead131 : SevenAncestorDead [5,14,4,2,16,9,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,9,7] = [[2,17,1,11,7,9,13],[2,17,1,11,7,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead132 : SevenAncestorDead [5,14,4,2,16,9,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,9,8] = [[2,17,1,11,7,9,14],[2,17,1,11,7,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead133 : SevenAncestorDead [5,14,4,2,16,9,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,9,9] = [[2,17,1,11,7,9,9],[2,17,1,11,7,9,14],[2,17,1,11,7,14,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead134 : SevenAncestorDead [5,14,9,2,6,4,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,4,14] = [[2,17,4,1,3,2,7],[2,17,9,0,13,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead135 : SevenAncestorDead [5,14,9,2,6,4,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,4,15] = [[2,17,4,1,3,2,7],[2,17,9,0,13,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead136 : SevenAncestorDead [5,14,9,2,6,4,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,4,16] = [[2,17,4,1,3,2,8],[2,17,9,0,13,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead137 : SevenAncestorDead [5,14,9,2,6,4,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,4,17] = [[2,17,4,1,3,2,8],[2,17,9,0,13,1,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead138 : SevenAncestorDead [5,14,9,2,6,4,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,4,18] = [[2,17,4,1,3,2,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead139 : SevenAncestorDead [7,9,0,1,2,0,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,1,2,0,4] = [[3,9,10,0,1,0,2],[3,14,9,10,0,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.1

private theorem seven_dead140 : SevenAncestorDead [7,9,0,1,2,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,1,2,0,9] = [[3,9,10,0,1,0,4],[3,14,9,10,0,10,4],[3,14,9,10,0,10,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.1

private theorem seven_dead141 : SevenAncestorDead [7,9,0,1,6,10,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,1,6,10,4] = [[3,9,10,0,3,5,2],[3,14,9,10,2,15,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.1

private theorem seven_dead142 : SevenAncestorDead [7,9,0,1,6,10,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,1,6,10,8] = [[3,9,10,0,3,5,4],[3,14,9,10,2,15,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead143 : SevenAncestorDead [7,9,0,1,6,10,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,1,6,10,9] = [[3,9,10,0,3,5,4],[3,14,9,10,2,15,4],[3,14,9,10,2,15,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead144 : SevenAncestorDead [7,9,0,1,6,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,1,6,14,18] = [[3,9,10,0,3,7,9],[3,14,9,10,2,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead145 : SevenAncestorDead [7,9,0,5,16,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,5,16,14,8] = [[3,9,10,2,8,7,4],[3,14,9,12,7,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead146 : SevenAncestorDead [7,9,0,5,16,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,5,16,9,14] = [[3,9,10,2,8,4,17],[3,14,9,12,7,9,17],[3,14,9,12,7,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead147 : SevenAncestorDead [7,9,0,5,16,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,5,16,9,18] = [[3,14,9,12,7,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead148 : SevenAncestorDead [7,9,4,15,11,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,15,11,9,14] = [[3,9,12,7,5,9,17],[3,9,12,7,5,14,16],[3,14,11,17,5,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.1

private theorem seven_dead149 : SevenAncestorDead [7,9,4,15,11,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,15,11,9,18] = [[3,9,12,7,5,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead150 : SevenAncestorDead [7,9,4,15,16,4,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,15,16,4,9] = [[3,9,12,7,8,2,4],[3,14,11,17,7,12,4],[3,14,11,17,7,12,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.1
    · exact seven_chunk03_rows_dead.2.2.1

private theorem seven_dead151 : SevenAncestorDead [7,9,4,15,16,9,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,15,16,9,8] = [[3,9,12,7,8,4,14],[3,14,11,17,7,9,14],[3,14,11,17,7,14,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.2.1
    · exact seven_chunk03_rows_dead.2.2.2.1

private theorem seven_dead152 : SevenAncestorDead [11,8,9,5,12,9,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,10] = [[5,14,4,2,16,4,5],[5,14,4,2,16,9,4],[5,14,9,2,6,4,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead128
    · exact seven_dead135

private theorem seven_dead153 : SevenAncestorDead [11,8,9,5,12,9,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,11] = [[5,14,4,2,16,4,5],[5,14,4,2,16,9,5],[5,14,9,2,6,4,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead129
    · exact seven_dead135

private theorem seven_dead154 : SevenAncestorDead [11,8,9,5,12,9,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,12] = [[5,14,4,2,16,4,6],[5,14,4,2,16,9,5],[5,14,9,2,6,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead129
    · exact seven_dead136

private theorem seven_dead155 : SevenAncestorDead [11,8,9,5,12,9,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,13] = [[5,14,4,2,16,4,6],[5,14,4,2,16,9,6],[5,14,9,2,6,4,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead130
    · exact seven_dead136

private theorem seven_dead156 : SevenAncestorDead [11,8,9,5,12,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,14] = [[5,14,4,2,16,4,7],[5,14,4,2,16,9,6],[5,14,9,2,6,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead130
    · exact seven_dead137

private theorem seven_dead157 : SevenAncestorDead [11,8,9,5,12,9,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,15] = [[5,14,4,2,16,4,7],[5,14,4,2,16,9,7],[5,14,9,2,6,4,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead131
    · exact seven_dead137

private theorem seven_dead158 : SevenAncestorDead [11,8,9,5,12,9,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,16] = [[5,14,4,2,16,4,8],[5,14,4,2,16,9,7],[5,14,9,2,6,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead131
    · exact seven_dead138

private theorem seven_dead159 : SevenAncestorDead [11,8,9,5,12,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,17] = [[5,14,4,2,16,4,8],[5,14,4,2,16,9,8],[5,14,9,2,6,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead132
    · exact seven_dead138

theorem seven_chunk04_rows_dead :
    SevenAncestorDead [5,14,4,2,16,9,4] ∧
    SevenAncestorDead [5,14,4,2,16,9,5] ∧
    SevenAncestorDead [5,14,4,2,16,9,6] ∧
    SevenAncestorDead [5,14,4,2,16,9,7] ∧
    SevenAncestorDead [5,14,4,2,16,9,8] ∧
    SevenAncestorDead [5,14,4,2,16,9,9] ∧
    SevenAncestorDead [5,14,9,2,6,4,14] ∧
    SevenAncestorDead [5,14,9,2,6,4,15] ∧
    SevenAncestorDead [5,14,9,2,6,4,16] ∧
    SevenAncestorDead [5,14,9,2,6,4,17] ∧
    SevenAncestorDead [5,14,9,2,6,4,18] ∧
    SevenAncestorDead [7,9,0,1,2,0,4] ∧
    SevenAncestorDead [7,9,0,1,2,0,9] ∧
    SevenAncestorDead [7,9,0,1,6,10,4] ∧
    SevenAncestorDead [7,9,0,1,6,10,8] ∧
    SevenAncestorDead [7,9,0,1,6,10,9] ∧
    SevenAncestorDead [7,9,0,1,6,14,18] ∧
    SevenAncestorDead [7,9,0,5,16,14,8] ∧
    SevenAncestorDead [7,9,0,5,16,9,14] ∧
    SevenAncestorDead [7,9,0,5,16,9,18] ∧
    SevenAncestorDead [7,9,4,15,11,9,14] ∧
    SevenAncestorDead [7,9,4,15,11,9,18] ∧
    SevenAncestorDead [7,9,4,15,16,4,9] ∧
    SevenAncestorDead [7,9,4,15,16,9,8] ∧
    SevenAncestorDead [11,8,9,5,12,9,10] ∧
    SevenAncestorDead [11,8,9,5,12,9,11] ∧
    SevenAncestorDead [11,8,9,5,12,9,12] ∧
    SevenAncestorDead [11,8,9,5,12,9,13] ∧
    SevenAncestorDead [11,8,9,5,12,9,14] ∧
    SevenAncestorDead [11,8,9,5,12,9,15] ∧
    SevenAncestorDead [11,8,9,5,12,9,16] ∧
    SevenAncestorDead [11,8,9,5,12,9,17] ∧ True := by
  exact ⟨seven_dead128,seven_dead129,seven_dead130,seven_dead131,seven_dead132,seven_dead133,seven_dead134,seven_dead135,seven_dead136,seven_dead137,seven_dead138,seven_dead139,seven_dead140,seven_dead141,seven_dead142,seven_dead143,seven_dead144,seven_dead145,seven_dead146,seven_dead147,seven_dead148,seven_dead149,seven_dead150,seven_dead151,seven_dead152,seven_dead153,seven_dead154,seven_dead155,seven_dead156,seven_dead157,seven_dead158,seven_dead159,True.intro⟩

#print axioms seven_chunk04_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
