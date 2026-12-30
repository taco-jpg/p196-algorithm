import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk02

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

private theorem seven_dead096 : SevenAncestorDead [3,14,11,17,5,4,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,17,5,4,17] = [[1,17,5,8,12,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead097 : SevenAncestorDead [3,14,11,17,7,12,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,17,7,12,4] = [[1,17,5,8,13,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead098 : SevenAncestorDead [3,14,11,17,7,12,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,17,7,12,9] = [[1,17,5,8,13,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead099 : SevenAncestorDead [3,14,11,17,7,14,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,17,7,14,13] = [[1,17,5,8,13,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead100 : SevenAncestorDead [3,14,11,17,7,9,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,17,7,9,14] = [[1,17,5,8,13,14,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead101 : SevenAncestorDead [3,14,9,10,0,10,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,0,10,1] = [[1,17,4,5,0,5,0],[1,17,9,4,10,4,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead102 : SevenAncestorDead [3,14,9,10,0,10,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,0,10,4] = [[1,17,4,5,0,5,2],[1,17,9,4,10,4,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead103 : SevenAncestorDead [3,14,9,10,0,10,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,0,10,9] = [[1,17,4,5,0,5,4],[1,17,9,4,10,4,9],[1,17,9,4,10,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead104 : SevenAncestorDead [3,14,9,10,2,15,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,2,15,1] = [[1,17,4,5,1,7,10],[1,17,9,4,11,7,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.1

private theorem seven_dead105 : SevenAncestorDead [3,14,9,10,2,15,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,2,15,3] = [[1,17,4,5,1,7,11],[1,17,9,4,11,7,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.1

private theorem seven_dead106 : SevenAncestorDead [3,14,9,10,2,15,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,2,15,4] = [[1,17,4,5,1,7,12],[1,17,9,4,11,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.1

private theorem seven_dead107 : SevenAncestorDead [3,14,9,10,2,15,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,2,15,9] = [[1,17,4,5,1,7,9],[1,17,4,5,1,7,14],[1,17,9,4,11,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.1

private theorem seven_dead108 : SevenAncestorDead [3,14,9,10,2,17,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,10,2,17,8] = [[1,17,4,5,1,8,14],[1,17,9,4,11,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.1

private theorem seven_dead109 : SevenAncestorDead [3,14,9,12,7,14,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,7,14,16] = [[1,17,4,6,3,17,7],[1,17,9,5,13,16,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.1

private theorem seven_dead110 : SevenAncestorDead [3,14,9,12,7,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,7,14,18] = [[1,17,4,6,3,17,8],[1,17,9,5,13,16,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.1

private theorem seven_dead111 : SevenAncestorDead [3,14,9,12,7,17,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,7,17,3] = [[1,17,4,6,3,18,11],[1,17,9,5,13,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead112 : SevenAncestorDead [3,14,9,12,7,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,7,9,17] = [[1,17,4,6,3,9,18],[1,17,4,6,3,14,18],[1,17,9,5,13,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.1

private theorem seven_dead113 : SevenAncestorDead [3,9,10,0,3,5,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,0,3,5,2] = [[1,14,14,9,11,2,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.1

private theorem seven_dead114 : SevenAncestorDead [3,9,10,0,3,5,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,0,3,5,4] = [[1,14,14,9,11,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.1

private theorem seven_dead115 : SevenAncestorDead [3,9,10,0,3,7,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,0,3,7,9] = [[1,14,14,9,11,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk00_rows_dead.2.2.2.2.1

private theorem seven_dead116 : SevenAncestorDead [3,9,10,2,8,4,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,2,8,4,17] = [[1,9,15,0,14,1,18],[1,14,14,10,13,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.1

private theorem seven_dead117 : SevenAncestorDead [3,9,10,2,8,7,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,2,8,7,4] = [[1,9,15,0,14,3,2],[1,14,14,10,13,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.1
    · exact seven_chunk00_rows_dead.2.1

private theorem seven_dead118 : SevenAncestorDead [3,9,12,7,5,14,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,7,5,14,16] = [[1,9,16,3,2,17,7],[1,14,15,13,2,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.1

private theorem seven_dead119 : SevenAncestorDead [3,9,12,7,5,14,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,7,5,14,18] = [[1,9,16,3,2,17,8],[1,14,15,13,2,7,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.1

private theorem seven_dead120 : SevenAncestorDead [3,9,12,7,5,9,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,7,5,9,17] = [[1,9,16,3,2,9,18],[1,9,16,3,2,14,18],[1,14,15,13,2,4,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.1

private theorem seven_dead121 : SevenAncestorDead [3,9,12,7,8,2,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,7,8,2,4] = [[1,9,16,3,4,1,2],[1,14,15,13,3,11,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.1

private theorem seven_dead122 : SevenAncestorDead [3,9,12,7,8,4,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,7,8,4,14] = [[1,9,16,3,4,2,7],[1,14,15,13,3,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.1
    · exact seven_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead123 : SevenAncestorDead [5,14,4,2,16,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,4,4] = [[2,17,1,11,7,12,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead124 : SevenAncestorDead [5,14,4,2,16,4,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,4,5] = [[2,17,1,11,7,12,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead125 : SevenAncestorDead [5,14,4,2,16,4,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,4,6] = [[2,17,1,11,7,12,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead126 : SevenAncestorDead [5,14,4,2,16,4,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,4,7] = [[2,17,1,11,7,12,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead127 : SevenAncestorDead [5,14,4,2,16,4,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,16,4,8] = [[2,17,1,11,7,12,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem seven_chunk03_rows_dead :
    SevenAncestorDead [3,14,11,17,5,4,17] ∧
    SevenAncestorDead [3,14,11,17,7,12,4] ∧
    SevenAncestorDead [3,14,11,17,7,12,9] ∧
    SevenAncestorDead [3,14,11,17,7,14,13] ∧
    SevenAncestorDead [3,14,11,17,7,9,14] ∧
    SevenAncestorDead [3,14,9,10,0,10,1] ∧
    SevenAncestorDead [3,14,9,10,0,10,4] ∧
    SevenAncestorDead [3,14,9,10,0,10,9] ∧
    SevenAncestorDead [3,14,9,10,2,15,1] ∧
    SevenAncestorDead [3,14,9,10,2,15,3] ∧
    SevenAncestorDead [3,14,9,10,2,15,4] ∧
    SevenAncestorDead [3,14,9,10,2,15,9] ∧
    SevenAncestorDead [3,14,9,10,2,17,8] ∧
    SevenAncestorDead [3,14,9,12,7,14,16] ∧
    SevenAncestorDead [3,14,9,12,7,14,18] ∧
    SevenAncestorDead [3,14,9,12,7,17,3] ∧
    SevenAncestorDead [3,14,9,12,7,9,17] ∧
    SevenAncestorDead [3,9,10,0,3,5,2] ∧
    SevenAncestorDead [3,9,10,0,3,5,4] ∧
    SevenAncestorDead [3,9,10,0,3,7,9] ∧
    SevenAncestorDead [3,9,10,2,8,4,17] ∧
    SevenAncestorDead [3,9,10,2,8,7,4] ∧
    SevenAncestorDead [3,9,12,7,5,14,16] ∧
    SevenAncestorDead [3,9,12,7,5,14,18] ∧
    SevenAncestorDead [3,9,12,7,5,9,17] ∧
    SevenAncestorDead [3,9,12,7,8,2,4] ∧
    SevenAncestorDead [3,9,12,7,8,4,14] ∧
    SevenAncestorDead [5,14,4,2,16,4,4] ∧
    SevenAncestorDead [5,14,4,2,16,4,5] ∧
    SevenAncestorDead [5,14,4,2,16,4,6] ∧
    SevenAncestorDead [5,14,4,2,16,4,7] ∧
    SevenAncestorDead [5,14,4,2,16,4,8] ∧ True := by
  exact ⟨seven_dead096,seven_dead097,seven_dead098,seven_dead099,seven_dead100,seven_dead101,seven_dead102,seven_dead103,seven_dead104,seven_dead105,seven_dead106,seven_dead107,seven_dead108,seven_dead109,seven_dead110,seven_dead111,seven_dead112,seven_dead113,seven_dead114,seven_dead115,seven_dead116,seven_dead117,seven_dead118,seven_dead119,seven_dead120,seven_dead121,seven_dead122,seven_dead123,seven_dead124,seven_dead125,seven_dead126,seven_dead127,True.intro⟩

#print axioms seven_chunk03_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
