import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk03

/-!
One ordered part of the saved first-zero terminal certificate.
The accepted SixAncestorDead framework is imported unchanged.
Each displayed predecessor equality is a new closed kernel obligation;
no inverse exploration is performed by this source.
-/
namespace Actual196C2BOneJZeroFirstZeroCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead128 : SixAncestorDead [10,3,13,9,14,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,9,14,11] = [[5,1,16,14,6,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead129 : SixAncestorDead [10,3,13,9,14,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,9,14,12] = [[5,1,16,14,6,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.1

private theorem dead130 : SixAncestorDead [10,3,13,9,15,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,9,15,13] = [[5,1,16,14,7,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.1

private theorem dead131 : SixAncestorDead [10,3,13,9,15,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,9,15,14] = [[5,1,16,14,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.1

private theorem dead132 : SixAncestorDead [10,3,13,9,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,9,15,4] = [[5,1,16,14,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.1

private theorem dead133 : SixAncestorDead [10,3,13,9,15,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,9,15,5] = [[5,1,16,14,7,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.1

private theorem dead134 : SixAncestorDead [11,8,9,5,0,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,0,9] = [[5,14,4,2,10,4],[5,14,4,2,10,9],[5,14,9,2,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead135 : SixAncestorDead [14,18,9,2,16,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,2,16,16] = [[7,9,4,11,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead136 : SixAncestorDead [14,18,9,2,16,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,2,16,7] = [[7,9,4,11,7,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead137 : SixAncestorDead [14,18,9,2,7,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,2,7,16] = [[7,9,4,11,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead138 : SixAncestorDead [14,18,9,2,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,2,7,7] = [[7,9,4,11,3,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead139 : SixAncestorDead [9,13,0,0,15,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,15,16] = [[4,16,9,9,17,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead140 : SixAncestorDead [9,13,0,0,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,15,17] = [[4,16,9,9,17,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead141 : SixAncestorDead [9,13,0,0,15,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,15,7] = [[4,16,9,9,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead142 : SixAncestorDead [9,13,0,0,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,15,8] = [[4,16,9,9,17,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead143 : SixAncestorDead [9,13,0,0,6,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,6,16] = [[4,16,9,9,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead144 : SixAncestorDead [9,13,0,0,6,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,6,17] = [[4,16,9,9,12,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead145 : SixAncestorDead [9,13,0,0,6,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,6,7] = [[4,16,9,9,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead146 : SixAncestorDead [9,13,0,0,6,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,6,8] = [[4,16,9,9,12,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead147 : SixAncestorDead [9,13,9,9,15,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,9,9,15,16] = [[4,16,14,4,7,18],[4,16,14,9,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead148 : SixAncestorDead [9,13,9,9,15,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,9,9,15,17] = [[4,16,14,4,7,18],[4,16,14,9,7,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead149 : SixAncestorDead [9,13,9,9,15,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,9,9,15,7] = [[4,16,14,4,7,13],[4,16,14,9,7,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead150 : SixAncestorDead [9,13,9,9,15,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,9,9,15,8] = [[4,16,14,4,7,14],[4,16,14,9,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead151 : SixAncestorDead [10,3,4,0,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,4,0,6,13] = [[9,13,0,0,6,7],[9,13,0,0,6,16],[9,13,0,0,15,7],[9,13,0,0,15,16],[9,13,9,9,15,7],[9,13,9,9,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead145
    · exact dead143
    · exact dead141
    · exact dead139
    · exact dead149
    · exact dead147

private theorem dead152 : SixAncestorDead [10,3,4,0,6,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,4,0,6,14] = [[9,13,0,0,6,8],[9,13,0,0,6,17],[9,13,0,0,15,8],[9,13,0,0,15,17],[9,13,9,9,15,8],[9,13,9,9,15,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dead146
    · exact dead144
    · exact dead142
    · exact dead140
    · exact dead150
    · exact dead148

private theorem dead153 : SixAncestorDead [5,14,8,12,9,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,12,9,14] = [[2,17,3,16,4,7],[2,17,3,16,9,6],[14,18,9,2,7,7],[14,18,9,2,7,16],[14,18,9,2,16,7],[14,18,9,2,16,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact chunk02_rows_dead.1
    · exact chunk02_rows_dead.2.1
    · exact dead138
    · exact dead137
    · exact dead136
    · exact dead135

private theorem dead154 : SixAncestorDead [11,8,18,5,0,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,5,0,9] = [[5,14,8,12,9,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead153

private theorem dead155 : SixAncestorDead [2,10,17,14,5,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,10,17,14,5,10] = [[1,5,8,17,2,5],[11,8,9,5,0,9],[11,8,18,5,0,9],[11,8,18,14,0,9],[11,17,18,5,0,9],[11,17,18,14,0,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dead134
    · exact dead154
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead156 : SixAncestorDead [5,1,16,9,12,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,12,0] = [[2,10,17,14,5,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead155

private theorem dead157 : SixAncestorDead [5,1,16,9,12,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,12,1] = [[2,10,17,14,5,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead155

private theorem dead158 : SixAncestorDead [10,3,13,0,5,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,5,2] = [[5,1,16,9,12,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead156

private theorem dead159 : SixAncestorDead [10,3,13,0,5,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,5,3] = [[5,1,16,9,12,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead157

theorem chunk04_rows_dead :
    SixAncestorDead [10,3,13,9,14,11] ∧
    SixAncestorDead [10,3,13,9,14,12] ∧
    SixAncestorDead [10,3,13,9,15,13] ∧
    SixAncestorDead [10,3,13,9,15,14] ∧
    SixAncestorDead [10,3,13,9,15,4] ∧
    SixAncestorDead [10,3,13,9,15,5] ∧
    SixAncestorDead [11,8,9,5,0,9] ∧
    SixAncestorDead [14,18,9,2,16,16] ∧
    SixAncestorDead [14,18,9,2,16,7] ∧
    SixAncestorDead [14,18,9,2,7,16] ∧
    SixAncestorDead [14,18,9,2,7,7] ∧
    SixAncestorDead [9,13,0,0,15,16] ∧
    SixAncestorDead [9,13,0,0,15,17] ∧
    SixAncestorDead [9,13,0,0,15,7] ∧
    SixAncestorDead [9,13,0,0,15,8] ∧
    SixAncestorDead [9,13,0,0,6,16] ∧
    SixAncestorDead [9,13,0,0,6,17] ∧
    SixAncestorDead [9,13,0,0,6,7] ∧
    SixAncestorDead [9,13,0,0,6,8] ∧
    SixAncestorDead [9,13,9,9,15,16] ∧
    SixAncestorDead [9,13,9,9,15,17] ∧
    SixAncestorDead [9,13,9,9,15,7] ∧
    SixAncestorDead [9,13,9,9,15,8] ∧
    SixAncestorDead [10,3,4,0,6,13] ∧
    SixAncestorDead [10,3,4,0,6,14] ∧
    SixAncestorDead [5,14,8,12,9,14] ∧
    SixAncestorDead [11,8,18,5,0,9] ∧
    SixAncestorDead [2,10,17,14,5,10] ∧
    SixAncestorDead [5,1,16,9,12,0] ∧
    SixAncestorDead [5,1,16,9,12,1] ∧
    SixAncestorDead [10,3,13,0,5,2] ∧
    SixAncestorDead [10,3,13,0,5,3] ∧ True := by
  exact ⟨dead128,dead129,dead130,dead131,dead132,dead133,dead134,dead135,dead136,dead137,dead138,dead139,dead140,dead141,dead142,dead143,dead144,dead145,dead146,dead147,dead148,dead149,dead150,dead151,dead152,dead153,dead154,dead155,dead156,dead157,dead158,dead159,True.intro⟩

#print axioms chunk04_rows_dead

end Actual196C2BOneJZeroFirstZeroCertificate
