import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk01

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

private theorem dead064 : SixAncestorDead [2,17,3,16,4,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,16,4,7] = [[1,8,11,17,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead065 : SixAncestorDead [2,17,3,16,9,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,16,9,6] = [[1,8,11,17,14,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead066 : SixAncestorDead [2,17,4,1,0,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,0,2] = [[1,8,12,0,0,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.1

private theorem dead067 : SixAncestorDead [2,17,9,0,10,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,9,0,10,1] = [[1,8,9,10,4,10],[1,8,14,9,14,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.1
    · exact chunk01_rows_dead.2.1

private theorem dead068 : SixAncestorDead [2,8,4,14,15,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,14,15,16] = [[1,4,2,7,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead069 : SixAncestorDead [2,8,4,14,18,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,14,18,1] = [[1,4,2,7,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead070 : SixAncestorDead [2,8,4,14,18,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,14,18,3] = [[1,4,2,7,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead071 : SixAncestorDead [2,8,4,9,16,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,9,16,6] = [[1,4,2,4,18,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.1

private theorem dead072 : SixAncestorDead [2,8,4,9,16,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,9,16,8] = [[1,4,2,4,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead073 : SixAncestorDead [2,8,7,2,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,7,2,3,16] = [[1,4,3,11,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead074 : SixAncestorDead [2,8,7,2,3,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,7,2,3,17] = [[1,4,3,11,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead075 : SixAncestorDead [2,8,7,4,13,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,7,4,13,11] = [[1,4,3,12,6,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead076 : SixAncestorDead [2,8,7,4,13,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,7,4,13,13] = [[1,4,3,12,6,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead077 : SixAncestorDead [3,14,11,15,1,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,15,1,1] = [[1,17,5,7,10,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.1

private theorem dead078 : SixAncestorDead [3,14,11,15,1,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,15,1,4] = [[1,17,5,7,10,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.1

private theorem dead079 : SixAncestorDead [3,14,11,15,3,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,15,3,6] = [[1,17,5,7,11,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.1

private theorem dead080 : SixAncestorDead [3,14,11,15,3,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,11,15,3,9] = [[1,17,5,7,11,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk00_rows_dead.2.2.2.2.2.2.1

private theorem dead081 : SixAncestorDead [3,9,12,5,1,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,5,1,11] = [[1,9,16,2,0,15],[1,14,15,12,0,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.1
    · exact chunk00_rows_dead.1

private theorem dead082 : SixAncestorDead [3,9,12,5,1,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,5,1,14] = [[1,9,16,2,0,17],[1,14,15,12,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.1
    · exact chunk00_rows_dead.2.1

private theorem dead083 : SixAncestorDead [3,9,12,5,3,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,12,5,3,16] = [[1,9,16,2,1,18],[1,14,15,12,1,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.1

private theorem dead084 : SixAncestorDead [4,16,14,4,7,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,14,4,7,13] = [[2,8,7,2,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead073

private theorem dead085 : SixAncestorDead [4,16,14,4,7,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,14,4,7,14] = [[2,8,7,2,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead074

private theorem dead086 : SixAncestorDead [4,16,14,9,7,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,14,9,7,3] = [[2,8,7,4,13,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead075

private theorem dead087 : SixAncestorDead [4,16,14,9,7,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,14,9,7,4] = [[2,8,7,4,13,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead075

private theorem dead088 : SixAncestorDead [4,16,14,9,7,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,14,9,7,8] = [[2,8,7,4,13,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead076

private theorem dead089 : SixAncestorDead [4,16,9,9,12,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,12,13] = [[2,8,4,9,16,6],[2,8,4,14,15,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead071
    · exact dead068

private theorem dead090 : SixAncestorDead [4,16,9,9,12,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,12,17] = [[2,8,4,9,16,8],[2,8,4,14,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead072
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead091 : SixAncestorDead [4,16,9,9,12,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,12,18] = [[2,8,4,9,16,8],[2,8,4,14,15,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead072
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead092 : SixAncestorDead [4,16,9,9,17,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,17,3] = [[2,8,4,9,18,11],[2,8,4,14,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dead069

private theorem dead093 : SixAncestorDead [4,16,9,9,17,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,17,7] = [[2,8,4,9,18,13],[2,8,4,14,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dead070

private theorem dead094 : SixAncestorDead [4,16,9,9,17,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,17,8] = [[2,8,4,9,18,13],[2,8,4,14,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dead070

private theorem dead095 : SixAncestorDead [5,1,16,14,6,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,14,6,15] = [[2,10,17,16,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chunk02_rows_dead :
    SixAncestorDead [2,17,3,16,4,7] ∧
    SixAncestorDead [2,17,3,16,9,6] ∧
    SixAncestorDead [2,17,4,1,0,2] ∧
    SixAncestorDead [2,17,9,0,10,1] ∧
    SixAncestorDead [2,8,4,14,15,16] ∧
    SixAncestorDead [2,8,4,14,18,1] ∧
    SixAncestorDead [2,8,4,14,18,3] ∧
    SixAncestorDead [2,8,4,9,16,6] ∧
    SixAncestorDead [2,8,4,9,16,8] ∧
    SixAncestorDead [2,8,7,2,3,16] ∧
    SixAncestorDead [2,8,7,2,3,17] ∧
    SixAncestorDead [2,8,7,4,13,11] ∧
    SixAncestorDead [2,8,7,4,13,13] ∧
    SixAncestorDead [3,14,11,15,1,1] ∧
    SixAncestorDead [3,14,11,15,1,4] ∧
    SixAncestorDead [3,14,11,15,3,6] ∧
    SixAncestorDead [3,14,11,15,3,9] ∧
    SixAncestorDead [3,9,12,5,1,11] ∧
    SixAncestorDead [3,9,12,5,1,14] ∧
    SixAncestorDead [3,9,12,5,3,16] ∧
    SixAncestorDead [4,16,14,4,7,13] ∧
    SixAncestorDead [4,16,14,4,7,14] ∧
    SixAncestorDead [4,16,14,9,7,3] ∧
    SixAncestorDead [4,16,14,9,7,4] ∧
    SixAncestorDead [4,16,14,9,7,8] ∧
    SixAncestorDead [4,16,9,9,12,13] ∧
    SixAncestorDead [4,16,9,9,12,17] ∧
    SixAncestorDead [4,16,9,9,12,18] ∧
    SixAncestorDead [4,16,9,9,17,3] ∧
    SixAncestorDead [4,16,9,9,17,7] ∧
    SixAncestorDead [4,16,9,9,17,8] ∧
    SixAncestorDead [5,1,16,14,6,15] ∧ True := by
  exact ⟨dead064,dead065,dead066,dead067,dead068,dead069,dead070,dead071,dead072,dead073,dead074,dead075,dead076,dead077,dead078,dead079,dead080,dead081,dead082,dead083,dead084,dead085,dead086,dead087,dead088,dead089,dead090,dead091,dead092,dead093,dead094,dead095,True.intro⟩

#print axioms chunk02_rows_dead

end Actual196C2BOneJZeroFirstZeroCertificate
