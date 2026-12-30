import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk04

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

private theorem seven_dead160 : SevenAncestorDead [14,18,0,11,13,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,11,13,0,18] = [[7,9,0,5,16,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead161 : SevenAncestorDead [14,18,0,11,13,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,11,13,0,9] = [[7,9,0,5,16,9,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead162 : SevenAncestorDead [14,18,0,11,13,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,11,13,9,18] = [[7,9,0,5,16,14,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead163 : SevenAncestorDead [14,18,0,2,13,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,2,13,0,18] = [[7,9,0,1,6,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead164 : SevenAncestorDead [14,18,0,2,13,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,2,13,0,9] = [[7,9,0,1,6,10,4],[7,9,0,1,6,10,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead165 : SevenAncestorDead [14,18,0,2,13,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,2,13,9,18] = [[7,9,0,1,6,14,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead166 : SevenAncestorDead [14,18,0,2,4,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,2,4,0,18] = [[7,9,0,1,2,0,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead167 : SevenAncestorDead [14,18,0,2,4,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,2,4,0,9] = [[7,9,0,1,2,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead168 : SevenAncestorDead [14,18,9,11,13,9,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,11,13,9,18] = [[7,9,4,15,16,4,9],[7,9,4,15,16,9,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead169 : SevenAncestorDead [14,18,9,11,4,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,11,4,0,18] = [[7,9,4,15,11,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead170 : SevenAncestorDead [14,18,9,11,4,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,11,4,0,9] = [[7,9,4,15,11,9,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact seven_chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem seven_dead171 : SevenAncestorDead [5,14,9,2,6,4,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,4,9] = [[2,17,4,1,3,2,4],[2,17,9,0,13,1,9],[2,17,9,0,13,1,14],[14,18,0,2,4,0,9],[14,18,0,2,4,0,18],[14,18,0,2,13,0,9],[14,18,0,2,13,0,18],[14,18,0,2,13,9,18],[14,18,0,11,4,0,9],[14,18,0,11,4,0,18],[14,18,0,11,13,0,9],[14,18,0,11,13,0,18],[14,18,0,11,13,9,18],[14,18,9,11,4,0,9],[14,18,9,11,4,0,18],[14,18,9,11,13,0,9],[14,18,9,11,13,0,18],[14,18,9,11,13,9,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead167
    · exact seven_dead166
    · exact seven_dead164
    · exact seven_dead163
    · exact seven_dead165
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.1
    · exact seven_dead161
    · exact seven_dead160
    · exact seven_dead162
    · exact seven_dead170
    · exact seven_dead169
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk02_rows_dead.2.2.2.2.2.2.2.2.2.1
    · exact seven_dead168

private theorem seven_dead172 : SevenAncestorDead [11,8,9,5,12,9,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,9,9] = [[5,14,4,2,16,4,4],[5,14,4,2,16,9,4],[5,14,4,2,16,9,9],[5,14,9,2,6,4,9],[5,14,9,2,6,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact seven_chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact seven_chunk04_rows_dead.1
    · exact seven_chunk04_rows_dead.2.2.2.2.2.1
    · exact seven_dead171
    · exact seven_chunk04_rows_dead.2.2.2.2.2.2.1

theorem seven_chunk05_rows_dead :
    SevenAncestorDead [14,18,0,11,13,0,18] ∧
    SevenAncestorDead [14,18,0,11,13,0,9] ∧
    SevenAncestorDead [14,18,0,11,13,9,18] ∧
    SevenAncestorDead [14,18,0,2,13,0,18] ∧
    SevenAncestorDead [14,18,0,2,13,0,9] ∧
    SevenAncestorDead [14,18,0,2,13,9,18] ∧
    SevenAncestorDead [14,18,0,2,4,0,18] ∧
    SevenAncestorDead [14,18,0,2,4,0,9] ∧
    SevenAncestorDead [14,18,9,11,13,9,18] ∧
    SevenAncestorDead [14,18,9,11,4,0,18] ∧
    SevenAncestorDead [14,18,9,11,4,0,9] ∧
    SevenAncestorDead [5,14,9,2,6,4,9] ∧
    SevenAncestorDead [11,8,9,5,12,9,9] ∧ True := by
  exact ⟨seven_dead160,seven_dead161,seven_dead162,seven_dead163,seven_dead164,seven_dead165,seven_dead166,seven_dead167,seven_dead168,seven_dead169,seven_dead170,seven_dead171,seven_dead172,True.intro⟩

#print axioms seven_chunk05_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
