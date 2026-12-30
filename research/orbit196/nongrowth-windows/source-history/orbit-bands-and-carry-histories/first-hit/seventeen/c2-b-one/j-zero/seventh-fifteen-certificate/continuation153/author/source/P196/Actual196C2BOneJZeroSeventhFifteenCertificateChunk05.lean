import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk04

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

private theorem dead160 : SevenAncestorDead [5,13,0,5,5,13,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,5,13,13] = [[2,16,9,12,2,6,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.1

private theorem dead161 : SevenAncestorDead [5,13,0,5,5,18,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,5,18,3] = [[2,16,9,12,2,9,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead162 : SevenAncestorDead [5,13,0,5,5,18,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,0,5,5,18,8] = [[2,16,9,12,2,9,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead163 : SevenAncestorDead [5,13,4,10,10,13,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,10,13,3] = [[2,16,11,14,14,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead164 : SevenAncestorDead [5,13,4,10,10,13,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,10,13,8] = [[2,16,11,14,14,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead165 : SevenAncestorDead [5,13,4,10,15,3,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,15,3,4] = [[2,16,11,14,17,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead166 : SevenAncestorDead [5,13,4,10,15,3,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,15,3,8] = [[2,16,11,14,17,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead167 : SevenAncestorDead [5,13,4,10,15,7,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,15,7,14] = [[2,16,11,14,17,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead168 : SevenAncestorDead [5,13,4,10,15,7,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,10,15,7,18] = [[2,16,11,14,17,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead169 : SevenAncestorDead [5,13,4,15,5,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,5,3,14] = [[2,16,11,17,2,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead170 : SevenAncestorDead [5,13,4,15,5,8,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,5,8,4] = [[2,16,11,17,2,4,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead171 : SevenAncestorDead [5,13,4,15,5,8,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,13,4,15,5,8,8] = [[2,16,11,17,2,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead172 : SevenAncestorDead [5,17,10,0,1,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,1,3,14] = [[2,18,14,9,10,1,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead173 : SevenAncestorDead [5,17,10,0,1,3,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,1,3,18] = [[2,18,14,9,10,1,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead174 : SevenAncestorDead [5,17,10,0,1,8,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,1,8,4] = [[2,18,14,9,10,3,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead175 : SevenAncestorDead [5,17,10,0,1,8,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,1,8,8] = [[2,18,14,9,10,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead176 : SevenAncestorDead [5,17,10,0,5,13,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,5,13,13] = [[2,18,14,9,12,6,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead177 : SevenAncestorDead [5,17,10,0,5,13,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,5,13,18] = [[2,18,14,9,12,6,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead178 : SevenAncestorDead [5,17,10,0,5,18,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,5,18,3] = [[2,18,14,9,12,8,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead179 : SevenAncestorDead [5,17,10,0,5,18,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,0,5,18,8] = [[2,18,14,9,12,8,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead180 : SevenAncestorDead [5,17,10,4,11,3,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,11,3,4] = [[2,18,14,11,15,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead181 : SevenAncestorDead [5,17,10,4,11,3,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,11,3,8] = [[2,18,14,11,15,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead182 : SevenAncestorDead [5,17,10,4,11,7,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,11,7,14] = [[2,18,14,11,15,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead183 : SevenAncestorDead [5,17,10,4,11,7,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,11,7,18] = [[2,18,14,11,15,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead184 : SevenAncestorDead [5,17,10,4,15,13,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,15,13,3] = [[2,18,14,11,17,6,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk03_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead185 : SevenAncestorDead [5,17,10,4,15,13,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,15,13,8] = [[2,18,14,11,17,6,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.1

private theorem dead186 : SevenAncestorDead [5,17,10,4,15,17,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,15,17,13] = [[2,18,14,11,17,8,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.1

private theorem dead187 : SevenAncestorDead [5,17,10,4,15,17,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,10,4,15,17,18] = [[2,18,14,11,17,8,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.1

private theorem dead188 : SevenAncestorDead [5,17,14,10,0,13,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,0,13,13] = [[2,18,16,14,9,16,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.1

private theorem dead189 : SevenAncestorDead [5,17,14,10,0,13,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,0,13,18] = [[2,18,16,14,9,16,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.1

private theorem dead190 : SevenAncestorDead [5,17,14,10,5,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,5,3,14] = [[2,18,16,14,12,1,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.1

private theorem dead191 : SevenAncestorDead [5,17,14,10,5,3,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,5,3,18] = [[2,18,16,14,12,1,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.1

theorem chunk05_rows_dead :
    SevenAncestorDead [5,13,0,5,5,13,13] ∧
    SevenAncestorDead [5,13,0,5,5,18,3] ∧
    SevenAncestorDead [5,13,0,5,5,18,8] ∧
    SevenAncestorDead [5,13,4,10,10,13,3] ∧
    SevenAncestorDead [5,13,4,10,10,13,8] ∧
    SevenAncestorDead [5,13,4,10,15,3,4] ∧
    SevenAncestorDead [5,13,4,10,15,3,8] ∧
    SevenAncestorDead [5,13,4,10,15,7,14] ∧
    SevenAncestorDead [5,13,4,10,15,7,18] ∧
    SevenAncestorDead [5,13,4,15,5,3,14] ∧
    SevenAncestorDead [5,13,4,15,5,8,4] ∧
    SevenAncestorDead [5,13,4,15,5,8,8] ∧
    SevenAncestorDead [5,17,10,0,1,3,14] ∧
    SevenAncestorDead [5,17,10,0,1,3,18] ∧
    SevenAncestorDead [5,17,10,0,1,8,4] ∧
    SevenAncestorDead [5,17,10,0,1,8,8] ∧
    SevenAncestorDead [5,17,10,0,5,13,13] ∧
    SevenAncestorDead [5,17,10,0,5,13,18] ∧
    SevenAncestorDead [5,17,10,0,5,18,3] ∧
    SevenAncestorDead [5,17,10,0,5,18,8] ∧
    SevenAncestorDead [5,17,10,4,11,3,4] ∧
    SevenAncestorDead [5,17,10,4,11,3,8] ∧
    SevenAncestorDead [5,17,10,4,11,7,14] ∧
    SevenAncestorDead [5,17,10,4,11,7,18] ∧
    SevenAncestorDead [5,17,10,4,15,13,3] ∧
    SevenAncestorDead [5,17,10,4,15,13,8] ∧
    SevenAncestorDead [5,17,10,4,15,17,13] ∧
    SevenAncestorDead [5,17,10,4,15,17,18] ∧
    SevenAncestorDead [5,17,14,10,0,13,13] ∧
    SevenAncestorDead [5,17,14,10,0,13,18] ∧
    SevenAncestorDead [5,17,14,10,5,3,14] ∧
    SevenAncestorDead [5,17,14,10,5,3,18] ∧ True := by
  exact ⟨dead160,dead161,dead162,dead163,dead164,dead165,dead166,dead167,dead168,dead169,dead170,dead171,dead172,dead173,dead174,dead175,dead176,dead177,dead178,dead179,dead180,dead181,dead182,dead183,dead184,dead185,dead186,dead187,dead188,dead189,dead190,dead191,True.intro⟩

#print axioms chunk05_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
