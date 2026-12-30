import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk05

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

private theorem dead192 : SevenAncestorDead [5,17,14,10,5,8,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,5,8,4] = [[2,18,16,14,12,3,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.1

private theorem dead193 : SevenAncestorDead [5,17,14,10,5,8,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,10,5,8,8] = [[2,18,16,14,12,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead194 : SevenAncestorDead [5,17,14,14,10,13,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,10,13,3] = [[2,18,16,16,14,16,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead195 : SevenAncestorDead [5,17,14,14,10,13,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,10,13,8] = [[2,18,16,16,14,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead196 : SevenAncestorDead [5,17,14,14,10,17,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,10,17,13] = [[2,18,16,16,14,18,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead197 : SevenAncestorDead [5,17,14,14,10,17,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,10,17,18] = [[2,18,16,16,14,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead198 : SevenAncestorDead [5,17,14,14,15,3,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,15,3,4] = [[2,18,16,16,17,1,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead199 : SevenAncestorDead [5,17,14,14,15,3,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,15,3,8] = [[2,18,16,16,17,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead200 : SevenAncestorDead [5,17,14,14,15,7,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,15,7,14] = [[2,18,16,16,17,3,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead201 : SevenAncestorDead [5,17,14,14,15,7,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,17,14,14,15,7,18] = [[2,18,16,16,17,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead202 : SevenAncestorDead [11,6,1,1,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,2,7,8] = [[5,13,0,0,11,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead203 : SevenAncestorDead [11,6,1,1,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,2,7,17] = [[5,13,0,0,11,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead204 : SevenAncestorDead [11,6,1,1,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,2,16,8] = [[5,13,0,0,11,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead205 : SevenAncestorDead [11,6,1,1,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,2,16,17] = [[5,13,0,0,11,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead206 : SevenAncestorDead [11,6,1,1,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,11,7,8] = [[5,13,0,0,15,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead207 : SevenAncestorDead [11,6,1,1,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,11,7,17] = [[5,13,0,0,15,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead208 : SevenAncestorDead [11,6,1,1,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,11,16,8] = [[5,13,0,0,15,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead209 : SevenAncestorDead [11,6,1,1,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,1,11,16,17] = [[5,13,0,0,15,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead210 : SevenAncestorDead [11,6,1,10,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,11,7,8] = [[5,13,0,5,5,13,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.1

private theorem dead211 : SevenAncestorDead [11,6,1,10,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,11,16,8] = [[5,13,0,5,5,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.1

private theorem dead212 : SevenAncestorDead [11,6,1,10,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,1,10,11,16,17] = [[5,13,0,5,5,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.1

private theorem dead213 : SevenAncestorDead [11,6,10,1,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,2,7,8] = [[5,13,4,10,10,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.1

private theorem dead214 : SevenAncestorDead [11,6,10,1,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,2,7,17] = [[5,13,4,10,10,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.1

private theorem dead215 : SevenAncestorDead [11,6,10,1,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,11,7,8] = [[5,13,4,10,15,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.1

private theorem dead216 : SevenAncestorDead [11,6,10,1,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,11,7,17] = [[5,13,4,10,15,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.1

private theorem dead217 : SevenAncestorDead [11,6,10,1,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,11,16,8] = [[5,13,4,10,15,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.1

private theorem dead218 : SevenAncestorDead [11,6,10,1,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,1,11,16,17] = [[5,13,4,10,15,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead219 : SevenAncestorDead [11,6,10,10,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,11,7,8] = [[5,13,4,15,5,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead220 : SevenAncestorDead [11,6,10,10,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,11,16,8] = [[5,13,4,15,5,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead221 : SevenAncestorDead [11,6,10,10,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,6,10,10,11,16,17] = [[5,13,4,15,5,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead222 : SevenAncestorDead [11,15,1,1,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,2,7,8] = [[5,17,10,0,1,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead223 : SevenAncestorDead [11,15,1,1,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,2,7,17] = [[5,17,10,0,1,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chunk06_rows_dead :
    SevenAncestorDead [5,17,14,10,5,8,4] ∧
    SevenAncestorDead [5,17,14,10,5,8,8] ∧
    SevenAncestorDead [5,17,14,14,10,13,3] ∧
    SevenAncestorDead [5,17,14,14,10,13,8] ∧
    SevenAncestorDead [5,17,14,14,10,17,13] ∧
    SevenAncestorDead [5,17,14,14,10,17,18] ∧
    SevenAncestorDead [5,17,14,14,15,3,4] ∧
    SevenAncestorDead [5,17,14,14,15,3,8] ∧
    SevenAncestorDead [5,17,14,14,15,7,14] ∧
    SevenAncestorDead [5,17,14,14,15,7,18] ∧
    SevenAncestorDead [11,6,1,1,2,7,8] ∧
    SevenAncestorDead [11,6,1,1,2,7,17] ∧
    SevenAncestorDead [11,6,1,1,2,16,8] ∧
    SevenAncestorDead [11,6,1,1,2,16,17] ∧
    SevenAncestorDead [11,6,1,1,11,7,8] ∧
    SevenAncestorDead [11,6,1,1,11,7,17] ∧
    SevenAncestorDead [11,6,1,1,11,16,8] ∧
    SevenAncestorDead [11,6,1,1,11,16,17] ∧
    SevenAncestorDead [11,6,1,10,11,7,8] ∧
    SevenAncestorDead [11,6,1,10,11,16,8] ∧
    SevenAncestorDead [11,6,1,10,11,16,17] ∧
    SevenAncestorDead [11,6,10,1,2,7,8] ∧
    SevenAncestorDead [11,6,10,1,2,7,17] ∧
    SevenAncestorDead [11,6,10,1,11,7,8] ∧
    SevenAncestorDead [11,6,10,1,11,7,17] ∧
    SevenAncestorDead [11,6,10,1,11,16,8] ∧
    SevenAncestorDead [11,6,10,1,11,16,17] ∧
    SevenAncestorDead [11,6,10,10,11,7,8] ∧
    SevenAncestorDead [11,6,10,10,11,16,8] ∧
    SevenAncestorDead [11,6,10,10,11,16,17] ∧
    SevenAncestorDead [11,15,1,1,2,7,8] ∧
    SevenAncestorDead [11,15,1,1,2,7,17] ∧ True := by
  exact ⟨dead192,dead193,dead194,dead195,dead196,dead197,dead198,dead199,dead200,dead201,dead202,dead203,dead204,dead205,dead206,dead207,dead208,dead209,dead210,dead211,dead212,dead213,dead214,dead215,dead216,dead217,dead218,dead219,dead220,dead221,dead222,dead223,True.intro⟩

#print axioms chunk06_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
