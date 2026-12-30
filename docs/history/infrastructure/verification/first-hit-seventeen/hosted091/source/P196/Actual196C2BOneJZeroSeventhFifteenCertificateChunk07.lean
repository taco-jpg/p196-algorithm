import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk06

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

private theorem dead224 : SevenAncestorDead [11,15,1,1,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,2,16,8] = [[5,17,10,0,1,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead225 : SevenAncestorDead [11,15,1,1,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,2,16,17] = [[5,17,10,0,1,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead226 : SevenAncestorDead [11,15,1,1,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,11,7,8] = [[5,17,10,0,5,13,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead227 : SevenAncestorDead [11,15,1,1,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,11,7,17] = [[5,17,10,0,5,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead228 : SevenAncestorDead [11,15,1,1,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,11,16,8] = [[5,17,10,0,5,18,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead229 : SevenAncestorDead [11,15,1,1,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,1,11,16,17] = [[5,17,10,0,5,18,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead230 : SevenAncestorDead [11,15,1,10,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,2,7,8] = [[5,17,10,4,11,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead231 : SevenAncestorDead [11,15,1,10,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,2,7,17] = [[5,17,10,4,11,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead232 : SevenAncestorDead [11,15,1,10,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,2,16,8] = [[5,17,10,4,11,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead233 : SevenAncestorDead [11,15,1,10,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,2,16,17] = [[5,17,10,4,11,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead234 : SevenAncestorDead [11,15,1,10,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,11,7,8] = [[5,17,10,4,15,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead235 : SevenAncestorDead [11,15,1,10,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,11,7,17] = [[5,17,10,4,15,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead236 : SevenAncestorDead [11,15,1,10,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,11,16,8] = [[5,17,10,4,15,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead237 : SevenAncestorDead [11,15,1,10,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,1,10,11,16,17] = [[5,17,10,4,15,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead238 : SevenAncestorDead [11,15,10,1,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,2,7,8] = [[5,17,14,10,0,13,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead239 : SevenAncestorDead [11,15,10,1,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,2,7,17] = [[5,17,14,10,0,13,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead240 : SevenAncestorDead [11,15,10,1,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,11,7,8] = [[5,17,14,10,5,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead241 : SevenAncestorDead [11,15,10,1,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,11,7,17] = [[5,17,14,10,5,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk05_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead242 : SevenAncestorDead [11,15,10,1,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,11,16,8] = [[5,17,14,10,5,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.1

private theorem dead243 : SevenAncestorDead [11,15,10,1,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,1,11,16,17] = [[5,17,14,10,5,8,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.1

private theorem dead244 : SevenAncestorDead [11,15,10,10,2,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,2,7,8] = [[5,17,14,14,10,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.1

private theorem dead245 : SevenAncestorDead [11,15,10,10,2,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,2,7,17] = [[5,17,14,14,10,13,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.1

private theorem dead246 : SevenAncestorDead [11,15,10,10,2,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,2,16,8] = [[5,17,14,14,10,17,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.2.1

private theorem dead247 : SevenAncestorDead [11,15,10,10,2,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,2,16,17] = [[5,17,14,14,10,17,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.2.2.1

private theorem dead248 : SevenAncestorDead [11,15,10,10,11,7,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,11,7,8] = [[5,17,14,14,15,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.2.2.2.1

private theorem dead249 : SevenAncestorDead [11,15,10,10,11,7,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,11,7,17] = [[5,17,14,14,15,3,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.2.2.2.2.1

private theorem dead250 : SevenAncestorDead [11,15,10,10,11,16,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,11,16,8] = [[5,17,14,14,15,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead251 : SevenAncestorDead [11,15,10,10,11,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,15,10,10,11,16,17] = [[5,17,14,14,15,7,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead252 : SevenAncestorDead [2,8,7,2,3,9,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,7,2,3,9,15] = [[1,4,3,11,1,4,17],[11,6,1,1,2,7,8],[11,6,1,1,2,7,17],[11,6,1,1,2,16,8],[11,6,1,1,2,16,17],[11,6,1,1,11,7,8],[11,6,1,1,11,7,17],[11,6,1,1,11,16,8],[11,6,1,1,11,16,17],[11,6,1,10,2,7,8],[11,6,1,10,2,7,17],[11,6,1,10,2,16,8],[11,6,1,10,2,16,17],[11,6,1,10,11,7,8],[11,6,1,10,11,7,17],[11,6,1,10,11,16,8],[11,6,1,10,11,16,17],[11,6,10,1,2,7,8],[11,6,10,1,2,7,17],[11,6,10,1,2,16,8],[11,6,10,1,2,16,17],[11,6,10,1,11,7,8],[11,6,10,1,11,7,17],[11,6,10,1,11,16,8],[11,6,10,1,11,16,17],[11,6,10,10,2,7,8],[11,6,10,10,2,7,17],[11,6,10,10,2,16,8],[11,6,10,10,2,16,17],[11,6,10,10,11,7,8],[11,6,10,10,11,7,17],[11,6,10,10,11,16,8],[11,6,10,10,11,16,17],[11,15,1,1,2,7,8],[11,15,1,1,2,7,17],[11,15,1,1,2,16,8],[11,15,1,1,2,16,17],[11,15,1,1,11,7,8],[11,15,1,1,11,7,17],[11,15,1,1,11,16,8],[11,15,1,1,11,16,17],[11,15,1,10,2,7,8],[11,15,1,10,2,7,17],[11,15,1,10,2,16,8],[11,15,1,10,2,16,17],[11,15,1,10,11,7,8],[11,15,1,10,11,7,17],[11,15,1,10,11,16,8],[11,15,1,10,11,16,17],[11,15,10,1,2,7,8],[11,15,10,1,2,7,17],[11,15,10,1,2,16,8],[11,15,10,1,2,16,17],[11,15,10,1,11,7,8],[11,15,10,1,11,7,17],[11,15,10,1,11,16,8],[11,15,10,1,11,16,17],[11,15,10,10,2,7,8],[11,15,10,10,2,7,17],[11,15,10,10,2,16,8],[11,15,10,10,2,16,17],[11,15,10,10,11,7,8],[11,15,10,10,11,7,17],[11,15,10,10,11,16,8],[11,15,10,10,11,16,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact chunk00_rows_dead.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk06_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dead224
    · exact dead225
    · exact dead226
    · exact dead227
    · exact dead228
    · exact dead229
    · exact dead230
    · exact dead231
    · exact dead232
    · exact dead233
    · exact dead234
    · exact dead235
    · exact dead236
    · exact dead237
    · exact dead238
    · exact dead239
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk04_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact dead240
    · exact dead241
    · exact dead242
    · exact dead243
    · exact dead244
    · exact dead245
    · exact dead246
    · exact dead247
    · exact dead248
    · exact dead249
    · exact dead250
    · exact dead251

theorem chunk07_rows_dead :
    SevenAncestorDead [11,15,1,1,2,16,8] ∧
    SevenAncestorDead [11,15,1,1,2,16,17] ∧
    SevenAncestorDead [11,15,1,1,11,7,8] ∧
    SevenAncestorDead [11,15,1,1,11,7,17] ∧
    SevenAncestorDead [11,15,1,1,11,16,8] ∧
    SevenAncestorDead [11,15,1,1,11,16,17] ∧
    SevenAncestorDead [11,15,1,10,2,7,8] ∧
    SevenAncestorDead [11,15,1,10,2,7,17] ∧
    SevenAncestorDead [11,15,1,10,2,16,8] ∧
    SevenAncestorDead [11,15,1,10,2,16,17] ∧
    SevenAncestorDead [11,15,1,10,11,7,8] ∧
    SevenAncestorDead [11,15,1,10,11,7,17] ∧
    SevenAncestorDead [11,15,1,10,11,16,8] ∧
    SevenAncestorDead [11,15,1,10,11,16,17] ∧
    SevenAncestorDead [11,15,10,1,2,7,8] ∧
    SevenAncestorDead [11,15,10,1,2,7,17] ∧
    SevenAncestorDead [11,15,10,1,11,7,8] ∧
    SevenAncestorDead [11,15,10,1,11,7,17] ∧
    SevenAncestorDead [11,15,10,1,11,16,8] ∧
    SevenAncestorDead [11,15,10,1,11,16,17] ∧
    SevenAncestorDead [11,15,10,10,2,7,8] ∧
    SevenAncestorDead [11,15,10,10,2,7,17] ∧
    SevenAncestorDead [11,15,10,10,2,16,8] ∧
    SevenAncestorDead [11,15,10,10,2,16,17] ∧
    SevenAncestorDead [11,15,10,10,11,7,8] ∧
    SevenAncestorDead [11,15,10,10,11,7,17] ∧
    SevenAncestorDead [11,15,10,10,11,16,8] ∧
    SevenAncestorDead [11,15,10,10,11,16,17] ∧
    SevenAncestorDead [2,8,7,2,3,9,15] ∧ True := by
  exact ⟨dead224,dead225,dead226,dead227,dead228,dead229,dead230,dead231,dead232,dead233,dead234,dead235,dead236,dead237,dead238,dead239,dead240,dead241,dead242,dead243,dead244,dead245,dead246,dead247,dead248,dead249,dead250,dead251,dead252,True.intro⟩

#print axioms chunk07_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
