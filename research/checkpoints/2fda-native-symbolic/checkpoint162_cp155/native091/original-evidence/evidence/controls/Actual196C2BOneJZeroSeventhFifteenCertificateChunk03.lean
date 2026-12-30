import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk02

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

private theorem dead096 : SevenAncestorDead [2,16,9,9,15,1,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,15,1,4] = [[1,8,4,9,17,10,1],[1,8,4,14,17,0,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead097 : SevenAncestorDead [2,16,9,9,15,3,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,15,3,7] = [[1,8,4,9,17,11,3],[1,8,4,14,17,1,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead098 : SevenAncestorDead [2,16,9,9,15,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,15,3,9] = [[1,8,4,9,17,11,4],[1,8,4,9,17,11,9],[1,8,4,14,17,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead099 : SevenAncestorDead [2,16,9,9,17,6,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,17,6,1] = [[1,8,4,9,18,12,10],[1,8,4,14,18,2,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead100 : SevenAncestorDead [2,16,9,9,17,6,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,17,6,4] = [[1,8,4,9,18,12,11],[1,8,4,14,18,2,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead101 : SevenAncestorDead [2,16,9,9,17,8,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,17,8,6] = [[1,8,4,9,18,13,12],[1,8,4,14,18,3,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead102 : SevenAncestorDead [2,16,9,9,17,8,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,9,17,8,9] = [[1,8,4,9,18,13,14],[1,8,4,14,18,3,9],[1,8,4,14,18,3,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.1

private theorem dead103 : SevenAncestorDead [2,16,9,12,2,6,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,12,2,6,16] = [[1,8,4,16,0,13,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.1

private theorem dead104 : SevenAncestorDead [2,16,9,12,2,9,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,12,2,9,1] = [[1,8,4,16,0,9,10],[1,8,4,16,0,14,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.1
    · exact chunk01_rows_dead.2.2.2.1

private theorem dead105 : SevenAncestorDead [2,16,9,12,2,9,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,9,12,2,9,4] = [[1,8,4,16,0,9,12],[1,8,4,16,0,14,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.1

private theorem dead106 : SevenAncestorDead [2,16,11,14,14,16,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,14,16,1] = [[1,8,5,17,6,18,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.1

private theorem dead107 : SevenAncestorDead [2,16,11,14,14,16,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,14,16,3] = [[1,8,5,17,6,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.1

private theorem dead108 : SevenAncestorDead [2,16,11,14,17,1,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,17,1,2] = [[1,8,5,17,8,0,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.1

private theorem dead109 : SevenAncestorDead [2,16,11,14,17,1,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,17,1,4] = [[1,8,5,17,8,0,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.1

private theorem dead110 : SevenAncestorDead [2,16,11,14,17,3,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,17,3,7] = [[1,8,5,17,8,1,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.1

private theorem dead111 : SevenAncestorDead [2,16,11,14,17,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,14,17,3,9] = [[1,8,5,17,8,1,9],[1,8,5,17,8,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead112 : SevenAncestorDead [2,16,11,17,2,1,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,17,2,1,17] = [[1,8,5,18,10,10,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead113 : SevenAncestorDead [2,16,11,17,2,4,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,17,2,4,2] = [[1,8,5,18,10,11,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead114 : SevenAncestorDead [2,16,11,17,2,4,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,16,11,17,2,4,4] = [[1,8,5,18,10,11,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead115 : SevenAncestorDead [2,18,14,9,10,1,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,10,1,7] = [[1,9,7,4,15,0,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead116 : SevenAncestorDead [2,18,14,9,10,1,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,10,1,9] = [[1,9,7,4,15,0,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead117 : SevenAncestorDead [2,18,14,9,10,3,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,10,3,12] = [[1,9,7,4,15,1,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead118 : SevenAncestorDead [2,18,14,9,10,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,10,3,14] = [[1,9,7,4,15,1,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead119 : SevenAncestorDead [2,18,14,9,12,6,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,12,6,6] = [[1,9,7,4,16,2,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead120 : SevenAncestorDead [2,18,14,9,12,6,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,12,6,9] = [[1,9,7,4,16,2,9],[1,9,7,4,16,2,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead121 : SevenAncestorDead [2,18,14,9,12,8,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,12,8,11] = [[1,9,7,4,16,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead122 : SevenAncestorDead [2,18,14,9,12,8,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,9,12,8,14] = [[1,9,7,4,16,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead123 : SevenAncestorDead [2,18,14,11,15,1,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,15,1,2] = [[1,9,7,5,17,10,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead124 : SevenAncestorDead [2,18,14,11,15,1,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,15,1,4] = [[1,9,7,5,17,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead125 : SevenAncestorDead [2,18,14,11,15,3,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,15,3,7] = [[1,9,7,5,17,11,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead126 : SevenAncestorDead [2,18,14,11,15,3,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,15,3,9] = [[1,9,7,5,17,11,4],[1,9,7,5,17,11,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead127 : SevenAncestorDead [2,18,14,11,17,6,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,18,14,11,17,6,1] = [[1,9,7,5,18,12,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chunk03_rows_dead :
    SevenAncestorDead [2,16,9,9,15,1,4] ∧
    SevenAncestorDead [2,16,9,9,15,3,7] ∧
    SevenAncestorDead [2,16,9,9,15,3,9] ∧
    SevenAncestorDead [2,16,9,9,17,6,1] ∧
    SevenAncestorDead [2,16,9,9,17,6,4] ∧
    SevenAncestorDead [2,16,9,9,17,8,6] ∧
    SevenAncestorDead [2,16,9,9,17,8,9] ∧
    SevenAncestorDead [2,16,9,12,2,6,16] ∧
    SevenAncestorDead [2,16,9,12,2,9,1] ∧
    SevenAncestorDead [2,16,9,12,2,9,4] ∧
    SevenAncestorDead [2,16,11,14,14,16,1] ∧
    SevenAncestorDead [2,16,11,14,14,16,3] ∧
    SevenAncestorDead [2,16,11,14,17,1,2] ∧
    SevenAncestorDead [2,16,11,14,17,1,4] ∧
    SevenAncestorDead [2,16,11,14,17,3,7] ∧
    SevenAncestorDead [2,16,11,14,17,3,9] ∧
    SevenAncestorDead [2,16,11,17,2,1,17] ∧
    SevenAncestorDead [2,16,11,17,2,4,2] ∧
    SevenAncestorDead [2,16,11,17,2,4,4] ∧
    SevenAncestorDead [2,18,14,9,10,1,7] ∧
    SevenAncestorDead [2,18,14,9,10,1,9] ∧
    SevenAncestorDead [2,18,14,9,10,3,12] ∧
    SevenAncestorDead [2,18,14,9,10,3,14] ∧
    SevenAncestorDead [2,18,14,9,12,6,6] ∧
    SevenAncestorDead [2,18,14,9,12,6,9] ∧
    SevenAncestorDead [2,18,14,9,12,8,11] ∧
    SevenAncestorDead [2,18,14,9,12,8,14] ∧
    SevenAncestorDead [2,18,14,11,15,1,2] ∧
    SevenAncestorDead [2,18,14,11,15,1,4] ∧
    SevenAncestorDead [2,18,14,11,15,3,7] ∧
    SevenAncestorDead [2,18,14,11,15,3,9] ∧
    SevenAncestorDead [2,18,14,11,17,6,1] ∧ True := by
  exact ⟨dead096,dead097,dead098,dead099,dead100,dead101,dead102,dead103,dead104,dead105,dead106,dead107,dead108,dead109,dead110,dead111,dead112,dead113,dead114,dead115,dead116,dead117,dead118,dead119,dead120,dead121,dead122,dead123,dead124,dead125,dead126,dead127,True.intro⟩

#print axioms chunk03_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
