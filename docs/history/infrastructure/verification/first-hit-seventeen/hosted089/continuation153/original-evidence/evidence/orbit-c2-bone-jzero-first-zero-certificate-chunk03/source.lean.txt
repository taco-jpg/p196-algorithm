import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk02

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

private theorem dead096 : SixAncestorDead [5,1,16,14,6,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,14,6,16] = [[2,10,17,16,12,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead097 : SixAncestorDead [5,1,16,14,7,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,14,7,2] = [[2,10,17,16,13,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead098 : SixAncestorDead [5,1,16,14,7,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,14,7,6] = [[2,10,17,16,13,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead099 : SixAncestorDead [5,1,16,14,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,14,7,7] = [[2,10,17,16,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead100 : SixAncestorDead [5,1,16,9,12,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,12,11] = [[2,10,17,14,5,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead101 : SixAncestorDead [5,1,16,9,12,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,12,12] = [[2,10,17,14,5,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead102 : SixAncestorDead [5,1,16,9,12,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,12,16] = [[2,10,17,14,5,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead103 : SixAncestorDead [5,1,16,9,12,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,12,5] = [[2,10,17,14,5,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead104 : SixAncestorDead [5,1,16,9,16,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,16,10] = [[2,10,17,14,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead105 : SixAncestorDead [5,1,16,9,16,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,16,11] = [[2,10,17,14,7,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead106 : SixAncestorDead [5,1,16,9,16,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,16,15] = [[2,10,17,14,7,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead107 : SixAncestorDead [5,1,16,9,17,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,17,1] = [[2,10,17,14,8,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead108 : SixAncestorDead [5,1,16,9,17,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,1,16,9,17,2] = [[2,10,17,14,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead109 : SixAncestorDead [5,14,4,2,10,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,10,4] = [[2,17,1,11,4,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead110 : SixAncestorDead [5,14,4,2,10,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,10,9] = [[2,17,1,11,4,9],[2,17,1,11,4,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead111 : SixAncestorDead [5,14,9,2,0,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,0,4] = [[2,17,4,1,0,2],[2,17,9,0,10,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.1
    · exact chunk02_rows_dead.2.2.2.1

private theorem dead112 : SixAncestorDead [7,9,4,11,3,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,11,3,3] = [[3,9,12,5,1,11],[3,14,11,15,1,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead113 : SixAncestorDead [7,9,4,11,3,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,11,3,8] = [[3,9,12,5,1,14],[3,14,11,15,1,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead114 : SixAncestorDead [7,9,4,11,7,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,11,7,13] = [[3,9,12,5,3,16],[3,14,11,15,3,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead115 : SixAncestorDead [7,9,4,11,7,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,4,11,7,18] = [[3,14,11,15,3,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact chunk02_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem dead116 : SixAncestorDead [10,3,13,0,14,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,14,11] = [[5,1,16,9,16,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead106

private theorem dead117 : SixAncestorDead [10,3,13,0,14,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,14,12] = [[5,1,16,9,16,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead106

private theorem dead118 : SixAncestorDead [10,3,13,0,14,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,14,2] = [[5,1,16,9,16,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead104

private theorem dead119 : SixAncestorDead [10,3,13,0,14,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,14,3] = [[5,1,16,9,16,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead105

private theorem dead120 : SixAncestorDead [10,3,13,0,15,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,15,4] = [[5,1,16,9,17,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead107

private theorem dead121 : SixAncestorDead [10,3,13,0,15,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,15,5] = [[5,1,16,9,17,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead108

private theorem dead122 : SixAncestorDead [10,3,13,0,5,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,5,11] = [[5,1,16,9,12,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead103

private theorem dead123 : SixAncestorDead [10,3,13,0,5,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,5,12] = [[5,1,16,9,12,5]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead103

private theorem dead124 : SixAncestorDead [10,3,13,0,6,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,6,13] = [[5,1,16,9,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead102

private theorem dead125 : SixAncestorDead [10,3,13,0,6,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,6,14] = [[5,1,16,9,12,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead102

private theorem dead126 : SixAncestorDead [10,3,13,0,6,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,6,4] = [[5,1,16,9,12,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead100

private theorem dead127 : SixAncestorDead [10,3,13,0,6,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [10,3,13,0,6,5] = [[5,1,16,9,12,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead101

theorem chunk03_rows_dead :
    SixAncestorDead [5,1,16,14,6,16] ∧
    SixAncestorDead [5,1,16,14,7,2] ∧
    SixAncestorDead [5,1,16,14,7,6] ∧
    SixAncestorDead [5,1,16,14,7,7] ∧
    SixAncestorDead [5,1,16,9,12,11] ∧
    SixAncestorDead [5,1,16,9,12,12] ∧
    SixAncestorDead [5,1,16,9,12,16] ∧
    SixAncestorDead [5,1,16,9,12,5] ∧
    SixAncestorDead [5,1,16,9,16,10] ∧
    SixAncestorDead [5,1,16,9,16,11] ∧
    SixAncestorDead [5,1,16,9,16,15] ∧
    SixAncestorDead [5,1,16,9,17,1] ∧
    SixAncestorDead [5,1,16,9,17,2] ∧
    SixAncestorDead [5,14,4,2,10,4] ∧
    SixAncestorDead [5,14,4,2,10,9] ∧
    SixAncestorDead [5,14,9,2,0,4] ∧
    SixAncestorDead [7,9,4,11,3,3] ∧
    SixAncestorDead [7,9,4,11,3,8] ∧
    SixAncestorDead [7,9,4,11,7,13] ∧
    SixAncestorDead [7,9,4,11,7,18] ∧
    SixAncestorDead [10,3,13,0,14,11] ∧
    SixAncestorDead [10,3,13,0,14,12] ∧
    SixAncestorDead [10,3,13,0,14,2] ∧
    SixAncestorDead [10,3,13,0,14,3] ∧
    SixAncestorDead [10,3,13,0,15,4] ∧
    SixAncestorDead [10,3,13,0,15,5] ∧
    SixAncestorDead [10,3,13,0,5,11] ∧
    SixAncestorDead [10,3,13,0,5,12] ∧
    SixAncestorDead [10,3,13,0,6,13] ∧
    SixAncestorDead [10,3,13,0,6,14] ∧
    SixAncestorDead [10,3,13,0,6,4] ∧
    SixAncestorDead [10,3,13,0,6,5] ∧ True := by
  exact ⟨dead096,dead097,dead098,dead099,dead100,dead101,dead102,dead103,dead104,dead105,dead106,dead107,dead108,dead109,dead110,dead111,dead112,dead113,dead114,dead115,dead116,dead117,dead118,dead119,dead120,dead121,dead122,dead123,dead124,dead125,dead126,dead127,True.intro⟩

#print axioms chunk03_rows_dead

end Actual196C2BOneJZeroFirstZeroCertificate
