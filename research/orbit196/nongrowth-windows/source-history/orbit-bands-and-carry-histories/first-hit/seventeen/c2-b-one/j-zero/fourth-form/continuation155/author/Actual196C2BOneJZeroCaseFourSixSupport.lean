import P196.Actual196C2BOneJZeroFirstZeroCertificateChunk02

/-!
Two additional six-column roots selected from the existing saved predecessor
data. The accepted first-zero chunk conjunctions supply the two old leaves
without repeating any accepted kernel decision. Only the ten displayed new
rows receive fresh complete predecessor and reflection obligations.
-/
namespace Actual196C2BOneJZeroCaseFourSixSupport

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead00 : SixAncestorDead [1,4,2,7,9,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,2,7,9,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    exact hs

private theorem dead01 : SixAncestorDead [1,4,2,7,9,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,2,7,9,4] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    exact hs

private theorem dead02 : SixAncestorDead [1,4,3,11,1,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,4,3,11,1,7] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    exact hs

private theorem dead03 : SixAncestorDead [2,8,4,9,18,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,9,18,14] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    exact hs

private theorem dead04 : SixAncestorDead [2,8,4,14,18,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,14,18,4] = [[1,4,2,7,9,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead00

private theorem dead05 : SixAncestorDead [2,8,4,14,18,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,4,14,18,9] = [[1,4,2,7,9,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead01

private theorem dead06 : SixAncestorDead [2,8,7,2,3,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,8,7,2,3,14] = [[1,4,3,11,1,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact dead02

private theorem dead07 : SixAncestorDead [4,16,9,9,17,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,17,4] = [[2,8,4,9,18,11],[2,8,4,14,18,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact Actual196C2BOneJZeroFirstZeroCertificate.chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact Actual196C2BOneJZeroFirstZeroCertificate.chunk02_rows_dead.2.2.2.2.2.1

private theorem dead08 : SixAncestorDead [4,16,9,9,17,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [4,16,9,9,17,9] = [[2,8,4,9,18,14],[2,8,4,14,18,4],[2,8,4,14,18,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dead03
    · exact dead04
    · exact dead05

private theorem dead09 : SixAncestorDead [9,13,0,0,15,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [9,13,0,0,15,9] = [[4,16,9,9,17,4],[4,16,9,9,17,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact dead07
    · exact dead08

theorem nine_thirteen_zero_zero_fifteen_nine_dead : SixAncestorDead [9,13,0,0,15,9] :=
  dead09

theorem two_eight_seven_two_three_fourteen_dead : SixAncestorDead [2,8,7,2,3,14] :=
  dead06

#print axioms nine_thirteen_zero_zero_fifteen_nine_dead
#print axioms two_eight_seven_two_three_fourteen_dead

end Actual196C2BOneJZeroCaseFourSixSupport
