import P196.Actual196SourceNineE8HighFourthCertificate

/-!
One ordered part of 73 six-column rows selected from the already saved e769 relation.
No inverse search is repeated. Each new kernel equality retains the complete
prefixPredecessors list, including growing and nongrowing alternatives.
-/
namespace Actual196C2BOneJZeroCaseThreeCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem six_dead000 : SixAncestorDead [1,5,8,17,3,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,5,8,17,3,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead001 : SixAncestorDead [1,8,10,15,2,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,2,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead002 : SixAncestorDead [2,17,1,11,5,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,1,11,5,4] = [[1,8,10,15,2,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead001

private theorem six_dead003 : SixAncestorDead [5,14,4,2,11,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,4,2,11,9] = [[2,17,1,11,5,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead002

private theorem six_dead004 : SixAncestorDead [1,8,12,0,0,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,12,0,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead005 : SixAncestorDead [2,17,4,1,0,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,0,15] = [[1,8,12,0,0,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead004

private theorem six_dead006 : SixAncestorDead [1,8,9,10,4,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,9,10,4,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead007 : SixAncestorDead [1,8,14,9,14,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,14,9,14,16] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead008 : SixAncestorDead [2,17,9,0,10,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,9,0,10,14] = [[1,8,9,10,4,17],[1,8,14,9,14,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead006
    · exact six_dead007

private theorem six_dead009 : SixAncestorDead [1,9,15,0,12,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,15,0,12,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead010 : SixAncestorDead [1,14,14,10,11,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,10,11,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead011 : SixAncestorDead [3,9,10,2,4,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,2,4,15] = [[1,9,15,0,12,7],[1,14,14,10,11,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead009
    · exact six_dead010

private theorem six_dead012 : SixAncestorDead [1,17,4,6,2,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,2,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead013 : SixAncestorDead [1,17,9,5,12,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,12,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead014 : SixAncestorDead [3,14,9,12,4,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,4,5] = [[1,17,4,6,2,2],[1,17,9,5,12,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead012
    · exact six_dead013

private theorem six_dead015 : SixAncestorDead [1,17,4,6,4,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,4,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead016 : SixAncestorDead [1,17,9,5,9,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,9,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead017 : SixAncestorDead [1,17,9,5,14,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,14,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead018 : SixAncestorDead [3,14,9,12,9,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,9,4] = [[1,17,4,6,4,12],[1,17,9,5,9,12],[1,17,9,5,14,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact six_dead015
    · exact six_dead016
    · exact six_dead017

private theorem six_dead019 : SixAncestorDead [7,9,0,5,9,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,5,9,10] = [[3,9,10,2,4,15],[3,14,9,12,4,5],[3,14,9,12,9,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact six_dead011
    · exact six_dead014
    · exact six_dead018

private theorem six_dead020 : SixAncestorDead [1,9,15,0,13,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,15,0,13,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead021 : SixAncestorDead [1,14,14,10,13,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,14,14,10,13,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead022 : SixAncestorDead [3,9,10,2,7,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,9,10,2,7,4] = [[1,9,15,0,13,11],[1,14,14,10,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead020
    · exact six_dead021

private theorem six_dead023 : SixAncestorDead [1,17,4,6,3,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead024 : SixAncestorDead [1,17,9,5,13,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead025 : SixAncestorDead [1,17,9,5,13,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead026 : SixAncestorDead [3,14,9,12,6,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,6,9] = [[1,17,4,6,3,4],[1,17,9,5,13,4],[1,17,9,5,13,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact six_dead023
    · exact six_dead024
    · exact six_dead025

private theorem six_dead027 : SixAncestorDead [1,17,4,6,3,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,4,6,3,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead028 : SixAncestorDead [1,17,9,5,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,6] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead029 : SixAncestorDead [3,14,9,12,6,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,14,9,12,6,14] = [[1,17,4,6,3,7],[1,17,9,5,13,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead027
    · exact six_dead028

private theorem six_dead030 : SixAncestorDead [7,9,0,5,14,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [7,9,0,5,14,9] = [[3,9,10,2,7,4],[3,14,9,12,6,9],[3,14,9,12,6,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact six_dead022
    · exact six_dead026
    · exact six_dead029

private theorem six_dead031 : SixAncestorDead [14,18,0,11,9,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,0,11,9,0] = [[7,9,0,5,9,10],[7,9,0,5,14,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead019
    · exact six_dead030

theorem six_chunk00_rows_dead :
    SixAncestorDead [1,5,8,17,3,11] ∧
    SixAncestorDead [1,8,10,15,2,2] ∧
    SixAncestorDead [2,17,1,11,5,4] ∧
    SixAncestorDead [5,14,4,2,11,9] ∧
    SixAncestorDead [1,8,12,0,0,7] ∧
    SixAncestorDead [2,17,4,1,0,15] ∧
    SixAncestorDead [1,8,9,10,4,17] ∧
    SixAncestorDead [1,8,14,9,14,16] ∧
    SixAncestorDead [2,17,9,0,10,14] ∧
    SixAncestorDead [1,9,15,0,12,7] ∧
    SixAncestorDead [1,14,14,10,11,17] ∧
    SixAncestorDead [3,9,10,2,4,15] ∧
    SixAncestorDead [1,17,4,6,2,2] ∧
    SixAncestorDead [1,17,9,5,12,2] ∧
    SixAncestorDead [3,14,9,12,4,5] ∧
    SixAncestorDead [1,17,4,6,4,12] ∧
    SixAncestorDead [1,17,9,5,9,12] ∧
    SixAncestorDead [1,17,9,5,14,11] ∧
    SixAncestorDead [3,14,9,12,9,4] ∧
    SixAncestorDead [7,9,0,5,9,10] ∧
    SixAncestorDead [1,9,15,0,13,11] ∧
    SixAncestorDead [1,14,14,10,13,1] ∧
    SixAncestorDead [3,9,10,2,7,4] ∧
    SixAncestorDead [1,17,4,6,3,4] ∧
    SixAncestorDead [1,17,9,5,13,4] ∧
    SixAncestorDead [1,17,9,5,13,9] ∧
    SixAncestorDead [3,14,9,12,6,9] ∧
    SixAncestorDead [1,17,4,6,3,7] ∧
    SixAncestorDead [1,17,9,5,13,6] ∧
    SixAncestorDead [3,14,9,12,6,14] ∧
    SixAncestorDead [7,9,0,5,14,9] ∧
    SixAncestorDead [14,18,0,11,9,0] ∧ True := by
  exact ⟨six_dead000,six_dead001,six_dead002,six_dead003,six_dead004,six_dead005,six_dead006,six_dead007,six_dead008,six_dead009,six_dead010,six_dead011,six_dead012,six_dead013,six_dead014,six_dead015,six_dead016,six_dead017,six_dead018,six_dead019,six_dead020,six_dead021,six_dead022,six_dead023,six_dead024,six_dead025,six_dead026,six_dead027,six_dead028,six_dead029,six_dead030,six_dead031,True.intro⟩

#print axioms six_chunk00_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
