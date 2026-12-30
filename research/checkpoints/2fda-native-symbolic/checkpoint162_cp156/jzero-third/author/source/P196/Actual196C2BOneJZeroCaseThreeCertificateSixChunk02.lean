import P196.Actual196C2BOneJZeroCaseThreeCertificateSixChunk01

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

private theorem six_dead064 : SixAncestorDead [11,17,18,5,12,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,17,18,5,12,0] = [[5,18,18,12,5,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_chunk01_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem six_dead065 : SixAncestorDead [5,18,18,12,5,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,18,18,12,5,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead066 : SixAncestorDead [5,18,18,12,5,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,18,18,12,5,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead067 : SixAncestorDead [11,17,18,5,12,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,17,18,5,12,9] = [[5,18,18,12,5,9],[5,18,18,12,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead065
    · exact six_dead066

private theorem six_dead068 : SixAncestorDead [11,17,18,14,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,17,18,14,3,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead069 : SixAncestorDead [5,18,18,16,15,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,18,18,16,15,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead070 : SixAncestorDead [11,17,18,14,12,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,17,18,14,12,0] = [[5,18,18,16,15,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead069

private theorem six_dead071 : SixAncestorDead [5,18,18,16,15,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,18,18,16,15,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead072 : SixAncestorDead [11,17,18,14,12,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,17,18,14,12,9] = [[5,18,18,16,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead071

theorem six_chunk02_rows_dead :
    SixAncestorDead [11,17,18,5,12,0] ∧
    SixAncestorDead [5,18,18,12,5,9] ∧
    SixAncestorDead [5,18,18,12,5,14] ∧
    SixAncestorDead [11,17,18,5,12,9] ∧
    SixAncestorDead [11,17,18,14,3,0] ∧
    SixAncestorDead [5,18,18,16,15,9] ∧
    SixAncestorDead [11,17,18,14,12,0] ∧
    SixAncestorDead [5,18,18,16,15,14] ∧
    SixAncestorDead [11,17,18,14,12,9] ∧ True := by
  exact ⟨six_dead064,six_dead065,six_dead066,six_dead067,six_dead068,six_dead069,six_dead070,six_dead071,six_dead072,True.intro⟩

#print axioms six_chunk02_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
