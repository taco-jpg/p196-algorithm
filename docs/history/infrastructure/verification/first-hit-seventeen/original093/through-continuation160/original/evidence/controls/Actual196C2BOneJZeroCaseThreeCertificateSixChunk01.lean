import P196.Actual196C2BOneJZeroCaseThreeCertificateSixChunk00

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

private theorem six_dead032 : SixAncestorDead [14,18,9,11,9,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [14,18,9,11,9,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead033 : SixAncestorDead [5,14,9,2,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,1,10] = [[2,17,4,1,0,15],[2,17,9,0,10,14],[14,18,0,11,9,0],[14,18,9,11,9,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact six_chunk00_rows_dead.2.2.2.2.2.1
    · exact six_chunk00_rows_dead.2.2.2.2.2.2.2.2.1
    · exact six_chunk00_rows_dead.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact six_dead032

private theorem six_dead034 : SixAncestorDead [11,8,9,5,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,3,0] = [[5,14,4,2,11,9],[5,14,9,2,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_chunk00_rows_dead.2.2.2.1
    · exact six_dead033

private theorem six_dead035 : SixAncestorDead [1,8,12,0,1,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,12,0,1,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead036 : SixAncestorDead [2,17,4,1,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,4,1,3,0] = [[1,8,12,0,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead035

private theorem six_dead037 : SixAncestorDead [5,14,9,2,6,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,9,2,6,0] = [[2,17,4,1,3,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead036

private theorem six_dead038 : SixAncestorDead [11,8,9,5,12,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,9,5,12,0] = [[5,14,9,2,6,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead037

private theorem six_dead039 : SixAncestorDead [11,8,18,5,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,5,3,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead040 : SixAncestorDead [1,8,11,17,13,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,11,17,13,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead041 : SixAncestorDead [2,17,3,16,7,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,16,7,4] = [[1,8,11,17,13,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead040

private theorem six_dead042 : SixAncestorDead [5,14,8,12,15,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,12,15,9] = [[2,17,3,16,7,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead041

private theorem six_dead043 : SixAncestorDead [11,8,18,5,12,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,5,12,0] = [[5,14,8,12,15,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead042

private theorem six_dead044 : SixAncestorDead [1,8,11,17,13,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,11,17,13,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead045 : SixAncestorDead [2,17,3,16,7,7] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,16,7,7] = [[1,8,11,17,13,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead044

private theorem six_dead046 : SixAncestorDead [5,14,8,12,15,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,12,15,14] = [[2,17,3,16,7,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead045

private theorem six_dead047 : SixAncestorDead [11,8,18,5,12,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,5,12,9] = [[5,14,8,12,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead046

private theorem six_dead048 : SixAncestorDead [5,14,8,17,1,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,17,1,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead049 : SixAncestorDead [11,8,18,14,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,14,3,0] = [[5,14,8,17,1,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead048

private theorem six_dead050 : SixAncestorDead [1,8,11,18,15,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,11,18,15,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead051 : SixAncestorDead [2,17,3,18,12,4] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,18,12,4] = [[1,8,11,18,15,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead050

private theorem six_dead052 : SixAncestorDead [5,14,8,17,5,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,17,5,10] = [[2,17,3,18,12,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead051

private theorem six_dead053 : SixAncestorDead [11,8,18,14,12,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,14,12,0] = [[5,14,8,17,5,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead052

private theorem six_dead054 : SixAncestorDead [1,8,11,18,15,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,11,18,15,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead055 : SixAncestorDead [2,17,3,18,12,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,18,12,9] = [[1,8,11,18,15,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead054

private theorem six_dead056 : SixAncestorDead [5,14,8,17,5,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,17,5,9] = [[2,17,3,18,12,4],[2,17,3,18,12,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead051
    · exact six_dead055

private theorem six_dead057 : SixAncestorDead [1,8,11,18,15,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,11,18,15,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead058 : SixAncestorDead [2,17,3,18,12,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [2,17,3,18,12,6] = [[1,8,11,18,15,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead057

private theorem six_dead059 : SixAncestorDead [5,14,8,17,5,14] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,14,8,17,5,14] = [[2,17,3,18,12,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead058

private theorem six_dead060 : SixAncestorDead [11,8,18,14,12,9] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,8,18,14,12,9] = [[5,14,8,17,5,9],[5,14,8,17,5,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact six_dead056
    · exact six_dead059

private theorem six_dead061 : SixAncestorDead [5,18,18,12,1,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,18,18,12,1,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem six_dead062 : SixAncestorDead [11,17,18,5,3,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [11,17,18,5,3,0] = [[5,18,18,12,1,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact six_dead061

private theorem six_dead063 : SixAncestorDead [5,18,18,12,5,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [5,18,18,12,5,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

theorem six_chunk01_rows_dead :
    SixAncestorDead [14,18,9,11,9,0] ∧
    SixAncestorDead [5,14,9,2,1,10] ∧
    SixAncestorDead [11,8,9,5,3,0] ∧
    SixAncestorDead [1,8,12,0,1,10] ∧
    SixAncestorDead [2,17,4,1,3,0] ∧
    SixAncestorDead [5,14,9,2,6,0] ∧
    SixAncestorDead [11,8,9,5,12,0] ∧
    SixAncestorDead [11,8,18,5,3,0] ∧
    SixAncestorDead [1,8,11,17,13,1] ∧
    SixAncestorDead [2,17,3,16,7,4] ∧
    SixAncestorDead [5,14,8,12,15,9] ∧
    SixAncestorDead [11,8,18,5,12,0] ∧
    SixAncestorDead [1,8,11,17,13,3] ∧
    SixAncestorDead [2,17,3,16,7,7] ∧
    SixAncestorDead [5,14,8,12,15,14] ∧
    SixAncestorDead [11,8,18,5,12,9] ∧
    SixAncestorDead [5,14,8,17,1,0] ∧
    SixAncestorDead [11,8,18,14,3,0] ∧
    SixAncestorDead [1,8,11,18,15,11] ∧
    SixAncestorDead [2,17,3,18,12,4] ∧
    SixAncestorDead [5,14,8,17,5,10] ∧
    SixAncestorDead [11,8,18,14,12,0] ∧
    SixAncestorDead [1,8,11,18,15,14] ∧
    SixAncestorDead [2,17,3,18,12,9] ∧
    SixAncestorDead [5,14,8,17,5,9] ∧
    SixAncestorDead [1,8,11,18,15,12] ∧
    SixAncestorDead [2,17,3,18,12,6] ∧
    SixAncestorDead [5,14,8,17,5,14] ∧
    SixAncestorDead [11,8,18,14,12,9] ∧
    SixAncestorDead [5,18,18,12,1,0] ∧
    SixAncestorDead [11,17,18,5,3,0] ∧
    SixAncestorDead [5,18,18,12,5,10] ∧ True := by
  exact ⟨six_dead032,six_dead033,six_dead034,six_dead035,six_dead036,six_dead037,six_dead038,six_dead039,six_dead040,six_dead041,six_dead042,six_dead043,six_dead044,six_dead045,six_dead046,six_dead047,six_dead048,six_dead049,six_dead050,six_dead051,six_dead052,six_dead053,six_dead054,six_dead055,six_dead056,six_dead057,six_dead058,six_dead059,six_dead060,six_dead061,six_dead062,six_dead063,True.intro⟩

#print axioms six_chunk01_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
