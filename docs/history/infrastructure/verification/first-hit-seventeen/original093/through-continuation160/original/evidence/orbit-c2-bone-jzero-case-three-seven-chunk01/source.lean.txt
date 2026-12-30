import P196.Actual196C2BOneJZeroCaseThreeCertificateSevenChunk00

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

private theorem seven_dead032 : SevenAncestorDead [1,17,9,4,10,4,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,10,4,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead033 : SevenAncestorDead [1,17,9,4,11,7,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,11,7,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead034 : SevenAncestorDead [1,17,9,4,11,7,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,11,7,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead035 : SevenAncestorDead [1,17,9,4,11,7,2] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,11,7,2] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead036 : SevenAncestorDead [1,17,9,4,11,7,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,11,7,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead037 : SevenAncestorDead [1,17,9,4,11,8,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,4,11,8,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead038 : SevenAncestorDead [1,17,9,5,13,14,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,14,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead039 : SevenAncestorDead [1,17,9,5,13,16,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,16,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead040 : SevenAncestorDead [1,17,9,5,13,16,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,16,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead041 : SevenAncestorDead [1,17,9,5,13,18,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,17,9,5,13,18,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead042 : SevenAncestorDead [1,8,10,15,3,4,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,4,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead043 : SevenAncestorDead [1,8,10,15,3,4,16] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,4,16] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead044 : SevenAncestorDead [1,8,10,15,3,4,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,4,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead045 : SevenAncestorDead [1,8,10,15,3,4,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,4,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead046 : SevenAncestorDead [1,8,10,15,3,6,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,6,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead047 : SevenAncestorDead [1,8,10,15,3,6,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,6,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead048 : SevenAncestorDead [1,8,10,15,3,7,5] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,7,5] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead049 : SevenAncestorDead [1,8,10,15,3,7,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,7,6] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead050 : SevenAncestorDead [1,8,10,15,3,7,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,10,15,3,7,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead051 : SevenAncestorDead [1,8,12,0,1,11,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,12,0,1,11,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead052 : SevenAncestorDead [1,8,12,0,1,11,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,12,0,1,11,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead053 : SevenAncestorDead [1,8,12,0,1,11,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,12,0,1,11,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead054 : SevenAncestorDead [1,8,12,0,1,11,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,12,0,1,11,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead055 : SevenAncestorDead [1,8,14,9,16,0,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,14,9,16,0,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead056 : SevenAncestorDead [1,8,14,9,16,0,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,14,9,16,0,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead057 : SevenAncestorDead [1,8,14,9,16,0,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,14,9,16,0,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead058 : SevenAncestorDead [1,8,14,9,16,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,14,9,16,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead059 : SevenAncestorDead [1,8,9,10,6,0,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,9,10,6,0,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead060 : SevenAncestorDead [1,8,9,10,6,0,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,9,10,6,0,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead061 : SevenAncestorDead [1,8,9,10,6,0,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,9,10,6,0,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead062 : SevenAncestorDead [1,8,9,10,6,0,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,9,10,6,0,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem seven_dead063 : SevenAncestorDead [1,9,15,0,14,1,18] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,15,0,14,1,18] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

theorem seven_chunk01_rows_dead :
    SevenAncestorDead [1,17,9,4,10,4,9] ∧
    SevenAncestorDead [1,17,9,4,11,7,0] ∧
    SevenAncestorDead [1,17,9,4,11,7,1] ∧
    SevenAncestorDead [1,17,9,4,11,7,2] ∧
    SevenAncestorDead [1,17,9,4,11,7,4] ∧
    SevenAncestorDead [1,17,9,4,11,8,4] ∧
    SevenAncestorDead [1,17,9,5,13,14,8] ∧
    SevenAncestorDead [1,17,9,5,13,16,17] ∧
    SevenAncestorDead [1,17,9,5,13,16,18] ∧
    SevenAncestorDead [1,17,9,5,13,18,1] ∧
    SevenAncestorDead [1,8,10,15,3,4,14] ∧
    SevenAncestorDead [1,8,10,15,3,4,16] ∧
    SevenAncestorDead [1,8,10,15,3,4,17] ∧
    SevenAncestorDead [1,8,10,15,3,4,9] ∧
    SevenAncestorDead [1,8,10,15,3,6,0] ∧
    SevenAncestorDead [1,8,10,15,3,6,1] ∧
    SevenAncestorDead [1,8,10,15,3,7,5] ∧
    SevenAncestorDead [1,8,10,15,3,7,6] ∧
    SevenAncestorDead [1,8,10,15,3,7,7] ∧
    SevenAncestorDead [1,8,12,0,1,11,1] ∧
    SevenAncestorDead [1,8,12,0,1,11,3] ∧
    SevenAncestorDead [1,8,12,0,1,11,4] ∧
    SevenAncestorDead [1,8,12,0,1,11,9] ∧
    SevenAncestorDead [1,8,14,9,16,0,4] ∧
    SevenAncestorDead [1,8,14,9,16,0,7] ∧
    SevenAncestorDead [1,8,14,9,16,0,8] ∧
    SevenAncestorDead [1,8,14,9,16,0,9] ∧
    SevenAncestorDead [1,8,9,10,6,0,14] ∧
    SevenAncestorDead [1,8,9,10,6,0,17] ∧
    SevenAncestorDead [1,8,9,10,6,0,18] ∧
    SevenAncestorDead [1,8,9,10,6,0,9] ∧
    SevenAncestorDead [1,9,15,0,14,1,18] ∧ True := by
  exact ⟨seven_dead032,seven_dead033,seven_dead034,seven_dead035,seven_dead036,seven_dead037,seven_dead038,seven_dead039,seven_dead040,seven_dead041,seven_dead042,seven_dead043,seven_dead044,seven_dead045,seven_dead046,seven_dead047,seven_dead048,seven_dead049,seven_dead050,seven_dead051,seven_dead052,seven_dead053,seven_dead054,seven_dead055,seven_dead056,seven_dead057,seven_dead058,seven_dead059,seven_dead060,seven_dead061,seven_dead062,seven_dead063,True.intro⟩

#print axioms seven_chunk01_rows_dead

end Actual196C2BOneJZeroCaseThreeCertificate
