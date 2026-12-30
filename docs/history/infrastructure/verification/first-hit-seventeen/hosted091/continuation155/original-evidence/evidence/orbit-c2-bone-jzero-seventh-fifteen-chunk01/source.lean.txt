import P196.Actual196C2BOneJZeroSeventhFifteenCertificateChunk00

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

private theorem dead032 : SevenAncestorDead [1,8,4,14,18,3,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,14,18,3,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead033 : SevenAncestorDead [1,8,4,16,0,13,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,16,0,13,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead034 : SevenAncestorDead [1,8,4,16,0,9,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,16,0,9,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead035 : SevenAncestorDead [1,8,4,16,0,14,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,16,0,14,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead036 : SevenAncestorDead [1,8,4,16,0,9,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,16,0,9,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead037 : SevenAncestorDead [1,8,4,16,0,14,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,4,16,0,14,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead038 : SevenAncestorDead [1,8,5,17,6,18,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,6,18,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead039 : SevenAncestorDead [1,8,5,17,6,18,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,6,18,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead040 : SevenAncestorDead [1,8,5,17,8,0,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,8,0,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead041 : SevenAncestorDead [1,8,5,17,8,0,12] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,8,0,12] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead042 : SevenAncestorDead [1,8,5,17,8,1,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,8,1,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead043 : SevenAncestorDead [1,8,5,17,8,1,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,8,1,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead044 : SevenAncestorDead [1,8,5,17,8,1,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,17,8,1,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead045 : SevenAncestorDead [1,8,5,18,10,10,8] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,18,10,10,8] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead046 : SevenAncestorDead [1,8,5,18,10,11,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,18,10,11,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead047 : SevenAncestorDead [1,8,5,18,10,11,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,8,5,18,10,11,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead048 : SevenAncestorDead [1,9,7,4,15,0,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,15,0,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead049 : SevenAncestorDead [1,9,7,4,15,0,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,15,0,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead050 : SevenAncestorDead [1,9,7,4,15,1,6] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,15,1,6] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead051 : SevenAncestorDead [1,9,7,4,15,1,7] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,15,1,7] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead052 : SevenAncestorDead [1,9,7,4,16,2,13] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,16,2,13] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead053 : SevenAncestorDead [1,9,7,4,16,2,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,16,2,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead054 : SevenAncestorDead [1,9,7,4,16,2,14] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,16,2,14] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead055 : SevenAncestorDead [1,9,7,4,16,3,15] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,16,3,15] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead056 : SevenAncestorDead [1,9,7,4,16,3,17] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,4,16,3,17] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead057 : SevenAncestorDead [1,9,7,5,17,10,0] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,17,10,0] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead058 : SevenAncestorDead [1,9,7,5,17,10,1] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,17,10,1] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead059 : SevenAncestorDead [1,9,7,5,17,11,3] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,17,11,3] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead060 : SevenAncestorDead [1,9,7,5,17,11,4] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,17,11,4] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead061 : SevenAncestorDead [1,9,7,5,17,11,9] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,17,11,9] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead062 : SevenAncestorDead [1,9,7,5,18,12,10] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,18,12,10] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

private theorem dead063 : SevenAncestorDead [1,9,7,5,18,12,11] := by
  apply SevenAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [1,9,7,5,18,12,11] = [] := by
      decide +kernel
    rw [htable] at hs
    exact False.elim (List.not_mem_nil hs)

theorem chunk01_rows_dead :
    SevenAncestorDead [1,8,4,14,18,3,14] ∧
    SevenAncestorDead [1,8,4,16,0,13,7] ∧
    SevenAncestorDead [1,8,4,16,0,9,10] ∧
    SevenAncestorDead [1,8,4,16,0,14,10] ∧
    SevenAncestorDead [1,8,4,16,0,9,12] ∧
    SevenAncestorDead [1,8,4,16,0,14,11] ∧
    SevenAncestorDead [1,8,5,17,6,18,0] ∧
    SevenAncestorDead [1,8,5,17,6,18,1] ∧
    SevenAncestorDead [1,8,5,17,8,0,11] ∧
    SevenAncestorDead [1,8,5,17,8,0,12] ∧
    SevenAncestorDead [1,8,5,17,8,1,13] ∧
    SevenAncestorDead [1,8,5,17,8,1,9] ∧
    SevenAncestorDead [1,8,5,17,8,1,14] ∧
    SevenAncestorDead [1,8,5,18,10,10,8] ∧
    SevenAncestorDead [1,8,5,18,10,11,10] ∧
    SevenAncestorDead [1,8,5,18,10,11,11] ∧
    SevenAncestorDead [1,9,7,4,15,0,3] ∧
    SevenAncestorDead [1,9,7,4,15,0,4] ∧
    SevenAncestorDead [1,9,7,4,15,1,6] ∧
    SevenAncestorDead [1,9,7,4,15,1,7] ∧
    SevenAncestorDead [1,9,7,4,16,2,13] ∧
    SevenAncestorDead [1,9,7,4,16,2,9] ∧
    SevenAncestorDead [1,9,7,4,16,2,14] ∧
    SevenAncestorDead [1,9,7,4,16,3,15] ∧
    SevenAncestorDead [1,9,7,4,16,3,17] ∧
    SevenAncestorDead [1,9,7,5,17,10,0] ∧
    SevenAncestorDead [1,9,7,5,17,10,1] ∧
    SevenAncestorDead [1,9,7,5,17,11,3] ∧
    SevenAncestorDead [1,9,7,5,17,11,4] ∧
    SevenAncestorDead [1,9,7,5,17,11,9] ∧
    SevenAncestorDead [1,9,7,5,18,12,10] ∧
    SevenAncestorDead [1,9,7,5,18,12,11] ∧ True := by
  exact ⟨dead032,dead033,dead034,dead035,dead036,dead037,dead038,dead039,dead040,dead041,dead042,dead043,dead044,dead045,dead046,dead047,dead048,dead049,dead050,dead051,dead052,dead053,dead054,dead055,dead056,dead057,dead058,dead059,dead060,dead061,dead062,dead063,True.intro⟩

#print axioms chunk01_rows_dead

end Actual196C2BOneJZeroSeventhFifteenCertificate
