import P196.Actual196SourceNineE8ThirdTwelvePZeroFramework
import P196.Actual196SourceNineE8ThirdTwelvePZeroCertificateChunk17

/-!
Bounded exact saved-graph certificate, chunk 18.
Each complete predecessor equality is an original saved row, with all ordered
outputs retained. Known leaves use only the six named public terminal guards.
The conjunction export exposes all local proof terms without adding row-by-row
public endpoints. No accepted proof or earlier chunk is recomputed here.
-/
namespace Actual196SourceNineE8ThirdTwelvePZeroCertificate

open SevenColumn
open Actual196SourceNineE8TwoThreeFifthCertificate
open Actual196SourceNineE8ThirdTwelvePZeroFramework

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem node0576 : PZeroAncestorDead [6,13,7,7,3,6,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,3,6,8] = [[3,6,13,13,1,3,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact pzero_chunk17_certificate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem node0577 : PZeroAncestorDead [13,6,15,14,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,6,12,17] = [[6,13,7,7,3,6,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0576

private theorem node0578 : PZeroAncestorDead [1,13,6,6,11,12,7] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0579 : PZeroAncestorDead [3,6,13,13,3,5,16] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,5,16] = [[1,13,6,6,11,12,7]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0578

private theorem node0580 : PZeroAncestorDead [6,13,7,7,7,11,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,7,11,13] = [[3,6,13,13,3,5,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0579

private theorem node0581 : PZeroAncestorDead [13,6,15,14,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,15,3,8] = [[6,13,7,7,7,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0580

private theorem node0582 : PZeroAncestorDead [6,13,7,7,7,11,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,7,11,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

private theorem node0583 : PZeroAncestorDead [13,6,15,14,15,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,15,3,17] = [[6,13,7,7,7,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0582

private theorem node0584 : PZeroAncestorDead [1,13,6,6,11,13,10] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0585 : PZeroAncestorDead [3,6,13,13,3,8,1] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,8,1] = [[1,13,6,6,11,13,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0584

private theorem node0586 : PZeroAncestorDead [6,13,7,7,7,16,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,7,16,3] = [[3,6,13,13,3,8,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0585

private theorem node0587 : PZeroAncestorDead [13,6,15,14,15,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,15,12,8] = [[6,13,7,7,7,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0586

private theorem node0588 : PZeroAncestorDead [1,13,6,6,11,13,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0589 : PZeroAncestorDead [3,6,13,13,3,8,4] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [3,6,13,13,3,8,4] = [[1,13,6,6,11,13,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0588

private theorem node0590 : PZeroAncestorDead [6,13,7,7,7,16,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,13,7,7,7,16,8] = [[3,6,13,13,3,8,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0589

private theorem node0591 : PZeroAncestorDead [13,6,15,14,15,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,6,15,14,15,12,17] = [[6,13,7,7,7,16,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0590

private theorem node0592 : PZeroAncestorDead [3,8,16,5,11,5,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0593 : PZeroAncestorDead [6,17,12,12,2,11,13] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,2,11,13] = [[3,8,16,5,11,5,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0592

private theorem node0594 : PZeroAncestorDead [13,15,6,5,6,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,6,3,8] = [[6,17,12,12,2,11,13]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0593

private theorem node0595 : PZeroAncestorDead [3,8,16,5,11,5,9] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0596 : PZeroAncestorDead [6,17,12,12,2,11,18] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,2,11,18] = [[3,8,16,5,11,5,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0595

private theorem node0597 : PZeroAncestorDead [13,15,6,5,6,3,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,6,3,17] = [[6,17,12,12,2,11,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0596

private theorem node0598 : PZeroAncestorDead [3,8,16,5,11,7,11] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0599 : PZeroAncestorDead [6,17,12,12,2,16,3] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,2,16,3] = [[3,8,16,5,11,7,11]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0598

private theorem node0600 : PZeroAncestorDead [13,15,6,5,6,12,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,6,12,8] = [[6,17,12,12,2,16,3]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0599

private theorem node0601 : PZeroAncestorDead [3,8,16,5,11,7,14] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0602 : PZeroAncestorDead [6,17,12,12,2,16,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,2,16,8] = [[3,8,16,5,11,7,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0601

private theorem node0603 : PZeroAncestorDead [13,15,6,5,6,12,17] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,6,12,17] = [[6,17,12,12,2,16,8]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0602

private theorem node0604 : PZeroAncestorDead [3,8,16,5,13,10,6] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

private theorem node0605 : PZeroAncestorDead [6,17,12,12,7,1,14] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,17,12,12,7,1,14] = [[3,8,16,5,13,10,6]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0604

private theorem node0606 : PZeroAncestorDead [13,15,6,5,15,3,8] := by
  apply PZeroAncestorDead.step
  · unfold BreaksSevenReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [13,15,6,5,15,3,8] = [[6,17,12,12,7,1,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact node0605

private theorem node0607 : PZeroAncestorDead [3,8,16,5,13,10,8] := by
  apply PZeroAncestorDead.known
  unfold KnownThreePrefix
  decide +kernel

theorem pzero_chunk18_certificate :
    PZeroAncestorDead [6,13,7,7,3,6,8] ∧
    PZeroAncestorDead [13,6,15,14,6,12,17] ∧
    PZeroAncestorDead [1,13,6,6,11,12,7] ∧
    PZeroAncestorDead [3,6,13,13,3,5,16] ∧
    PZeroAncestorDead [6,13,7,7,7,11,13] ∧
    PZeroAncestorDead [13,6,15,14,15,3,8] ∧
    PZeroAncestorDead [6,13,7,7,7,11,18] ∧
    PZeroAncestorDead [13,6,15,14,15,3,17] ∧
    PZeroAncestorDead [1,13,6,6,11,13,10] ∧
    PZeroAncestorDead [3,6,13,13,3,8,1] ∧
    PZeroAncestorDead [6,13,7,7,7,16,3] ∧
    PZeroAncestorDead [13,6,15,14,15,12,8] ∧
    PZeroAncestorDead [1,13,6,6,11,13,11] ∧
    PZeroAncestorDead [3,6,13,13,3,8,4] ∧
    PZeroAncestorDead [6,13,7,7,7,16,8] ∧
    PZeroAncestorDead [13,6,15,14,15,12,17] ∧
    PZeroAncestorDead [3,8,16,5,11,5,6] ∧
    PZeroAncestorDead [6,17,12,12,2,11,13] ∧
    PZeroAncestorDead [13,15,6,5,6,3,8] ∧
    PZeroAncestorDead [3,8,16,5,11,5,9] ∧
    PZeroAncestorDead [6,17,12,12,2,11,18] ∧
    PZeroAncestorDead [13,15,6,5,6,3,17] ∧
    PZeroAncestorDead [3,8,16,5,11,7,11] ∧
    PZeroAncestorDead [6,17,12,12,2,16,3] ∧
    PZeroAncestorDead [13,15,6,5,6,12,8] ∧
    PZeroAncestorDead [3,8,16,5,11,7,14] ∧
    PZeroAncestorDead [6,17,12,12,2,16,8] ∧
    PZeroAncestorDead [13,15,6,5,6,12,17] ∧
    PZeroAncestorDead [3,8,16,5,13,10,6] ∧
    PZeroAncestorDead [6,17,12,12,7,1,14] ∧
    PZeroAncestorDead [13,15,6,5,15,3,8] ∧
    PZeroAncestorDead [3,8,16,5,13,10,8] := by
  exact ⟨node0576,node0577,node0578,node0579,node0580,node0581,node0582,node0583,node0584,node0585,node0586,node0587,node0588,node0589,node0590,node0591,node0592,node0593,node0594,node0595,node0596,node0597,node0598,node0599,node0600,node0601,node0602,node0603,node0604,node0605,node0606,node0607⟩

#print axioms pzero_chunk18_certificate

end Actual196SourceNineE8ThirdTwelvePZeroCertificate
